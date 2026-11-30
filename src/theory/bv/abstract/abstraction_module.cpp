/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The bit-vector arithmetic abstraction module.
 */

#include "theory/bv/abstract/abstraction_module.h"

#include "expr/node_manager.h"
#include "options/bv_options.h"
#include "smt/env.h"
#include "theory/bv/theory_bv.h"
#include "theory/bv/theory_bv_utils.h"

namespace cvc5::internal {
namespace theory {
namespace bv {
namespace abstract {

AbstractionModule::AbstractionModule(Env& env, TheoryBV* bv)
    : EnvObj(env),
      d_bv(bv),
      d_absSize(options().bv.bvAbstractionSize),
      d_valLimiter(options().bv.bvAbstractionValueLimiter),
      d_lemmas(nodeManager()),
      d_relevant(userContext()),
      d_visited(userContext()),
      d_valueInstCount(userContext()),
      d_bitblasted(userContext()),
      d_added(userContext()),
      d_stats(statisticsRegistry())
{
}

AbstractionModule::Statistics::Statistics(StatisticsRegistry& reg)
    : d_numAbstractions(
          reg.registerInt("theory::bv::abstraction::numAbstractions")),
      d_numBinarizations(
          reg.registerInt("theory::bv::abstraction::numBinarizations")),
      d_binarizedArity(reg.registerHistogram<uint64_t>(
          "theory::bv::abstraction::binarizedArity")),
      d_numChecks(reg.registerInt("theory::bv::abstraction::numChecks")),
      d_numLemmasTier12(
          reg.registerInt("theory::bv::abstraction::numLemmasTier12")),
      d_numLemmasTier3(
          reg.registerInt("theory::bv::abstraction::numLemmasTier3")),
      d_numLemmasTier4(
          reg.registerInt("theory::bv::abstraction::numLemmasTier4")),
      d_numLemmasSuppressed(
          reg.registerInt("theory::bv::abstraction::numLemmasSuppressed"))
{
}

bool AbstractionModule::abstractable(TNode node) const
{
  Kind k = node.getKind();
  if (k != Kind::BITVECTOR_MULT && k != Kind::BITVECTOR_UDIV
      && k != Kind::BITVECTOR_UREM)
  {
    return false;
  }
  // Note: BITVECTOR_UDIV and BITVECTOR_UREM are binary, whereas cvc5 allows
  //       n-ary BITVECTOR_MULT. The lemma schemes are binary, thus an n-ary
  //       multiplication is binarized by abstract(), see binarize().
  return utils::getSize(node) >= d_absSize;
}

Node AbstractionModule::abstractNode(TNode node)
{
  Assert(abstractable(node));
  Assert(node.getNumChildren() == 2)
      << "the lemma schemes are binary, n-ary multiplications must be "
         "binarized before they are abstracted";
  auto it = d_cache.find(node);
  // If the cached node is different from `node`, it must be an abstraction
  // constant. Hence, we don't have to check for d_abs2node.find(it->second).
  if (it != d_cache.end() && !it->second.isNull() && it->second != node)
  {
    return it->second;
  }
  // A fresh, opaque constant of the same sort. It is deliberately *not* a
  // purification skolem: the abstraction must stay an unconstrained
  // over-approximation, never silently re-expanded to `op` during rewriting
  // or model construction.
  Node t = NodeManager::mkDummySkolem("bvabs", node.getType());
  d_abs2node.emplace(t, node);
  // Note: This may invalidate iterators into d_cache (rehash), thus callers
  //       must not hold a live iterator across a call to this function.
  d_cache[node] = t;
  ++d_stats.d_numAbstractions;
  return t;
}

Node AbstractionModule::binarize(TNode node)
{
  Assert(abstractable(node));
  Assert(node.getKind() == Kind::BITVECTOR_MULT);
  Assert(node.getNumChildren() > 2);
  NodeManager* nm = nodeManager();
  size_t arity = node.getNumChildren();
  ++d_stats.d_numBinarizations;
  d_stats.d_binarizedArity << arity;
  Node res = node[0];
  for (size_t i = 1; i < arity; ++i)
  {
    res = abstractNode(nm->mkNode(Kind::BITVECTOR_MULT, res, node[i]));
  }
  return res;
}

Node AbstractionModule::abstract(TNode fact)
{
  // Note that with BVSolverBitblastInternal, the atoms of refinement lemmas
  // come back as facts and are abstracted like any other fact. This does not
  // affect refinement. The atoms of tier-1/2/3 lemmas contain no abstractable
  // terms (and if they did, abstracting them would be sound, the resulting
  // abstraction constants are refined like any other). The tier-4 atom
  // `t = op(x, s)` becomes the tautology `t = t`, which is harmless since its
  // circuit is not bit-blasted from the fact but when the lemma is added, see
  // check().
  NodeManager* nm = nodeManager();
  std::vector<TNode> visit{fact};
  do
  {
    TNode cur = visit.back();
    auto it = d_cache.find(cur);
    if (it == d_cache.end())
    {
      // Do not descend into terms of other theories (e.g., array selects).
      // The bit-blaster treats them as opaque leaves (variables), and they are
      // the terms shared with the other theory. Rebuilding below such a term
      // would create a NEW node (e.g., a select over an abstracted index)
      // distinct from the shared one: the other theory would continue to
      // reason about the original while this solver constrains the copy,
      // silently disconnecting the two (unsound under theory combination).
      theory::TheoryId tid = d_env.theoryOf(cur);
      if (cur.getNumChildren() > 0 && tid != theory::THEORY_BV
          && tid != theory::THEORY_BOOL)
      {
        d_cache.emplace(cur, cur);
        visit.pop_back();
        continue;
      }
      d_cache.emplace(cur, Node::null());
      visit.insert(visit.end(), cur.begin(), cur.end());
      continue;
    }
    if (it->second.isNull())
    {
      bool rebuild = false;
      std::vector<Node> children;
      if (cur.getMetaKind() == kind::metakind::PARAMETERIZED)
      {
        children.push_back(cur.getOperator());
      }
      for (const TNode& child : cur)
      {
        Node abs = d_cache.at(child);
        Assert(!abs.isNull());
        rebuild = rebuild || abs != child;
        children.push_back(abs);
      }
      Node ret = rebuild ? nm->mkNode(cur.getKind(), children) : Node(cur);
      if (abstractable(ret))
      {
        ret = ret.getNumChildren() > 2 ? binarize(ret) : abstractNode(ret);
      }
      // Note: We do not write through `it` here: abstractNode() inserts into
      //       d_cache, which may have invalidated it (rehash). Since `cur` is
      //       already a key of d_cache, operator[] does not insert and thus
      //       cannot rehash.
      d_cache[cur] = rewrite(ret);
    }
    visit.pop_back();
  } while (!visit.empty());

  return d_cache.at(fact);
}

void AbstractionModule::notifyFact(TNode afact)
{
  std::vector<TNode> visit{afact};
  do
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (d_visited.contains(cur))
    {
      continue;
    }
    d_visited.insert(cur);
    auto it = d_abs2node.find(cur);
    if (it != d_abs2node.end())
    {
      d_relevant.insert(cur);
      // The operands of the abstracted term may contain abstraction constants,
      // e.g., `t1` for `t2 = bvmul(t1, c)`. The value of `t2` is only
      // consistent if the value of `t1` is.
      visit.insert(visit.end(), it->second.begin(), it->second.end());
      continue;
    }
    // Note: In contrast to abstract(), we cannot skip terms of other theories
    //       here, since the theory of a node of `afact` may differ from the
    //       theory of the node it abstracts. For example, with
    //       --theoryof-mode=term, `(= (bvmul x x) 2)` is owned by THEORY_BV,
    //       but its abstraction `(= t 2)` is owned by THEORY_UF (`t` is a
    //       variable). Descending into terms of other theories is harmless,
    //       every node is visited at most once per user context.
    visit.insert(visit.end(), cur.begin(), cur.end());
  } while (!visit.empty());
}

bool AbstractionModule::isAdded(const Node& lemma)
{
  return d_added.contains(rewrite(lemma));
}

void AbstractionModule::addLemma(std::vector<Node>& lemmas, const Node& lemma)
{
  Node rlemma = rewrite(lemma);
  Assert(!d_added.contains(rlemma));
  d_added.insert(rlemma);
  lemmas.push_back(lemma);
}

void AbstractionModule::check(std::vector<Node>& lemmas,
                              std::vector<Node>& bbAtoms)
{
  ++d_stats.d_numChecks;
  NodeManager* nm = nodeManager();
  Node falseNode = nm->mkConst(false);
  std::vector<Node> args(3);
  std::vector<Node> vals(3);
  for (const auto& [t, n] : d_abs2node)
  {
    // Only refine relevant abstractions, see d_relevant.
    //
    // Note: We iterate over d_abs2node rather than over d_relevant, i.e., we
    //       do not refine in the order in which facts were asserted. The
    //       order in which terms are refined determines the order of the
    //       refinement lemmas, which can considerably affect performance.
    if (!d_relevant.contains(t))
    {
      continue;
    }
    Assert(abstractable(n));
    Assert(n.getNumChildren() == 2);
    // A term that was refined via tier 4 is fully constrained by the
    // bit-blasted circuit, there is nothing left to refine. Note that such a
    // term may still look inconsistent below if the current assignment does
    // not reflect the circuit yet (the circuit is added together with the
    // tier-4 lemma, the assignment reflects it once the SAT solver processed
    // it), in which case adding further lemmas would not make progress.
    if (d_bitblasted.contains(t))
    {
      continue;
    }
    Kind kind = n.getKind();
    TNode x = n[0];
    TNode s = n[1];
    Node xval = d_bv->getValue(x);
    Node sval = d_bv->getValue(s);
    Node tval = d_bv->getValue(t);
    Assert(xval.isConst() && sval.isConst() && tval.isConst());

    // The abstraction `t = op(x, s)` is consistent with the model iff the
    // actual operator applied to the operand values equals the value of `t`.
    // If so, there is nothing to refine for this node.
    Node value = rewrite(nm->mkNode(kind, xval, sval));
    if (value == tval)
    {
      continue;
    }

    // Tier 1/2: add the FIRST Table-2 lemma scheme (in registry order, which
    // follows Bitwuzla's) that is violated under the current model, i.e.,
    // whose instantiation constant-folds to false when x, s, t are substituted
    // by their model values. Only one lemma is added per term per refinement
    // round (as in Bitwuzla), so the SAT solver is not swamped with all
    // violated schemes at once.
    //
    // Note: We do not use the Evaluator here since it only substitutes
    //       *variable* keys (it matches `args` entries only for nodes with
    //       isVar()) and leaves a compound key unsubstituted (thus would
    //       evaluate to a non-constant, and so miss the violation).
    args = {x, s, t};
    vals = {xval, sval, tval};
    bool violated = false;
    for (const std::unique_ptr<AbstractionLemma>& lemma : d_lemmas.lemmas(kind))
    {
      Node inst = lemma->instance(x, s, t);
      if (inst.isNull())
      {
        inst = lemma->instance(x, s, t, xval, sval);
      }
      if (inst.isNull())
      {
        // Value lemma not applicable under the current model values (e.g. the
        // POW2 schemes when the value is not a power of two).
        continue;
      }
      Node subst =
          inst.substitute(args.begin(), args.end(), vals.begin(), vals.end());
      if (rewrite(subst) == falseNode)
      {
        // Skip schemes that were already added for this term. They cannot rule
        // out any model that was not ruled out before, thus adding them again
        // would not make progress. Continue with the next violated scheme.
        if (isAdded(inst))
        {
          ++d_stats.d_numLemmasSuppressed;
          continue;
        }
        addLemma(lemmas, inst);
        violated = true;
        break;
      }
    }
    // If a Table-2 lemma ruled out this spurious model, move on.
    if (violated)
    {
      ++d_stats.d_numLemmasTier12;
      continue;
    }

    // No tier-1/2 lemma violated, fall back to value instantiation if we have
    // not exhausted the instantiation budget for this term yet.
    uint64_t budget = utils::getSize(t) / d_valLimiter;
    auto itc = d_valueInstCount.find(t);
    uint64_t count = itc == d_valueInstCount.end() ? 0 : itc->second;
    if (count < budget)
    {
      // Tier 3: value instantiation.
      Node lemma =
          nm->mkNode(Kind::IMPLIES,
                     {nm->mkNode(Kind::AND, {x.eqNode(xval), s.eqNode(sval)}),
                      t.eqNode(value)});
      if (!isAdded(lemma))
      {
        addLemma(lemmas, lemma);
        d_valueInstCount.insert(t, count + 1);
        ++d_stats.d_numLemmasTier3;
        continue;
      }
      // We already added this value instantiation, escalate to tier 4 instead
      // of not making progress.
      ++d_stats.d_numLemmasSuppressed;
    }
    // Tier 4: bit-blasting fallback. Assert t = op(x, s), and bit-blast its
    // atom as is, i.e., build the real circuit; `t` is fully constrained from
    // now on.
    Node atom = t.eqNode(nm->mkNode(kind, x, s));
    addLemma(lemmas, atom);
    bbAtoms.push_back(atom);
    d_bitblasted.insert(t);
    ++d_stats.d_numLemmasTier4;
  }
}

#ifdef CVC5_ASSERTIONS
bool AbstractionModule::isModelConsistent()
{
  NodeManager* nm = nodeManager();
  for (const auto& [t, n] : d_abs2node)
  {
    if (!d_relevant.contains(t))
    {
      continue;
    }
    Assert(abstractable(n));
    Assert(n.getNumChildren() == 2);
    Node xval = d_bv->getValue(n[0]);
    Node sval = d_bv->getValue(n[1]);
    Node tval = d_bv->getValue(t);
    if (!xval.isConst() || !sval.isConst() || !tval.isConst())
    {
      continue;
    }
    if (rewrite(nm->mkNode(n.getKind(), xval, sval)) != tval)
    {
      return false;
    }
  }
  return true;
}
#endif

bool AbstractionModule::isAbstracted(TNode node) const
{
  auto it = d_cache.find(node);
  // Note: The cache also holds null visit markers (while abstract() runs) and
  //       rebuilt terms for nodes above an abstracted subterm. Hence, we also
  //       have to check if there exists a mapping in d_abs2node.
  return it != d_cache.end() && !it->second.isNull() && it->second != node
         && d_abs2node.find(it->second) != d_abs2node.end();
}

TNode AbstractionModule::getAbstraction(TNode node) const
{
  Assert(isAbstracted(node));
  return d_cache.at(node);
}

bool AbstractionModule::isRelevant(TNode t) const
{
  return d_relevant.contains(t);
}

}  // namespace abstract
}  // namespace bv
}  // namespace theory
}  // namespace cvc5::internal
