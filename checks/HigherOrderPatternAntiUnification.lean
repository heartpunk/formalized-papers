import Papers.higher_order_pattern_anti_unification.WordLabels
import Papers.higher_order_pattern_anti_unification.Projected
import Papers.higher_order_pattern_anti_unification.WordSolve
import Papers.higher_order_pattern_anti_unification.WordRows
import Papers.higher_order_pattern_anti_unification.WordKey
import Papers.higher_order_pattern_anti_unification.WordFrame
import Papers.higher_order_pattern_anti_unification.LinkCost
import Papers.higher_order_pattern_anti_unification.ReferenceBridge
import Papers.higher_order_pattern_anti_unification.Images
import Papers.higher_order_pattern_anti_unification.Output
import Papers.higher_order_pattern_anti_unification.Linked
import Papers.higher_order_pattern_anti_unification.Calls
import Papers.higher_order_pattern_anti_unification.Partition
import Papers.higher_order_pattern_anti_unification.Sparse
import Papers.higher_order_pattern_anti_unification.FurtherExamples
import Papers.higher_order_pattern_anti_unification.Examples
import Papers.higher_order_pattern_anti_unification.Substitution
import Papers.higher_order_pattern_anti_unification.RuleExamples
import Papers.higher_order_pattern_anti_unification.Instantiation
import Papers.higher_order_pattern_anti_unification.Invariants
import Papers.higher_order_pattern_anti_unification.Transport
import Papers.higher_order_pattern_anti_unification.ClosurePatterns
import Papers.higher_order_pattern_anti_unification.RulePatterns
import Papers.higher_order_pattern_anti_unification.Terminal
import Papers.higher_order_pattern_anti_unification.Normalization
import Papers.higher_order_pattern_anti_unification.NormalizationSound
import Papers.higher_order_pattern_anti_unification.InstanceInversion
import Papers.higher_order_pattern_anti_unification.OccurrenceAgreement
import Papers.higher_order_pattern_anti_unification.MergeKeys
import Papers.higher_order_pattern_anti_unification.Phases
import Papers.higher_order_pattern_anti_unification.MergeTransport
import Papers.higher_order_pattern_anti_unification.ComposedMerge
import Papers.higher_order_pattern_anti_unification.DecompositionTrees
import Papers.higher_order_pattern_anti_unification.BoundSupport
import Papers.higher_order_pattern_anti_unification.TreeCovariance
import Papers.higher_order_pattern_anti_unification.Specialization
import Papers.higher_order_pattern_anti_unification.Leastness
import Papers.higher_order_pattern_anti_unification.Interleaving
import Papers.higher_order_pattern_anti_unification.ThreePhases
import Papers.higher_order_pattern_anti_unification.ExtendedSize
import Papers.higher_order_pattern_anti_unification.TrimmedArguments
import Papers.higher_order_pattern_anti_unification.BitTrie
import Papers.higher_order_pattern_anti_unification.KeySerialization
import Papers.higher_order_pattern_anti_unification.BatchedMerge
import Papers.higher_order_pattern_anti_unification.ExecutablePhases
import Papers.higher_order_pattern_anti_unification.Compact
import Papers.higher_order_pattern_anti_unification.Narrow
import Papers.higher_order_pattern_anti_unification.Coordinates
import Lean

open Papers.higher_order_pattern_anti_unification

#print axioms Compact.batch_spec
#print axioms Compact.batch_iff
#print axioms Compact.align_output
#print axioms Compact.compile_inputs
#print axioms Compact.prepare_count
#print axioms Compact.prepare_lookup
#print axioms Compact.restrictTo_sol
#print axioms Indexed.number
#print axioms Indexed.key_inj
#print axioms Indexed.first_rank
#print axioms Indexed.emit_spec
#print axioms State.indexGroups_spec
#print axioms State.indexGroups_visits
#print axioms State.merPlan_length
#print axioms State.merPlan_expand
#print axioms State.merPlan_correct
#print axioms antiUnifyImage_eq
#print axioms rankedWords_distinct
#print axioms rankScan_hit
#print axioms State.rankGroups_spec
#print axioms LongNormal.hasType
#print axioms matcher_unique
#print axioms matcher_sound
#print axioms matcher_complete
#print axioms fresh_closure_iff
#print axioms fresh_pair_closure_iff
#print axioms open_abstract
#print axioms Term.typeOf_substBound
#print axioms Term.typeOf_substFree
#print axioms BetaEtaStep.preservesType
#print axioms Term.substFinite_comp
#print axioms Conv.substFree
#print axioms generalizes_refl
#print axioms generalizes_trans
#print axioms etaExpand_correct
#print axioms Step.decreases
#print axioms step_terminates
#print axioms Steps.bound
#print axioms RuleExamples.one_step
#print axioms RuleExamples.result
#print axioms close_typeOf
#print axioms close_apply_eta
#print axioms etaExpand_conv
#print axioms AUP.instantiate
#print axioms State.witness_typed
#print axioms State.witness_instantiates
#print axioms LongNormal.openFresh
#print axioms Step.typedSubstitution
#print axioms Step.preservesWellFormed
#print axioms Step.preservesScoped
#print axioms Step.deltaTransport
#print axioms Steps.witnessTransport
#print axioms theorem_two_instances
#print axioms pattern_substitution
#print axioms closedCall_pattern
#print axioms Step.deltaPattern
#print axioms theorem_two_pattern
#print axioms theorem_two
#print axioms State.pending_progress
#print axioms State.terminal_iff
#print axioms State.terminal_reachable
#print axioms normal_generalization_exists
#print axioms LongNormal.normalize_eq
#print axioms BetaEtaStep.eval_eq
#print axioms Conv.normalize_eq
#print axioms LongNormal.unique_of_conv
#print axioms reify_reflect_realizes
#print axioms Typed.realizes
#print axioms Typed.normalize_correct
#print axioms longNormal_exists_unique
#print axioms normal_free_head_inversion
#print axioms normal_lam_instance
#print axioms normal_rigid_spine_instance
#print axioms repeated_free_head_pair_match
#print axioms free_head_depends_only_on_args
#print axioms store_mergeKey_iff
#print axioms reachable_terminal_key_unique
#print axioms State.two_phase_reachable
#print axioms merge_representatives
#print axioms Steps.preservesActiveFixed
#print axioms AUP.mergeImage_subst_compose
#print axioms merge_image_exists
#print axioms abstractedCall_instance
#print axioms Steps.subst_factor
#print axioms decomposition_tree_images
#print axioms initial_decomposition_tree
#print axioms free_head_support_subset
#print axioms abstractAll_support
#print axioms DecompTree.support
#print axioms Examples.example_one_merge_computes
#print axioms Examples.example_one_result_pattern
#print axioms Examples.collision_matcher_exists
#print axioms Examples.collision_inputs_normal
#print axioms Examples.collision_closures_distinct

-- Include every declaration in the package, including private helpers.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.higher_order_pattern_anti_unification |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No anti-unification declarations found"
  logInfo m!"Checked axioms of {count} declarations."

-- Executable regression: not a kernel theorem about this concrete value.
-- The general executable leastness theorem above certifies every well-formed input.
#eval do
  let expected := Examples.exampleOneResult.renameFree
    (fun v => if v = Examples.Y then ⟨"xxxxxxxxxxx",Examples.binary⟩ else v)
  unless antiUnifyReference Examples.exampleOneProblem == some expected do
    throw (IO.userError "Example 1 reference result differs from expected shared-head shape")
  unless (antiUnifyReferenceState Examples.exampleOneProblem).map (fun (s : State) => s.store.length) == some 1 do
    throw (IO.userError "Example 1 reference run did not retain exactly one disagreement")
  IO.println "Reference Example 1 passed: actual Abs/Dec/Sol/Mer output and one retained store representative."

-- The two disagreements at the end of Dec/Abs share the same two binders.
#eval do
  let q := Examples.exampleOneProblem
  let (frame, holes, args, count) := Compact.prepare q.left q.right
  unless holes.length == 2 && args.toList == [[1,0],[1,0]] do
    throw (IO.userError "Example 1 compact disagreements or their Sol vectors differ")
  let y := Term.free Examples.Y
  let calls := [y.apps [.bound 1, .bound 0], y.apps [.bound 0, .bound 1]]
  unless frame.plug calls == some (Examples.exampleOneResult, []) do
    throw (IO.userError "Example 1 compact phases did not reconstruct the printed result")
  IO.println s!"Compact Example 1 passed: two holes, two Sol vectors, {count} visits."

#eval do
  let q := Examples.exampleOneProblem
  let b := Compact.batch q.left q.right
  match b.keys with
  | [l, r] =>
    unless l == r do
      throw (IO.userError "Example 1 disagreements received different signatures")
  | _ => throw (IO.userError "Expected exactly two signatures")
  IO.println s!"Compact Example 1 signatures coincide after {b.visits} visits."

#print axioms Examples.further_least
#print axioms Examples.permutation_printed_overload
#eval do
  for (q, expected, n) in [(Examples.permutationProblem,
      Examples.permutationResult ⟨"g",Examples.ternary⟩, 1),
      (Examples.nestedProblem, Examples.nestedResult, 2)] do
    let rename := fun (v : Symbol) =>
      if v.ty = Examples.ternary then {v with name := "Y₁"} else {v with name := "Y₂"}
    let some result := antiUnifyReference q | throw (IO.userError "Example 1 failed")
    let heads := result.freeOccurrences.eraseDups
    unless heads.length == n && heads.all (fun x => !(q.variables.contains x)) do
      throw (IO.userError "Example 1 output does not share exactly the fresh heads expected")
    unless result.renameFree rename == expected do
      throw (IO.userError "Example 1 output mismatch after renaming")
    unless (antiUnifyReferenceState q).map (fun (s : State) => s.store.length) == some n do
      throw (IO.userError "Example 1 retained the wrong number of disagreements")
    IO.println s!"Further Example 1 reference output passed with {n} retained equations."
#print axioms Examples.Quadratic.expanded_size
#print axioms Sparse.partition_spec
#print axioms Compact.groups_iff
#eval do
  for (q, expected) in [(Examples.exampleOneProblem, [[0,1]]),
      (Examples.permutationProblem, [[0,1,2]]), (Examples.nestedProblem, [[0],[1]])] do
    let b := Compact.batch (q : AUP).left q.right
    let (gs,cost) := b.groups
    unless (gs == expected || gs.reverse == expected) do
      throw (IO.userError "Example 1 indexed grouping differs from printed sharing")
    IO.println s!"Example 1 compact classes {gs}, {cost} partition visits."
#print axioms Compact.batch_partition_cost
#print axioms Compact.groups_reference
#print axioms Compact.call_pattern
#eval do
  for (q,expected,n) in [(Examples.exampleOneProblem, Examples.exampleOneResult, 1),
      (Examples.permutationProblem, Examples.permutationResult ⟨"g",Examples.ternary⟩, 1),
      (Examples.nestedProblem, Examples.nestedResult, 2)] do
    let some p := Compact.materialize (q : AUP).left q.right |
      throw (IO.userError "Compact output missing")
    let heads := p.freeOccurrences.eraseDups
    unless heads.length == n && heads.all (fun x => !(q.variables.contains x)) do
      throw (IO.userError "Wrong compact sharing or freshness")
    let rename := fun (v : Symbol) =>
      if n == 1 || v.ty = Examples.ternary then {v with name := "Y₁"} else {v with name := "Y₂"}
    unless p.renameFree rename == expected do
      throw (IO.userError "Unexpected compact result")
    IO.println s!"Materialized Example 1 with {n} class heads."
#print axioms Compact.templates_spec
#print axioms Compact.materialize_pattern

-- Additional implementation regression. A function-typed bound head clashes
-- with a rigid constant. The output must actually expand the function argument.
#eval do
  let a := Examples.ι
  let u := Examples.unary
  let c := Term.const ⟨"c",a⟩
  let x := Term.lam u (.app (.bound 0) c)
  let y := Term.lam u c
  let expected := Term.lam u (.app (.free ⟨"x", .arr u a⟩) (.lam a (.app (.bound 1) (.bound 0))))
  unless Compact.materialize x y == some expected do
    throw (IO.userError "Function-typed binder lost its η-expansion")
  unless Compact.materialize x x == some x do
    throw (IO.userError "A rigid input with no holes should be preserved")
  IO.println "Higher-order argument and zero-hole regressions passed."
#print axioms Compact.materialize_generalizes
#print axioms Compact.materialize_least
#print axioms Compact.solve_least
#print axioms Compact.groups_charge
#print axioms Compact.connect_spec
#print axioms Compact.link_templates

#print axioms Compact.Words.code_inj
#print axioms Compact.Words.run_spec
#print axioms Compact.Words.run_least
#eval do
  let c := Term.const ⟨"c",Examples.ι⟩
  let x := Term.lam Examples.unary (.app (.bound 0) c)
  let y := Term.lam Examples.unary c
  let cases := [Examples.exampleOneProblem, Examples.permutationProblem, Examples.nestedProblem]
  for (t,s) in [(x,y),(x,x)] ++ cases.map (fun (q : AUP) => (q.left,q.right)) do
    let input := Compact.Words.encode t s
    let (some v,count) := Compact.Words.run input.1 input.2 |
      throw (IO.userError "No word solution")
    let limit := maxNameBytes (t.freeOccurrences ++ s.freeOccurrences)
    let some output := v.decode limit | throw (IO.userError "Word solution decode failed")
    unless some output == Compact.materialize t s do
      throw (IO.userError "Word execution changed the result")
    let n := t.nodeSize + s.nodeSize
    unless count ≤ 132*n+4 do throw (IO.userError "Word visit bound exceeded")
    IO.println s!"Word solution for {n} input nodes in {count} visits."

#print axioms Examples.reverse_generalities
#print axioms Examples.pre_merge_not_instance
#print axioms Compact.Words.compute_least

#print axioms Compact.Words.compute_labelled
#print axioms Compact.Words.compute_encoded
#eval do
  let c := Term.const ⟨"c",Examples.ι⟩
  let x := Term.lam Examples.unary (.app (.bound 0) c)
  let y := Term.lam Examples.unary c
  let cases := [Examples.exampleOneProblem, Examples.permutationProblem, Examples.nestedProblem]
  for (t,s) in [(x,y),(x,x)] ++ cases.map (fun (q : AUP) => (q.left,q.right)) do
    let input := Compact.Words.encode t s
    let xs := (Compact.Words.vocabulary t s).reverse
    let shifted := KeyToken.app :: xs
    let pairs := [input,(Compact.Words.ref shifted t,Compact.Words.ref shifted s)]
    let limit := maxNameBytes (t.freeOccurrences ++ s.freeOccurrences)
    for (l,r) in pairs do
      let (some tree,count) := Compact.Words.compute l r |
        throw (IO.userError "Missing projected tree")
      unless some (tree.render limit) == Compact.materialize t s do
        throw (IO.userError "Projection changed the result")
      let n := t.nodeSize + s.nodeSize
      unless count ≤ 144*n+4*shifted.length+7 do
        throw (IO.userError "Projected word visit bound exceeded")
      IO.println s!"Explicit tree for {n} nodes in {count} visits."
#print axioms Examples.last_merge_choices
