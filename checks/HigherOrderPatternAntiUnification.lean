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
import Lean

open Papers.higher_order_pattern_anti_unification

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
