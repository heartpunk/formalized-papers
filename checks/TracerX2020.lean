import Papers.tracerx_fase_2020.Report.Signed
import Papers.tracerx_fase_2020.Main
import Papers.tracerx_fase_2020.Report.Abduction
import Papers.tracerx_fase_2020.Report.Traversal
import Papers.tracerx_fase_2020.Report.Example
import Papers.tracerx_fase_2020.Report.Printed

open Papers.tracerx_fase_2020

#print axioms subsumed_safe
#print axioms suffix_wp_exact
#print axioms interpolant_exact_for_all_choices
#print axioms first_update_wp
#print axioms root_interpolant_exact
#print axioms all_paths_complete
#print axioms explored_paths_exact
#print axioms path_counts
#print axioms explored_outcomes
#print axioms interpolant_check_iff
#print axioms checked_prune_safe
#print axioms right_subtree_safe
#print axioms pruning_preserves_failure
#print axioms example_safe
#print axioms learn_exact
#print axioms learned_suffix_exact
#print axioms learned_root_exact
#print axioms fixed_choice_gap
#print axioms traversal_example
#print axioms fallback_exact
#print axioms traverse_preserves_failure

open Papers.tracerx_fase_2020.Report

#print axioms star_of_local
#print axioms empty_frame
#print axioms cancel_frame
#print axioms frame
#print axioms holds_append
#print axioms coreLoop_correct
#print axioms checked_sound
#print axioms Counterexample.exact_query
#print axioms Counterexample.theorem54_fails
#print axioms Counterexample.false_masks_error
#print axioms Example.representatives
#print axioms Example.exact_query
#print axioms Example.assignments
#print axioms Example.computation
#print axioms Example.reuse
#print axioms Example.safe_suffix
#print axioms Example.independent_t
#print axioms Printed.stale_far
#print axioms Printed.printed54_fails
#print axioms Example.impossible_exact
#print axioms Example.first_visit
#print axioms Example.cache_hit
#print axioms Example.visits
#print axioms Example.numeric_key
#print axioms Signed.prefix_bound
#print axioms Signed.extremes
#print axioms Signed.printed_iff
#print axioms Signed.coverage_fails
#print axioms Signed.safe_iff
#print axioms Signed.prefix_safe
#print axioms Signed.two_misses
