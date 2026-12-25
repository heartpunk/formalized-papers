import Papers.jones_optimal_partial_evaluation.Comparisons
import Lean
import Papers.jones_optimal_partial_evaluation.Readings
import Papers.jones_optimal_partial_evaluation.InterpreterTyping
import Papers.jones_optimal_partial_evaluation.InterpreterHandlers
import Papers.jones_optimal_partial_evaluation.InterpreterEvidence
import Papers.jones_optimal_partial_evaluation.PrintedTyping
import Papers.jones_optimal_partial_evaluation.Representation
import Papers.jones_optimal_partial_evaluation.PreTyping
import Papers.jones_optimal_partial_evaluation.SpecializeHandlers
import Papers.jones_optimal_partial_evaluation.QuoteContext
import Papers.jones_optimal_partial_evaluation.AuxTyping
import Papers.jones_optimal_partial_evaluation.KindSubstitution
import Papers.jones_optimal_partial_evaluation.EvidenceTyping
import Papers.jones_optimal_partial_evaluation.Renaming
import Papers.jones_optimal_partial_evaluation.Jones
import Papers.jones_optimal_partial_evaluation.Measures
import Papers.jones_optimal_partial_evaluation.Maximal
import Papers.jones_optimal_partial_evaluation.TypedSuspended
import Papers.jones_optimal_partial_evaluation.Suspended
import Papers.jones_optimal_partial_evaluation.TypedCost
import Papers.jones_optimal_partial_evaluation.Bounds
import Papers.jones_optimal_partial_evaluation.Search
import Papers.jones_optimal_partial_evaluation.LiteralDecode
import Papers.jones_optimal_partial_evaluation.Interpretation
import Papers.jones_optimal_partial_evaluation.PreDecode
import Papers.jones_optimal_partial_evaluation.HandlerReduction
import Papers.jones_optimal_partial_evaluation.Interpreter
import Papers.jones_optimal_partial_evaluation.Derivations
import Papers.jones_optimal_partial_evaluation.Literal
import Papers.jones_optimal_partial_evaluation.Quotation
import Papers.jones_optimal_partial_evaluation.Handlers
import Papers.jones_optimal_partial_evaluation.Evidence
import Papers.jones_optimal_partial_evaluation.Environment
import Papers.jones_optimal_partial_evaluation.Typing
import Papers.jones_optimal_partial_evaluation.TypedSyntax
import Papers.jones_optimal_partial_evaluation.DBInterpreter
import Papers.jones_optimal_partial_evaluation.DBLookup
import Papers.jones_optimal_partial_evaluation.Scott
import Papers.jones_optimal_partial_evaluation.Bridge
import Papers.jones_optimal_partial_evaluation.ChurchStrong
import Papers.jones_optimal_partial_evaluation.ChurchAffine
import Papers.jones_optimal_partial_evaluation.AnnotationProof
import Papers.jones_optimal_partial_evaluation.Context
import Papers.jones_optimal_partial_evaluation.Reordering
import Papers.jones_optimal_partial_evaluation.Safety
import Papers.jones_optimal_partial_evaluation.Postponement
import Papers.jones_optimal_partial_evaluation.Weak
import Papers.jones_optimal_partial_evaluation.Delay
import Papers.jones_optimal_partial_evaluation.Runs
import Papers.jones_optimal_partial_evaluation.Preservation
import Papers.jones_optimal_partial_evaluation.Confluence
import Papers.jones_optimal_partial_evaluation.Substitution
import Papers.jones_optimal_partial_evaluation.Numerals
import Papers.jones_optimal_partial_evaluation.Syntax
import Papers.jones_optimal_partial_evaluation.Parallel
import Papers.jones_optimal_partial_evaluation.Annotation
import Papers.jones_optimal_partial_evaluation.Counterexamples
import Papers.jones_optimal_partial_evaluation.Affine
import Papers.jones_optimal_partial_evaluation.Church
open Papers.jones_optimal_partial_evaluation
#print axioms cbv_unique
#print axioms run_unique
#print axioms Steps.conv
#print axioms specialize
#print axioms compile
#print axioms compiler
#print axioms generator
#print axioms mixpoint
#print axioms normalization_bound
#print axioms Church.pre_normal
#print axioms Church.rep_normal
#print axioms Church.decode
#print axioms Church.interprets
#print axioms Church.selfInterpreter
#print axioms Affine.erase_lift
#print axioms Affine.erase_plug
#print axioms Affine.erase_eval
#print axioms Affine.reflect_eval
#print axioms Affine.cost_iff
#print axioms Affine.speed_loss
#print axioms Affine.refute46
#print axioms eta_cost
#print axioms fourth
#print axioms cbv_bound
#print axioms Church.u_normal
#print axioms Affine.erase_mark
#print axioms Affine.erase_annotate
#print axioms Affine.omega_closed
#print axioms Affine.omega_only
#print axioms Affine.no_specialization
#print axioms Affine.SSR.parallel
#print axioms Affine.Red.trans
#print axioms Affine.Red.map
#print axioms Affine.Red.both
#print axioms Affine.Par.invert
#print axioms Affine.Par.serial
#print axioms Affine.Agrees.weaken
#print axioms Affine.Agrees.substitute
#print axioms Affine.Agrees.beta
#print axioms Affine.SSR.agrees
#print axioms Affine.Red.agrees
#print axioms Affine.scoped_loss
#print axioms Numerals.check_sound
#print axioms Numerals.original
#print axioms Numerals.not_printed
#print axioms Numerals.specialized
#print axioms Numerals.example_slowdown
#print axioms Affine.lift_lift
#print axioms Affine.cancel
#print axioms Affine.lift_plug
#print axioms Affine.plug_lift
#print axioms Affine.plug_plug
#print axioms Affine.Par.lifted
#print axioms Affine.Par.replace
#print axioms Affine.Arg.weaken
#print axioms Affine.Par.root
#print axioms Affine.Par.subst
#print axioms Affine.Arg.next
#print axioms Affine.diamond
#print axioms Affine.confluent
#print axioms Affine.unique
#print axioms Affine.WF.mono
#print axioms Affine.WF.spare
#print axioms Affine.WF.value
#print axioms Affine.WF.shifted
#print axioms Affine.WF.sub
#print axioms Affine.WF.ordinary_beta
#print axioms Affine.WF.affine_beta
#print axioms Affine.preservation
#print axioms Affine.trace_cost
#print axioms Affine.Trace.trans
#print axioms Affine.Trace.map
#print axioms Affine.combine
#print axioms Affine.decompose
#print axioms Affine.Trace.value
#print axioms Affine.delay
#print axioms Affine.SSR.subst_value
#print axioms Affine.SSR.subst_arg
#print axioms Affine.Weak.ssr
#print axioms Affine.Eval.weak
#print axioms Affine.Weak.cbv
#print axioms Affine.Prefix.cbv
#print axioms Affine.Weak.bound
#print axioms Affine.Prefix.bound
#print axioms Affine.Prefix.result
#print axioms Affine.WF.agrees
#print axioms Affine.WF.closed
#print axioms Affine.Closed.left
#print axioms Affine.Closed.right
#print axioms Affine.Closed.noVar
#print axioms Affine.Closed.step
#print axioms Affine.Red.oneStep
#print axioms Affine.toValue
#print axioms Affine.postpone
#print axioms Affine.front
#print axioms Affine.value_or_front
#print axioms Affine.progress
#print axioms Affine.Red.wf
#print axioms Affine.safety
#print axioms Affine.termination
#print axioms Affine.safe_app
#print axioms Affine.Weak.mem
#print axioms Affine.of_mem
#print axioms Affine.Red.counted
#print axioms Affine.Counted.red
#print axioms Affine.Counted.value
#print axioms Affine.Counted.append
#print axioms Affine.rearrange
#print axioms Affine.Trace.counted
#print axioms Affine.Prefix.red
#print axioms Affine.termination_run
#print axioms Affine.refuteB1
#print axioms Affine.unlimited_subst
#print axioms Affine.affine_subst
#print axioms Affine.closed_postpone
#print axioms Affine.annotate_wf
#print axioms Affine.erase_quoteBody
#print axioms Affine.erase_quoteA
#print axioms Affine.pre_wf
#print axioms Affine.body_wf
#print axioms Affine.quote_wf
#print axioms Affine.unquote_wf
#print axioms Affine.quoted
#print axioms Affine.decode
#print axioms Affine.annotate_pre
#print axioms Affine.interpreted
#print axioms Affine.church_strong
#print axioms Affine.normal_unique
#print axioms Affine.bridge
#print axioms Affine.church_ground
#print axioms Affine.church_cost
#print axioms Affine.Scott.fix_wf
#print axioms Affine.Scott.unfold_msint
#print axioms Affine.Scott.unfold_fix
#print axioms Affine.Scott.maximal
#print axioms Affine.Scott.decode_rep
#print axioms Affine.Scott.strong
#print axioms Affine.DB.stack_value
#print axioms Affine.DB.lookup_value
#print axioms Affine.DB.lookup_lift
#print axioms Affine.DB.lookup_plug
#print axioms Affine.DB.lookup_mark
#print axioms Affine.DB.lift_red
#print axioms Affine.DB.lookup_correct
#print axioms Affine.DB.emit_value
#print axioms Affine.DB.compile_pre
#print axioms Affine.DB.execute
#print axioms Affine.DB.strong
#print axioms Affine.Scott.erase_plain
#print axioms Affine.Scott.plain_decode
#print axioms Typed.erase_map
#print axioms Typed.erase_lift
#print axioms Typed.erase_sub
#print axioms Typed.constant_kind
#print axioms Typed.identity_kind
#print axioms Typed.printed_fold_ill_kinded
#print axioms Typed.repaired_fold_kind
#print axioms Typed.printed_no_tapp
#print axioms Typed.kinds_unchanged
#print axioms Typed.closed_typing
#print axioms Typed.inhabit_kind
#print axioms Typed.refl_redex
#print axioms Typed.refl_not_value
#print axioms Typed.refl_normal
#print axioms Typed.isAll_normal
#print axioms Typed.inst_normal
#print axioms Typed.strip_normal
#print axioms Typed.under_normal
#print axioms Typed.printed_isAll_counterexample
#print axioms Typed.wrap_normal
#print axioms Typed.preQuote_normal
#print axioms Typed.represent_normal
#print axioms Typed.printed_pre_redex
#print axioms Typed.printed_quote_redex
#print axioms Typed.literal_identity
#print axioms Typed.literal_pre_failure
#print axioms Typed.literal_quote_failure
#print axioms Typed.distinct_outputs
#print axioms Typed.both_typed
#print axioms Typed.erase_fold_handlers
#print axioms Typed.erase_isAll
#print axioms Typed.erase_inst
#print axioms Typed.erase_strip
#print axioms Typed.erase_under
#print axioms Typed.annotate_run
#print axioms Typed.project
#print axioms Typed.tabs_decode
#print axioms Typed.tapp_decode
#print axioms Typed.pre_decode
#print axioms Typed.run_handlers
#print axioms Typed.interpret
#print axioms Typed.literal_decode
#print axioms Typed.literal_interpret
#print axioms Affine.SSR.mem_next
#print axioms Affine.of_next
#print axioms Affine.results_sound
#print axioms Affine.results_complete
#print axioms Affine.search_exact
#print axioms Affine.scott_cost
#print axioms Affine.db_cost
#print axioms Typed.typed_cost
#print axioms Affine.search_dynamic
#print axioms Affine.suspended_cost
#print axioms Affine.no_three_results
#print axioms Typed.delayed_cost
#print axioms Typed.no_erased_result
#print axioms Affine.unique_maximum
#print axioms Experiment.shared_memo
#print axioms Experiment.shared_normal
#print axioms Affine.scott_interpreter
#print axioms Affine.db_interpreter
#print axioms Affine.search_unique
#print axioms Affine.search_cost
#print axioms Typed.Kinded.rename
#print axioms Typed.Equal.rename
#print axioms Typed.rename_beta
#print axioms Typed.tc_typed
#print axioms Typed.un_typed
#print axioms Typed.isAll_typed
#print axioms Typed.Kinded.beta
#print axioms Typed.cancel_beneath
#print axioms Typed.strip_typed
#print axioms Typed.inst_typed
#print axioms Typed.under_typed
#print axioms Typed.Der.kind
#print axioms Typed.target_raise
#print axioms Typed.tabs_at
#print axioms Typed.pre_typed
#print axioms Typed.represent_typed
#print axioms Typed.printed_quotation_failure
#print axioms Typed.sym_typed
#print axioms Typed.unAll_typed
#print axioms Typed.unAbs_typed
#print axioms Typed.unApp_typed
#print axioms Typed.unTabs_typed
#print axioms Typed.unTapp_typed
#print axioms Typed.unFold_typed
#print axioms Typed.unUnfold_typed
#print axioms Typed.interpreter_typed
#print axioms Typed.interpretation_typed

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.jones_optimal_partial_evaluation |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No Jones declarations found"
  logInfo m!"Checked axioms of {count} declarations."
