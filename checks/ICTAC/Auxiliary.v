From Stdlib Require Import Strings.String Logic.FunctionalExtensionality Lists.List Sets.Ensembles Relations.
From BigStepSymbEx Require Import Expr Maps Syntax Limits BigStep SmallStep Correspondence Direct.
From LeanImport Require Lean.
Require Import Port Compare.
Import Maps While.
Close Scope lean_scope.

(* Compare the types of the declarations after translating their arguments. *)
Ltac compare_types r l :=
  let P := type of r in let Q := type of l in exact (P <-> Holds Q).
Lemma upd_val v x n :
  ICTAC_update _ _ ICTAC_string_eqb (send_val v) (send_string x) (send_nat n) = send_val (update v x n).
Proof. exact (send_update send_nat v x n). Qed.
Lemma upd_sub s x e :
  ICTAC_update _ _ ICTAC_string_eqb (send_sub s) (send_string x) (send_a e) = send_sub (update s x e).
Proof. exact (send_update send_a s x e). Qed.
Ltac transport :=
  repeat first [rewrite holds_eq | rewrite holds_and | rewrite holds_iff | rewrite holds_or
    | rewrite holds_imp | rewrite holds_false | rewrite <- send_id
    | rewrite send_Aapply | rewrite send_Bapply | rewrite send_Aeval | rewrite send_Beval
    | rewrite send_Comp | rewrite upd_val | rewrite upd_sub
    | rewrite send_acc | rewrite send_pc | rewrite <- send_append
    | rewrite (eq_via _ _ read_send_val) | rewrite (eq_via _ _ read_send_sub)
    | rewrite (eq_via _ _ read_send_nat) | rewrite (eq_via _ _ read_send_bool)
    | rewrite (eq_via _ _ read_send_a) | rewrite (eq_via _ _ read_send_b)
    | rewrite (eq_via _ _ read_send_string) | rewrite (eq_via _ _ read_send_stmt)
    | rewrite (eq_via _ _ read_send_trace)].
Section TotalMaps.
Context {X A : Type} (e : HasEqb X) (d : ICTAC_HasEqb X) (x y : X) (m m' : X -> A) (v w : A).
Lemma op_match a b : ICTAC_HasEqb_eqb X d a b = send_bool (@eqb X e a b).
Proof. exact (compare_eqb (fun x:X => x) (fun x:X => x) (fun x => Logic.eq_refl x)
    (@eqb X e) (@eqb_spec X e) d a b). Qed.
Lemma checked_eqb_refl : ltac:(compare_types (@eqb_refl X e x) (ICTAC_eqb_refl X d x)).
Proof. rewrite holds_eq,op_match. exact (iff_sym (eq_via _ _ read_send_bool _ true)). Qed.
Lemma checked_eqb_neq : ltac:(compare_types (@eqb_neq X e x y) (ICTAC_eqb_neq X d x y)).
Proof.
  rewrite holds_iff,holds_eq,op_match. change ((@eqb X e x y = false <-> x <> y) <->
    (send_bool (@eqb X e x y) = send_bool false <-> Holds (Lean.eq x y -> Port.False))).
  rewrite (eq_via _ _ read_send_bool),holds_imp,holds_false,holds_eq. reflexivity.
Qed.
Lemma checked_apply_empty : ltac:(compare_types (@apply_empty X A x v) (ICTAC_apply_empty X A x v)).
Proof. rewrite holds_eq. reflexivity. Qed.
Lemma checked_update_eq : ltac:(compare_types (@update_eq X A e x m v) (ICTAC_update_eq X A d x m v)).
Proof. rewrite holds_eq,(generic_update e d). reflexivity. Qed.
Lemma checked_update_shadow : ltac:(compare_types (@update_shadow X A e m x v w) (ICTAC_update_shadow X A d m x v w)).
Proof. rewrite holds_eq,!(generic_update e d). reflexivity. Qed.
Lemma checked_update_comm : ltac:(compare_types (@update_comm X A e m x y v w) (ICTAC_update_comm X A d m x y v w)).
Proof. rewrite holds_imp,holds_eq,!(generic_update e d). unfold Ne,Not. transport. reflexivity. Qed.
Lemma checked_equal_maps : ltac:(compare_types (@equal_maps X A m m') (ICTAC_equal_maps X A m m')).
Proof. rewrite holds_imp,holds_eq,holds_forall. now setoid_rewrite holds_eq. Qed.
End TotalMaps.
Lemma checked_Aapply_id (e : Aexpr) :
  ltac:(compare_types (Aapply_id e) (ICTAC_Aapply_id (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_Bapply_id (b : Bexpr) :
  ltac:(compare_types (Bapply_id b) (ICTAC_Bapply_id (send_b b))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_sub (v : Valuation) (s : sub) (e : Aexpr) :
  ltac:(compare_types (comp_sub v s e) (ICTAC_comp_sub (send_val v) (send_sub s) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_subB (v : Valuation) (s : sub) (b : Bexpr) :
  ltac:(compare_types (comp_subB v s b) (ICTAC_comp_subB (send_val v) (send_sub s) (send_b b))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_id (v : Valuation) :
  ltac:(compare_types (comp_id v) (ICTAC_comp_id (send_val v))).
Proof. transport. reflexivity. Qed.
Lemma checked_asgn_sound (v : Valuation) (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_sound v s x e) (ICTAC_asgn_sound (send_val v) (send_sub s) (send_string x) (send_a e))).
Proof. transport. reflexivity. Qed.

Definition wrap {X : Type} (A : Ensemble X) := fun x => BoxP (A x).
Lemma boxed (p : Prop) : Holds (BoxP p) <-> p.
Proof. split; [intros [h]; now apply unbox|intro h; constructor; now constructor]. Qed.
Lemma pointwise {X : Type} (f g : ICTAC_Ensemble X) :
  Holds (Lean.eq f g) <-> forall x, Holds (f x) <-> Holds (g x).
Proof.
  rewrite holds_eq. split; [intros ->; tauto|intro i].
  extensionality x. apply imported_eq. apply propext. destruct (proj2 (holds_iff _ _) (i x)). assumption.
Qed.
Lemma set_eq {X : Type} (f g : Ensemble X) :
  f = g <-> forall x, f x <-> g x.
Proof.
  split; [intros ->; tauto|intro i]. apply Extensionality_Ensembles.
  split; intros x h; apply i; assumption.
Qed.
Lemma meet {X : Type} (A B : Ensemble X) x : Intersection _ A B x <-> A x /\ B x.
Proof. split; [intro h; inversion h; auto|intros [h k]; now constructor]. Qed.
Lemma top_set {X : Type} (x : X) : Full_set _ x <-> Holds Port.True.
Proof. split; [intro; constructor; constructor|intro; constructor]. Qed.
Lemma bottom_set {X : Type} (x : X) : Empty_set _ x <-> Logic.False.
Proof. split; intro h; inversion h. Qed.
Lemma one_set {X : Type} (x y : X) : Singleton _ x y <-> y = x.
Proof. split; [intro h; inversion h; reflexivity|intros ->; constructor]. Qed.

Ltac sets :=
  rewrite set_eq, pointwise; apply forall_iff_local; intro;
  unfold inverse_image, ICTAC_inverse_image, Complement, In, wrap,
    ICTAC_Complement, ICTAC_Intersection, ICTAC_Full_set, ICTAC_Empty_set, Not;
  repeat first [rewrite boxed | rewrite holds_and | rewrite holds_imp | rewrite holds_false
    | rewrite meet | rewrite top_set | rewrite bottom_set]; reflexivity.

Section Ensembles.
Context (X : Type) (A B C : Ensemble X) (f g : X -> X).
Lemma checked_intersect_full : ltac:(compare_types (@intersect_full X A)
  (ICTAC_intersect_full X (wrap A))).
Proof. sets. Qed.
Lemma checked_intersect_full' : ltac:(compare_types (@intersect_full' X A)
  (ICTAC_intersect_full' X (wrap A))).
Proof. sets. Qed.
Lemma checked_intersect_comm : ltac:(compare_types (@intersect_comm X A B)
  (ICTAC_intersect_comm X (wrap A) (wrap B))).
Proof. sets. Qed.
Lemma checked_intersect_assoc : ltac:(compare_types (@intersect_assoc X A B C)
  (ICTAC_intersect_assoc X (wrap A) (wrap B) (wrap C))).
Proof. sets. Qed.
Lemma checked_inverse_id : ltac:(compare_types (@inverse_id X A)
  (ICTAC_inverse_id X (wrap A))).
Proof. sets. Qed.
Lemma checked_inverse_full : ltac:(compare_types (@inverse_full X f)
  (ICTAC_inverse_full X f)).
Proof. sets. Qed.
Lemma checked_inverse_empty : ltac:(compare_types (@inverse_empty X f)
  (ICTAC_inverse_empty X f)).
Proof. sets. Qed.
Lemma checked_inverse_complement : ltac:(compare_types (@inverse_complement X f A)
  (ICTAC_inverse_complement X f (wrap A))).
Proof. sets. Qed.
Lemma checked_inverse_intersection : ltac:(compare_types (@inverse_intersection X f A B)
  (ICTAC_inverse_intersection X f (wrap A) (wrap B))).
Proof. sets. Qed.
Lemma checked_inverse_inverse : ltac:(compare_types (@inverse_inverse X f g A)
  (ICTAC_inverse_inverse X f g (wrap A))).
Proof. sets. Qed.
End Ensembles.

Section Iteration.
Context (X : Type) (n : nat) (f : X -> X) (x y z : X).
Lemma checked_n_fold_inversion : ltac:(compare_types (@n_fold_inversion X n f x)
  (ICTAC_n_fold_inversion X (send_nat n) f x)).
Proof. rewrite holds_eq,iterate_transport. rewrite <- (iterate_transport f (S n) x). reflexivity. Qed.
Lemma checked_n_fold_step : ltac:(compare_types (@n_fold_step X n f x y)
  (ICTAC_n_fold_step X (send_nat n) f x y)).
Proof.
  rewrite holds_imp,holds_exists. rewrite holds_eq,<- (iterate_transport f (S n) x). apply iff_refl_impl.
  apply ex_iff_morphism. intro u. now rewrite holds_and,!holds_eq,iterate_transport.
Qed.
Lemma checked_n_fold_construct : ltac:(compare_types (@n_fold_construct X n f x y z)
  (ICTAC_n_fold_construct X (send_nat n) f x y z)).
Proof. rewrite !holds_imp,!holds_eq,iterate_transport. rewrite <- (iterate_transport f (S n) x). reflexivity. Qed.
End Iteration.
Definition send_o {X : Type} := @send_option X X (fun x => x).
Lemma o_some {X : Type} (a : option X) b :
  Holds (Lean.eq (send_o a) (Option_some_inst1 _ b)) <-> a = Some b.
Proof. rewrite holds_eq. destruct a; cbn; split; intro h; try discriminate; now inversion h. Qed.
Lemma o_none {X : Type} (a : option X) :
  Holds (Lean.eq (send_o a) (Option_none_inst1 _)) <-> a = None.
Proof. rewrite holds_eq. destruct a; cbn; split; intro h; try discriminate; reflexivity. Qed.
Section Options.
Context (X Y : Type) (a : option X) (f : X -> option Y) (y : Y).
Lemma bind_o : ICTAC_option_bind _ _ (send_o a) (fun x => send_o (f x)) = send_o (option_bind a f).
Proof. destruct a; reflexivity. Qed.
Lemma inversion_result :
  Holds (Port.Exists X (fun x => Lean.And (Lean.eq (send_o a) (Option_some_inst1 _ x))
    (Lean.eq (send_o (f x)) (Option_some_inst1 _ y)))) <-> exists x, a = Some x /\ f x = Some y.
Proof. rewrite holds_exists. apply ex_iff_morphism. intro x. now rewrite holds_and,!o_some. Qed.
Lemma checked_option_inversion : ltac:(compare_types (@option_inversion X Y a f y)
  (ICTAC_option_inversion X Y (send_o a) (fun x => send_o (f x)) y)).
Proof. now rewrite holds_imp,bind_o,o_some,inversion_result. Qed.
Lemma checked_lessdef_refl : ltac:(compare_types (@lessdef_refl X a) (ICTAC_lessdef_refl X (send_o a))).
Proof. apply lessdef_transport. Qed.
Lemma checked_option_bind_mono (b : option X) (g : X -> option Y) :
  ltac:(compare_types (option_bind_mono X Y a b f g)
    (ICTAC_option_bind_mono X Y (send_o a) (send_o b) (fun x => send_o (f x)) (fun x => send_o (g x)))).
Proof.
  rewrite !holds_imp,holds_forall,bind_o.
  assert (E : ICTAC_option_bind _ _ (send_o b) (fun x => send_o (g x)) = send_o (option_bind b g)) by (destruct b;reflexivity).
  rewrite E.
  apply impl_match; [apply lessdef_transport|apply impl_match; [apply forall_iff_local; intro| ];apply lessdef_transport].
Qed.
End Options.

Section Closures.
Context (X : Type) (R : X -> X -> Prop).
Definition relL := fun x y => BoxP (R x y).

Lemma clos_n1 x y : Holds (ICTAC_clos_refl_trans_n1 X relL x y) <-> clos_refl_trans_n1 _ R x y.
Proof.
  split.
  - intros [h]. apply unbox. induction h.
    + constructor; constructor.
    + constructor. econstructor 2; apply unbox; eassumption.
  - intro h. constructor. induction h.
    + constructor.
    + econstructor 2; [constructor; eassumption|assumption].
Qed.

Lemma clos_1n x y : Holds (ICTAC_clos_refl_trans_1n X relL x y) <-> clos_refl_trans_1n _ R x y.
Proof.
  split.
  - intros [h]. apply unbox. induction h.
    + constructor; constructor.
    + constructor. econstructor 2; apply unbox; eassumption.
  - intro h. constructor. induction h.
    + constructor.
    + econstructor 2; [constructor; eassumption|assumption].
Qed.

Lemma checked_clos_rtn1_rt1n (x y : X) :
  ltac:(compare_types (@clos_rtn1_rt1n X R x y) (ICTAC_clos_rtn1_rt1n X relL x y)).
Proof. now rewrite holds_imp,clos_n1,clos_1n. Qed.

Lemma checked_clos_rt1n_rtn1 (x y : X) :
  ltac:(compare_types (@clos_rt1n_rtn1 X R x y) (ICTAC_clos_rt1n_rtn1 X relL x y)).
Proof. now rewrite holds_imp,clos_n1,clos_1n. Qed.

Lemma checked_clos_rt1n_rtn1_iff (x y : X) :
  ltac:(compare_types (@clos_rt1n_rtn1_iff X R x y) (ICTAC_clos_rt1n_rtn1_iff X relL x y)).
Proof. now rewrite holds_iff,clos_n1,clos_1n. Qed.
End Closures.

Section Lists.
Context (X : Type).
Fixpoint to_list (xs : list X) : List_inst1 X :=
  match xs with
  | nil => List_nil_inst1 X
  | cons x l => List_cons_inst1 X x (to_list l)
  end.
Fixpoint of_list (xs : List_inst1 X) : list X :=
  match xs with
  | List_nil_inst1 _ => nil
  | List_cons_inst1 _ x l => cons x (of_list l)
  end.
Lemma list_left xs : of_list (to_list xs) = xs.
Proof. induction xs; cbn; congruence. Qed.
Lemma list_right xs : to_list (of_list xs) = xs.
Proof. induction xs; cbn; congruence. Qed.
Definition joinL := HAppend_hAppend_inst7 (List_inst1 X) (List_inst1 X) (List_inst1 X)
  (instHAppendOfAppend_inst1 _ (List_instAppend_inst1 X)).
Lemma join_match xs ys : joinL (to_list xs) (to_list ys) = to_list (xs ++ ys).
Proof. induction xs; [reflexivity |exact (f_equal (List_cons_inst1 _ _) IHxs)]. Qed.
Lemma checked_app_tail_inj (a b c : list X) :
  ltac:(compare_types (@app_tail_inj X a b c) (ICTAC_app_tail_inj X (to_list a) (to_list b) (to_list c))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. now rewrite !join_match,!(eq_via _ _ list_left). Qed.

Lemma checked_app_nil_unique_r (a b : list X) :
  ltac:(compare_types (@app_nil_unique_r X a b) (ICTAC_app_nil_unique_r X (to_list a) (to_list b))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. rewrite join_match,(eq_via _ _ list_left).
  apply iff_refl_impl. exact (iff_sym (eq_via _ _ list_left b nil)). Qed.

Lemma checked_app_nil_unique_l (a b : list X) :
  ltac:(compare_types (@app_nil_unique_l X a b) (ICTAC_app_nil_unique_l X (to_list a) (to_list b))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. rewrite join_match,(eq_via _ _ list_left).
  apply iff_refl_impl. exact (iff_sym (eq_via _ _ list_left b nil)). Qed.
End Lists.

Lemma checked_denot_id_sub : ltac:(compare_types denot_id_sub ICTAC_denot_id_sub).
Proof.
  rewrite holds_eq. unfold ICTAC_denot_sub,denot_sub. rewrite <- send_id.
  split; intro h; extensionality v.
  - rewrite <- (send_read_val v), send_Comp. exact (f_equal send_val (f_equal (fun f => f (read_val v)) h)).
  - pose proof (f_equal (fun f => f (send_val v)) h) as i. cbn beta in i.
    rewrite send_Comp in i. now apply (eq_via _ _ read_send_val) in i.
Qed.

Lemma both_and (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> ((P /\ R) <-> (Q /\ S)).
Proof. intros i j. now rewrite i,j. Qed.
Lemma both_or (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> ((P \/ R) <-> (Q \/ S)).
Proof. intros i j. now rewrite i,j. Qed.
Lemma both_iff (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> ((P <-> R) <-> (Q <-> S)).
Proof. intros i j. now rewrite i,j. Qed.
Ltac logic_step :=
  lazymatch goal with
  | |- (_ <-> _) <-> Holds (Iff _ _) => rewrite holds_iff; apply both_iff
  | |- (_ /\ _) <-> Holds (Lean.And _ _) => rewrite holds_and; apply both_and
  | |- (_ \/ _) <-> Holds (Lean.Or _ _) => rewrite holds_or; apply both_or
  | |- (~ _) <-> Holds (Not _) => unfold not,Not; rewrite holds_imp; apply impl_match
  | |- (_ -> _) <-> Holds (_ -> _) => rewrite holds_imp; apply impl_match
  | |- Logic.False <-> Holds Port.False => symmetry; apply holds_false
  end.

Lemma append_transport a b : append (send_trace a) (send_trace b) = send_trace (a ++ b).
Proof. symmetry. apply send_append. Qed.
Ltac traces :=
  repeat first [logic_step
   | match goal with
     | |- (exists _, _) <-> _ => rewrite (exists_via _ _ send_read_trace); apply ex_iff_morphism; intro
     | |- (forall _, _) <-> _ => rewrite (partial_iff _ _ send_read_trace); apply forall_iff_local; intro
     | |- red__S ?x ?y <-> _ => exact (step_correspondence x y)
     | |- red_star__S ?x ?y <-> _ => exact (star_correspondence x y)
     | |- canonical ?p ?t <-> _ => exact (canonical_correspondence p t)
     | |- feasible ?t <-> _ => exact (feasible_correspondence t)
     | |- @eq _ ?x ?y <-> _ => rewrite holds_eq,<- (eq_via _ _ read_send_trace x y); repeat rewrite send_append; reflexivity
     | |- @eq Stmt ?x ?y <-> _ => rewrite holds_eq; exact (iff_sym (eq_via _ _ read_send_stmt x y))
     end
   | progress fold append | rewrite append_transport];
  try reflexivity; match goal with |- ?G => fail 1 G end.
Lemma checked_trace_extends_step (p : Stmt) (q : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (trace_extends_step p q s t) (ICTAC_trace_extends_step (send_stmt p) (send_stmt q) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_trace_extends (p : Stmt) (q : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (trace_extends p q s t) (ICTAC_trace_extends (send_stmt p) (send_stmt q) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_trace_extends_cons (p : Stmt) (q : Stmt) (a : trace_step) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (trace_extends_cons p q a s t) (ICTAC_trace_extends_cons (send_stmt p) (send_stmt q) (send_event a) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_trans_append (p : Stmt) (q : Stmt) (r : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (trans_append p q r s t) (ICTAC_trans_append (send_stmt p) (send_stmt q) (send_stmt r) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_empty_to_empty (p : Stmt) (q : Stmt) (t : trace__S) :
  ltac:(compare_types (empty_to_empty p q t) (ICTAC_empty_to_empty (send_stmt p) (send_stmt q) (send_trace t))).
Proof. traces. Qed.
Lemma checked_empty_to_empty_step (p : Stmt) (q : Stmt) (t : trace__S) :
  ltac:(compare_types (empty_to_empty_step p q t) (ICTAC_empty_to_empty_step (send_stmt p) (send_stmt q) (send_trace t))).
Proof. traces. Qed.
Lemma checked_skip_terminates (t : trace__S) (y : (trace__S*Stmt)) :
  ltac:(compare_types (skip_terminates t y) (ICTAC_skip_terminates (send_trace t) (send_state y))).
Proof. traces. Qed.
Lemma checked_skip_non_productive (p : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (skip_non_productive p s t) (ICTAC_skip_non_productive (send_stmt p) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_prefix_step (s : trace__S) (t : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (prefix_step s t p q) (ICTAC_prefix_step (send_trace s) (send_trace t) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_prefix_star (s : trace__S) (t : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (prefix_star s t p q) (ICTAC_prefix_star (send_trace s) (send_trace t) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_canonical_extends (p : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (canonical_extends p s t) (ICTAC_canonical_extends (send_stmt p) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_sequence_star (p : Stmt) (r : Stmt) (t : trace__S) (u : trace__S) (q : Stmt) :
  ltac:(compare_types (sequence_star p r t u q) (ICTAC_sequence_star (send_stmt p) (send_stmt r) (send_trace t) (send_trace u) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_prefix_irrelevant_step (a : trace_step) (t : trace__S) (u : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (prefix_irrelevant_step a t u p q) (ICTAC_prefix_irrelevant_step (send_event a) (send_trace t) (send_trace u) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_prefix_irrelevant_cons (a : trace_step) (t : trace__S) (u : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (prefix_irrelevant_cons a t u p q) (ICTAC_prefix_irrelevant_cons (send_event a) (send_trace t) (send_trace u) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_prefix_irrelevant (s : trace__S) (t : trace__S) (u : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (prefix_irrelevant s t u p q) (ICTAC_prefix_irrelevant (send_trace s) (send_trace t) (send_trace u) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_canonical_skip (t : trace__S) :
  ltac:(compare_types (canonical_skip t) (ICTAC_canonical_skip (send_trace t))).
Proof. traces. Qed.
Lemma checked_canonical_asgn (t : trace__S) (x : string) (e : Aexpr) :
  ltac:(compare_types (canonical_asgn t x e) (ICTAC_canonical_asgn (send_trace t) (send_string x) (send_a e))).
Proof. traces. Qed.
Lemma checked_canonical_if (b : Bexpr) (p : Stmt) (q : Stmt) (t : trace__S) :
  ltac:(compare_types (canonical_if b p q t) (ICTAC_canonical_if (send_b b) (send_stmt p) (send_stmt q) (send_trace t))).
Proof. traces. Qed.
Lemma checked_canonical_while (b : Bexpr) (p : Stmt) (t : trace__S) :
  ltac:(compare_types (canonical_while b p t) (ICTAC_canonical_while (send_b b) (send_stmt p) (send_trace t))).
Proof. traces. Qed.
Lemma checked_concat_sequence (p : Stmt) (q : Stmt) (s : trace__S) (t : trace__S) :
  ltac:(compare_types (concat_sequence p q s t) (ICTAC_concat_sequence (send_stmt p) (send_stmt q) (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma checked_sequence_splits_step (p : Stmt) (r : Stmt) (q : Stmt) (s : trace__S) (t : trace__S) (u : trace__S) :
  ltac:(compare_types (sequence_splits_step p r q s t u) (ICTAC_sequence_splits_step (send_stmt p) (send_stmt r) (send_stmt q) (send_trace s) (send_trace t) (send_trace u))).
Proof. traces. Qed.
Lemma checked_sequence_splits (p : Stmt) (q : Stmt) (t : trace__S) (s : trace__S) :
  ltac:(compare_types (sequence_splits p q t s) (ICTAC_sequence_splits (send_stmt p) (send_stmt q) (send_trace t) (send_trace s))).
Proof. traces. Qed.
Lemma checked_sequence_concat (u : trace__S) (p : Stmt) (q : Stmt) :
  ltac:(compare_types (sequence_concat u p q) (ICTAC_sequence_concat (send_trace u) (send_stmt p) (send_stmt q))).
Proof. traces. Qed.
Lemma checked_canonical_loop_end (b : Bexpr) (p : Stmt) (t : trace__S) :
  ltac:(compare_types (canonical_loop_end b p t) (ICTAC_canonical_loop_end (send_b b) (send_stmt p) (send_trace t))).
Proof. traces. Qed.
Lemma checked_empty_feasible :
  ltac:(compare_types (empty_feasible ) (ICTAC_empty_feasible )).
Proof. traces. Qed.
Lemma checked_feasible_app (s : trace__S) (t : trace__S) :
  ltac:(compare_types (feasible_app s t) (ICTAC_feasible_app (send_trace s) (send_trace t))).
Proof. traces. Qed.
Lemma val_ext (f g : ICTAC_Ensemble ICTAC_Valuation) :
  Holds (Lean.eq f g) <-> forall x, Holds (f (send_val x)) <-> Holds (g (send_val x)).
Proof.
  rewrite holds_eq. split; [intros ->; tauto|intro i].
  extensionality x. rewrite <- (send_read_val x).
  apply imported_eq. apply propext. destruct (proj2 (holds_iff _ _) (i (read_val x))). assumption.
Qed.
Lemma bool_equality b c :
  Holds (Lean.eq (send_bool b) (send_bool c)) <-> b = c.
Proof. rewrite holds_eq. apply (eq_via _ _ read_send_bool). Qed.
Lemma Btrue b : Holds (Lean.eq (send_bool b) Bool_true) <-> b = true.
Proof. exact (bool_equality b true). Qed.
Lemma Bfalse b : Holds (Lean.eq (send_bool b) Bool_false) <-> b = false.
Proof. exact (bool_equality b false). Qed.
Ltac boolsets :=
  first [rewrite set_eq,val_ext; apply forall_iff_local; intro; apply both_iff | idtac];
  unfold Complement,In,not,ICTAC_Complement,ICTAC_Intersection,ICTAC_Empty_set,ICTAC_Full_set,
    inverse_image,ICTAC_inverse_image,ICTAC_denot_sub,denot_sub,Not;
  repeat first [logic_step | progress unfold In, not | rewrite send_Bapply | rewrite send_Comp
    | match goal with
      | |- denot__B ?b ?v <-> _ => exact (iff_sym (send_condition b v))
      | |- _ <-> Holds (ICTAC_denot__B _ _) => rewrite send_condition
      end
    | rewrite holds_false | progress unfold In, not | rewrite meet | rewrite bottom_set | rewrite top_set

    | rewrite send_Beval | rewrite Btrue | rewrite Bfalse | reflexivity];
    match goal with |- ?G => fail 1 G end.
Lemma checked_denotB_true (v : Valuation) (b : Bexpr) :
  ltac:(compare_types (denotB_true v b) (ICTAC_denotB_true (send_val v) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_false (v : Valuation) (b : Bexpr) :
  ltac:(compare_types (denotB_false v b) (ICTAC_denotB_false (send_val v) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_top :
  ltac:(compare_types (denotB_top ) (ICTAC_denotB_top )).
Proof. boolsets. Qed.
Lemma checked_denotB_bot :
  ltac:(compare_types (denotB_bot ) (ICTAC_denotB_bot )).
Proof. boolsets. Qed.
Lemma checked_denotB_neg (b : Bexpr) :
  ltac:(compare_types (denotB_neg b) (ICTAC_denotB_neg (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_and (b : Bexpr) (c : Bexpr) :
  ltac:(compare_types (denotB_and b c) (ICTAC_denotB_and (send_b b) (send_b c))).
Proof. boolsets. Qed.
Lemma checked_inverse_denotB (s : sub) (b : Bexpr) :
  ltac:(compare_types (inverse_denotB s b) (ICTAC_inverse_denotB (send_sub s) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denot_sub_sound (s : sub) (v : Valuation) (e : Aexpr) :
  ltac:(compare_types (denot_sub_sound s v e) (ICTAC_denot_sub_sound (send_sub s) (send_val v) (send_a e))).
Proof. unfold ICTAC_denot_sub,denot_sub. transport. reflexivity. Qed.

Definition send_family (ts : indexed trace__S) := fun n => send_trace (ts (read_nat n)).
Definition read_family (ts : ICTAC_indexed ICTAC_trace__S) := fun n => read_trace (ts (send_nat n)).
Lemma family_right ts : send_family (read_family ts) = ts.
Proof. extensionality n. unfold send_family,read_family. now rewrite send_read_nat,send_read_trace. Qed.
Lemma lt_transfer n m : n < m <-> Holds (Lean.Nat_le (send_nat (S n)) (send_nat m)).
Proof.
  split; [intro h; constructor; exact (send_le_proof (S n) m h)|intros [h]].
  pose proof (read_le_proof _ _ h) as k. change (read_nat (send_nat (S n)) <= read_nat (send_nat m)) in k.
  now rewrite !read_send_nat in k.
Qed.
Ltac indexed_traces :=
  repeat first [logic_step
    | match goal with
      | |- (exists _ : nat, _) <-> _ => rewrite (exists_via _ _ send_read_nat); apply ex_iff_morphism; intro
      | |- (exists _, _) <-> _ => rewrite (exists_via _ _ family_right); apply ex_iff_morphism; intro
      | |- (forall _ : nat, _) <-> _ => rewrite (partial_iff _ _ send_read_nat); apply forall_iff_local; intro
      | |- ?n < ?m <-> _ => exact (lt_transfer n m)
      | |- canonical ?p ?t <-> _ => rewrite (canonical_correspondence p t)
      | |- ?x = ?y <-> Holds _ => rewrite holds_eq,<- (eq_via _ _ read_send_trace x y)
      end
    | progress unfold send_family | rewrite read_send_nat | rewrite send_append
    | rewrite loop_trace_transport | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_canonical_loop (b : Bexpr) (p : Stmt) (t : trace__S) :
  ltac:(compare_types (canonical_loop b p t) (ICTAC_canonical_loop (send_b b) (send_stmt p) (send_trace t))).
Proof. indexed_traces. Qed.
Lemma checked_loop_canonical (b : Bexpr) (p : Stmt) (m : nat) (ts : (indexed(trace__S))) :
  ltac:(compare_types (loop_canonical b p m ts) (ICTAC_loop_canonical (send_b b) (send_stmt p) (send_nat m) (send_family ts))).
Proof. indexed_traces. Qed.
Lemma checked_build_loop_ts_extentionally_eq (b : Bexpr) (m : nat) (ts : (indexed(trace__S))) (us : (indexed(trace__S))) :
  ltac:(compare_types (build_loop_ts_extentionally_eq b m ts us) (ICTAC_build_loop_ts_extentionally_eq (send_b b) (send_nat m) (send_family ts) (send_family us))).
Proof. indexed_traces. Qed.

Lemma point_val (f g : Valuation -> Valuation) : f = g <-> forall v, f v = g v.
Proof. split; [intros ->; auto|apply functional_extensionality]. Qed.
Lemma point_valL (f g : ICTAC_Valuation -> ICTAC_Valuation) :
  Holds (Lean.eq f g) <-> forall v, Holds (Lean.eq (f (send_val v)) (g (send_val v))).
Proof.
  rewrite holds_eq. split; [intros -> v; now rewrite holds_eq|intro h].
  extensionality v. rewrite <- (send_read_val v). apply holds_eq. apply h.
Qed.
Lemma val_at v x : send_val v (send_string x) = send_nat (v x).
Proof. unfold send_val. now rewrite read_send_string. Qed.
Lemma consL e t : List_cons_inst1 _ (send_event e) (send_trace t) = send_trace (e::t).
Proof. reflexivity. Qed.
Lemma asgn_trace x e :
  List_cons_inst1 _ (ICTAC_trace_step_Asgn (send_string x) (send_a e))
    (List_nil_inst1 _) = send_trace (Asgn x e::nil).
Proof. reflexivity. Qed.
Lemma cond_trace b :
  List_cons_inst1 _ (ICTAC_trace_step_Cond (send_b b)) (List_nil_inst1 _) = send_trace (Cond b::nil).
Proof. reflexivity. Qed.
Ltac accum :=
  try (rewrite point_val,point_valL; apply forall_iff_local; intro; cbn beta);
  try (rewrite set_eq,val_ext; apply forall_iff_local; intro; apply both_iff);
  unfold ICTAC_inverse_image,inverse_image,ICTAC_denot_sub,denot_sub,ICTAC_Intersection;
  repeat first [logic_step | rewrite asgn_trace | rewrite cond_trace | progress fold append | rewrite append_transport
    | rewrite <- send_id | rewrite send_acc | rewrite send_pc | rewrite send_Comp
    | rewrite send_Aapply | rewrite send_Bapply | rewrite upd_sub | rewrite val_at
    | rewrite meet | progress unfold In
    | match goal with
      | |- denot__B ?b ?v <-> _ => rewrite <- (send_condition b v)
      | |- ?x = ?y <-> Holds _ => rewrite holds_eq;
        first [rewrite <- (eq_via _ _ read_send_sub x y) | rewrite <- (eq_via _ _ read_send_b x y)
          | rewrite <- (eq_via _ _ read_send_nat x y) | rewrite <- (eq_via _ _ read_send_val x y)]
      end
    | progress cbn [send_b] | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_acc_subst_asgn_last (t : trace__S) (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (acc_subst_asgn_last t s x e) (ICTAC_acc_subst_asgn_last (send_trace t) (send_sub s) (send_string x) (send_a e))).
Proof. accum. Qed.
Lemma checked_acc_subst_cond_last (t : trace__S) (s : sub) (b : Bexpr) :
  ltac:(compare_types (acc_subst_cond_last t s b) (ICTAC_acc_subst_cond_last (send_trace t) (send_sub s) (send_b b))).
Proof. accum. Qed.
Lemma checked_acc_subst_concat (u : trace__S) (t : trace__S) (s : sub) :
  ltac:(compare_types (acc_subst_concat u t s) (ICTAC_acc_subst_concat (send_trace u) (send_trace t) (send_sub s))).
Proof. accum. Qed.
Lemma checked_asgn_acc_subst' (s : sub) (x : string) (e : Aexpr) (v : Valuation) (y : string) :
  ltac:(compare_types (asgn_acc_subst' s x e v y) (ICTAC_asgn_acc_subst' (send_sub s) (send_string x) (send_a e) (send_val v) (send_string y))).
Proof. accum. Qed.
Lemma checked_asgn_acc_subst (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_acc_subst s x e) (ICTAC_asgn_acc_subst (send_sub s) (send_string x) (send_a e))).
Proof. accum. Qed.
Lemma checked_acc_subst_comp (t : trace__S) (s : sub) :
  ltac:(compare_types (acc_subst_comp t s) (ICTAC_acc_subst_comp (send_trace t) (send_sub s))).
Proof. accum. Qed.
Lemma checked_acc_subst_concat_comp (u : trace__S) (t : trace__S) :
  ltac:(compare_types (acc_subst_concat_comp u t) (ICTAC_acc_subst_concat_comp (send_trace u) (send_trace t))).
Proof. accum. Qed.
Lemma checked_acc_pc_asgn_last (t : trace__S) (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (acc_pc_asgn_last t s x e) (ICTAC_acc_pc_asgn_last (send_trace t) (send_sub s) (send_string x) (send_a e))).
Proof. accum. Qed.
Lemma checked_acc_pc_cond_last (t : trace__S) (s : sub) (b : Bexpr) :
  ltac:(compare_types (acc_pc_cond_last t s b) (ICTAC_acc_pc_cond_last (send_trace t) (send_sub s) (send_b b))).
Proof. accum. Qed.
Lemma checked_denot_acc_pc_cond (b : Bexpr) :
  ltac:(compare_types (denot_acc_pc_cond b) (ICTAC_denot_acc_pc_cond (send_b b))).
Proof. accum. Qed.
Lemma checked_concat_pc (u : trace__S) (t : trace__S) (s : sub) :
  ltac:(compare_types (concat_pc u t s) (ICTAC_concat_pc (send_trace u) (send_trace t) (send_sub s))).
Proof. accum. Qed.
Lemma checked_backwards_comp (t : trace__S) (s : sub) :
  ltac:(compare_types (backwards_comp t s) (ICTAC_backwards_comp (send_trace t) (send_sub s))).
Proof. accum. Qed.
Lemma checked_pc_concat_intersect (u : trace__S) (t : trace__S) :
  ltac:(compare_types (pc_concat_intersect u t) (ICTAC_pc_concat_intersect (send_trace u) (send_trace t))).
Proof. accum. Qed.

Lemma F_at f v : send_F f (send_val v) = send_val (f v).
Proof. unfold send_F. now rewrite read_send_val. Qed.
Lemma set_at B v : Holds (send_set B (send_val v)) <-> B v.
Proof. unfold send_set. now rewrite holds_box,read_send_val. Qed.
Ltac symbolic :=
  unfold In;
  repeat first [logic_step
    | rewrite guard_transport | rewrite complement_transport | rewrite inverse_transport
    | rewrite intersect_transport | rewrite compose_transport | rewrite identity_transport
    | rewrite F_at | rewrite set_at
    | match goal with
      | |- (exists _ : Valuation -> Valuation, _) <-> _ => rewrite (exists_via _ _ send_read_F); apply ex_iff_morphism; intro
      | |- (exists _ : Ensemble Valuation, _) <-> _ => rewrite (exists_via _ _ send_read_set); apply ex_iff_morphism; intro
      | |- (exists _ : Valuation, _) <-> _ => rewrite (exists_via _ _ send_read_val); apply ex_iff_morphism; intro
      | |- (forall _ : Valuation -> Valuation, _) <-> _ => rewrite (partial_iff _ _ send_read_F); apply forall_iff_local; intro
      | |- (forall _ : Ensemble Valuation, _) <-> _ => rewrite (partial_iff _ _ send_read_set); apply forall_iff_local; intro
      | |- (forall _ : Valuation, _) <-> _ => rewrite (partial_iff _ _ send_read_val); apply forall_iff_local; intro
      | |- Union_Fam (fun m => n_fold m (loop_helper _ ?b ?p) _) (?g,?A) <-> _ => exact (iff_sym (all_branches (SWhile b p) g A))
      | |- denot__S ?p (?f,?b) <-> _ => exact (iff_sym (all_branches p f b))
      | |- loop__C _ _ _ = Some ?w <-> _ => match goal with H : forall x, Holds _ <-> loop__C _ _ _ = Some x |- _ => exact (iff_sym (H w)) end
      | |- denot_fun ?p ?v = Some ?w <-> _ => exact (concrete_side p v w)
      | |- ?x = ?y <-> Holds _ => rewrite holds_eq; exact (iff_sym (eq_via _ _ read_send_val x y))
      end | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_denot_seq__S (p : Stmt) (q : Stmt) (f : (Valuation->Valuation)) (g : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (B : (Ensemble(Valuation))) :
  ltac:(compare_types (denot_seq__S p q f g A B) (ICTAC_denot_seq__S (send_stmt p) (send_stmt q) (send_F f) (send_F g) (send_set A) (send_set B))).
Proof. symbolic. Qed.
Lemma checked_denot_if__S (b : Bexpr) (p : Stmt) (q : Stmt) (f : (Valuation->Valuation)) (g : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (B : (Ensemble(Valuation))) :
  ltac:(compare_types (denot_if__S b p q f g A B) (ICTAC_denot_if__S (send_b b) (send_stmt p) (send_stmt q) (send_F f) (send_F g) (send_set A) (send_set B))).
Proof. symbolic. Qed.
Lemma checked_denot_while0__S (b : Bexpr) (p : Stmt) :
  ltac:(compare_types (denot_while0__S b p) (ICTAC_denot_while0__S (send_b b) (send_stmt p))).
Proof. symbolic. Qed.
Lemma checked_denot_while1__S (b : Bexpr) (p : Stmt) (f : (Valuation->Valuation)) (A : (Ensemble(Valuation))) :
  ltac:(compare_types (denot_while1__S b p f A) (ICTAC_denot_while1__S (send_b b) (send_stmt p) (send_F f) (send_set A))).
Proof. symbolic. Qed.
Lemma checked_denot_while__S (b : Bexpr) (p : Stmt) (f : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (g : (Valuation->Valuation)) (B : (Ensemble(Valuation))) :
  ltac:(compare_types (denot_while__S b p f A g B) (ICTAC_denot_while__S (send_b b) (send_stmt p) (send_F f) (send_set A) (send_F g) (send_set B))).
Proof. symbolic. Qed.
Lemma checked_complete (p : Stmt) (v : Valuation) (w : Valuation) :
  ltac:(compare_types (complete p v w) (ICTAC_complete (send_stmt p) (send_val v) (send_val w))).
Proof. symbolic. Qed.
Lemma checked_correct (p : Stmt) (f : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (v : Valuation) :
  ltac:(compare_types (correct p f A v) (ICTAC_correct (send_stmt p) (send_F f) (send_set A) (send_val v))).
Proof. symbolic. Qed.

Lemma le_transfer n m : n <= m <-> Holds (Lean.Nat_le (send_nat n) (send_nat m)).
Proof.
  split; [intro h; constructor; exact (send_le_proof n m h)|intros [h]].
  pose proof (read_le_proof _ _ h) as k. change (read_nat (send_nat n) <= read_nat (send_nat m)) in k.
  now rewrite !read_send_nat in k.
Qed.
Definition send_partial (f : Valuation -> option Valuation) :=
  fun v => send_option send_val (f (read_val v)).
Lemma partial_ok f : compatible f (send_partial f).
Proof. intro v; unfold send_partial; now rewrite read_send_val. Qed.
Definition send_lim := send_option send_val.
Lemma lim_eq a b : a = b <-> Holds (Lean.eq (send_lim a) (send_lim b)).
Proof.
  rewrite holds_eq. split; [now intros ->| ].
  destruct a,b; unfold send_lim; simpl; intro h; inversion h; auto.
  apply (f_equal read_val) in H0. now rewrite !read_send_val in H0; subst.
Qed.
Lemma lim_le a b : lessdef a b <-> Holds (ICTAC_lessdef _ (send_lim a) (send_lim b)).
Proof.
  split; [intro h; destruct h; constructor; constructor| ].
  intros [h]. apply unbox. destruct a as [x| ]; [ |constructor; constructor].
  destruct b as [y| ]; unfold send_lim in h; cbn [send_option] in h; inversion h; subst.
  assert (x = y) by (apply (f_equal read_val) in H; now rewrite !read_send_val in H).
  subst; constructor; constructor.
Qed.
Ltac concrete_laws :=
  repeat first [logic_step
    | match goal with
      | |- (exists _ : nat, _) <-> _ => rewrite (exists_via _ _ send_read_nat); apply ex_iff_morphism; intro
      | |- (forall _ : nat, _) <-> _ => rewrite (partial_iff _ _ send_read_nat); apply forall_iff_local; intro
      | |- ?n <= ?m <-> _ => exact (le_transfer n m)
      | |- lessdef ?a ?b <-> _ => exact (lim_le a b)
      | |- @eq (option Valuation) ?a ?b <-> _ => exact (lim_eq a b)
      end
    | rewrite (send_fuel _ _ (partial_ok _) _ _ _)
    | rewrite (send_loop _ _ (partial_ok _) _ _)
    | rewrite (partial_ok _ _) | rewrite send_Beval | rewrite (eq_via _ _ read_send_bool)
    | rewrite holds_eq; reflexivity | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_loop_mono (n : nat) (m : nat) (f : (Valuation->option(Valuation))) (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (loop_mono n m f b v) (ICTAC_loop_mono (send_nat n) (send_nat m) (send_partial f) (send_b b) (send_val v))).
Proof. concrete_laws. Qed.
Lemma checked_loop_charact__C (f : (Valuation->option(Valuation))) (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (loop_charact__C f b v) (ICTAC_loop_charact__C (send_partial f) (send_b b) (send_val v))).
Proof. concrete_laws. Qed.
Lemma checked_loop_unique__C (f : (Valuation->option(Valuation))) (b : Bexpr) (v : Valuation) (n : nat) (o : (option(Valuation))) :
  ltac:(compare_types (loop_unique__C f b v n o) (ICTAC_loop_unique__C (send_partial f) (send_b b) (send_val v) (send_nat n) (send_lim o))).
Proof. concrete_laws. Qed.
Lemma checked_denot_seq (p : Stmt) (q : Stmt) (v : Valuation) :
  ltac:(compare_types (denot_seq p q v) (ICTAC_denot_seq (send_stmt p) (send_stmt q) (send_val v))).
Proof. rewrite (send_denot_fun p v), (send_bind _ _ _ _ _ (send_denot_fun q)). pose proof (send_denot_fun (SSeq p q) v) as h. cbn [send_stmt] in h. rewrite h. apply lim_eq. Qed.
Lemma checked_denot_loop (f : (Valuation->option(Valuation))) (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (denot_loop f b v) (ICTAC_denot_loop (send_partial f) (send_b b) (send_val v))).
Proof. rewrite (send_loop _ _ (partial_ok f) b v), send_Beval, (partial_ok f v), (send_bind _ _ _ _ _ (send_loop _ _ (partial_ok f) b)). destruct (Beval v b); apply lim_eq. Qed.
Lemma checked_denot_loop_seq (p : Stmt) (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (denot_loop_seq p b v) (ICTAC_denot_loop_seq (send_stmt p) (send_b b) (send_val v))).
Proof. pose proof (send_denot_fun (SWhile b p) v) as h. pose proof (send_denot_fun (SIf b (SSeq p (SWhile b p)) SSkip) v) as k. cbn [send_stmt] in h,k. rewrite h,k. apply lim_eq. Qed.
Lemma checked_loop_false (f : (Valuation->option(Valuation))) (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (loop_false f b v) (ICTAC_loop_false (send_partial f) (send_b b) (send_val v))).
Proof. rewrite holds_imp. apply impl_match; [rewrite holds_eq,send_Beval; exact (iff_sym (eq_via _ _ read_send_bool _ false))|concrete_laws]. Qed.
Lemma checked_While_seq_discriminate1 (p : Stmt) (q : Stmt) :
  ltac:(compare_types (While.seq_discriminate1 p q) (ICTAC_While_seq_discriminate1 (send_stmt p) (send_stmt q))).
Proof. unfold not,Ne,Not; rewrite holds_imp,holds_false,holds_eq. apply impl_match; [ |reflexivity]. exact (iff_sym (eq_via _ _ read_send_stmt p (SSeq p q))). Qed.
Lemma checked_While_seq_discriminate2 (p : Stmt) (q : Stmt) :
  ltac:(compare_types (While.seq_discriminate2 p q) (ICTAC_While_seq_discriminate2 (send_stmt p) (send_stmt q))).
Proof. unfold not,Ne,Not; rewrite holds_imp,holds_false,holds_eq. apply impl_match; [ |reflexivity]. exact (iff_sym (eq_via _ _ read_send_stmt q (SSeq p q))). Qed.
Lemma checked_loop_correct (n : nat) (p : Stmt) (b : Bexpr) (f : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (v : Valuation) :
  ltac:(compare_types (loop_correct n p b f A v) (ICTAC_loop_correct (send_nat n) (send_stmt p) (send_b b) (send_F f) (send_set A) (send_val v))).
Proof. rewrite holds_imp. apply impl_match; [exact (iff_sym (iter_transport p b (all_branches p) n f A))| ].
  assert (H : forall x, Holds (Lean.eq (ICTAC_loop__C (ICTAC_denot_fun (send_stmt p)) (send_b b) (send_val v)) (Option_some_inst1 _ (send_val x))) <-> loop__C (denot_fun p) b v = Some x) by (intro x; rewrite (send_loop _ _ (send_denot_fun p) b v); symmetry; apply lim_eq). symbolic. Qed.
Lemma checked_loop_complete (n : nat) (p : Stmt) (b : Bexpr) (v : Valuation) (w : Valuation) :
  ltac:(compare_types (loop_complete n p b v w) (ICTAC_loop_complete (send_nat n) (send_stmt p) (send_b b) (send_val v) (send_val w))).
Proof. rewrite holds_imp. apply impl_match.
  - pose proof (send_fuel _ _ (send_denot_fun p) b (S n) v) as E. change (loop_fuel__C (S n) (denot_fun p) b v = Some w <-> Holds (Lean.eq (ICTAC_loop_fuel__C (send_nat (S n)) (ICTAC_denot_fun (send_stmt p)) (send_b b) (send_val v)) (Option_some_inst1 _ (send_val w)))). rewrite E. apply lim_eq.
  - symbolic. Qed.
Lemma checked_small_to_big_loop' (b : Bexpr) (p : Stmt) (t : trace__S) :
  ltac:(compare_types (small_to_big_loop' b p t) (ICTAC_small_to_big_loop' (send_b b) (send_stmt p) (send_trace t))).
Proof. pose proof (canonical_correspondence (SWhile b p) t) as C. cbn [send_stmt] in C. rewrite !holds_imp,<- C,<- feasible_correspondence,send_PHI.
  apply impl_match; [reflexivity| ]. apply impl_match; [reflexivity| ]. apply impl_match.
  - rewrite (partial_iff _ _ send_read_trace). apply forall_iff_local. intro u.
    rewrite !holds_imp,<- canonical_correspondence,<- feasible_correspondence,send_PHI,(all_branches p _ _). reflexivity.
  - exact (iff_sym (all_branches (SWhile b p) _ _)). Qed.

Lemma helper_general p b a c body target
  (i : related body target) (j : related a c) :
  related (loop_helper body b p a)
    (ICTAC_loop_helper target (send_b b) (send_stmt p) c).
Proof.
  intros f A. unfold ICTAC_loop_helper,loop_helper.
  viaF g. viaSet B. viaF h. viaSet C. cbn [Datatypes.fst Datatypes.snd].
  rewrite !holds_and, (j g B), (i h C), !holds_eq, compose_transport,guard_transport,
    inverse_transport,!intersect_transport. rewrite <- (eq_via _ _ read_send_F f (fun v => g (h v))), <- (eq_via _ _ read_send_set A (Intersection _ (denot__B b) (Intersection _ C (inverse_image h B)))). reflexivity.
Qed.
Definition send_body (body : Ensemble Branch) : ICTAC_Ensemble ICTAC_Branch :=
  fun z => match z with Prod_mk_inst3 _ _ f A => BoxP (body (read_F f,read_set A)) end.
Lemma body_related a : related a (send_body a).
Proof. intros f A. unfold send_body,pairL. now rewrite holds_box,read_send_F,read_send_set. Qed.
Lemma iterate_general n body b p a :
  related (n_fold n (loop_helper body b p) a)
    (ICTAC_n_fold _ (send_nat n) (ICTAC_loop_helper (send_body body) (send_b b) (send_stmt p)) (send_body a)).
Proof. induction n; [apply body_related|exact (helper_general _ _ _ _ _ _ (body_related _) IHn)]. Qed.
Lemma checked_loop_helper_step (n : nat) (D : (Ensemble(Branch))) (b : Bexpr) (p : Stmt) (f : (Valuation->Valuation)) (A : (Ensemble(Valuation))) (Z : (Ensemble(Branch))) :
  ltac:(compare_types (loop_helper_step n D b p f A Z) (ICTAC_loop_helper_step (send_nat n) (send_body D) (send_b b) (send_stmt p) (send_F f) (send_set A) (send_body Z))).
Proof. rewrite holds_imp. apply impl_match; [exact (iff_sym (iterate_general (S n) D b p Z f A))| ].
  viaF g. viaSet B. rewrite holds_and. apply both_and.
  - exact (iff_sym (iterate_general n D b p Z g B)).
  - exact (iff_sym (helper_general p b _ _ _ _ (body_related D) (singleton_transport g B) f A)). Qed.

Section LimitsCheck.
Context (X : Type) (f : nat -> option X).
Let g := fun i => send_o (f (read_nat i)).
Lemma at_index n : g (send_nat n) = send_o (f n).
Proof. unfold g. now rewrite read_send_nat. Qed.
Lemma monotone_type :
  (forall i j, i <= j -> lessdef (f i) (f j)) <->
  Holds (forall i j, Lean.Nat_le i j -> ICTAC_lessdef X (g i) (g j)).
Proof.
  do 2 (rewrite (partial_iff _ _ send_read_nat); apply forall_iff_local; intro).
  rewrite holds_imp,!at_index. apply impl_match; [apply le_transfer|apply lessdef_transport].
Qed.
Context (h : forall i j, i <= j -> lessdef (f i) (f j))
        (k : forall i j, Lean.Nat_le i j -> ICTAC_lessdef X (g i) (g j)).
Lemma checked_limit_exists :
  ICTAC_limit X g k = send_o (proj1_sig (Limits.limit_exists f h)).
Proof. apply imported_eq. exact (send_limit (fun x => x) f g h k at_index). Qed.
Lemma checked_limit_charact : ltac:(compare_types (Limits.limit_charact f h) (ICTAC_limit_charact X g k)).
Proof.
  rewrite (exists_via _ _ send_read_nat). apply ex_iff_morphism. intro i.
  rewrite (partial_iff _ _ send_read_nat). apply forall_iff_local. intro j.
  rewrite holds_imp,checked_limit_exists,at_index. apply impl_match; [apply le_transfer| ].
  rewrite holds_eq. destruct (f j), (Limits.limit f h) eqn:E; unfold Limits.limit in E;
    try rewrite E; simpl; split; intro e; try discriminate; now inversion e.
Qed.
End LimitsCheck.
Section DisjointCheck.
Context (X : Type) (A B : Ensemble X).
Let L := fun x => BoxP (A x).
Let R := fun x => BoxP (B x).
Lemma disjoint_match (C : Ensemble X) (D : ICTAC_Ensemble X) (m : forall x, Holds (D x) <-> C x) :
  Disjoint _ A C <-> Holds (ICTAC_Disjoint X L D).
Proof.
  unfold ICTAC_Disjoint,ICTAC_Intersection,L. rewrite holds_forall.
  assert (E : forall x, Holds (Not (Lean.And (BoxP (A x)) (D x))) <-> ~ (A x /\ C x)).
  { intro x; unfold Not,not. now rewrite holds_imp,holds_false,holds_and,holds_box,m. }
  split.
  - intros [h] x. apply E. intros [i j]. apply (h x). constructor; assumption.
  - intro h. constructor. intros x i. apply (E x); [apply h| ]. inversion i; auto.
Qed.
Lemma checked_complement_disjoint : ltac:(compare_types (@complement_disjoint X A) (ICTAC_complement_disjoint X L)).
Proof. apply disjoint_match. intro x. unfold ICTAC_Complement,L,Complement,In,Not,not. now rewrite holds_imp,holds_false,holds_box. Qed.
Lemma checked_disjoint_not_inhabited :
  ltac:(compare_types (@disjoint_not_inhabited X A B) (ICTAC_disjoint_not_inhabited X L R)).
Proof.
  rewrite !holds_imp,holds_false. apply impl_match; [apply disjoint_match; intro; apply holds_box| ].
  apply impl_match; [ |reflexivity]. unfold ICTAC_Inhabited,ICTAC_Intersection,L,R. rewrite holds_exists.
  split; intros [x h]; exists x; rewrite ?holds_and,?holds_box in *; [inversion h; auto|destruct h;constructor; assumption].
Qed.
End DisjointCheck.

From BigStepSymbEx Require BigStepExamples.
Lemma checked_leb_correct_neg n m :
  ltac:(compare_types (BigStepExamples.leb_correct_neg n m) (ICTAC_leb_correct_neg (send_nat n) (send_nat m))).
Proof.
  unfold Ne,Not,not. rewrite !holds_imp,holds_false,holds_eq,send_le.
  apply impl_match; apply impl_match; try reflexivity; [exact (iff_sym (eq_via _ _ read_send_bool _ true))|apply le_transfer].
Qed.
Lemma example_assign n :
  (fun v => ICTAC_update _ _ ICTAC_string_eqb v ICTAC_While_X (send_nat n)) =
  send_F (fun v => update v X n).
Proof.
  extensionality v. rewrite <- (send_read_val v). unfold send_F. rewrite read_send_val. apply (send_update send_nat _ X n).
Qed.
Lemma example_empty : ICTAC_Empty_set ICTAC_Valuation = send_set (Empty_set _).
Proof.
  apply pred_ext. intro v. unfold ICTAC_Empty_set. rewrite set_at,holds_false.
  split; [contradiction|intro h;inversion h].
Qed.
Lemma example_positive n :
  (fun v : ICTAC_Valuation => GT_gt_inst1 Lean.Nat instLTNat (v ICTAC_While_X) (send_nat n)) =
  send_set (fun v => v X > n).
Proof. apply pred_ext. intro v. rewrite set_at. symmetry. exact (lt_transfer n (v X)). Qed.
Lemma example_zero :
  (fun v : ICTAC_Valuation => Lean.eq (v ICTAC_While_X) Lean.Nat_zero) =
  send_set (fun v => v X = 0).
Proof. apply pred_ext. intro v. rewrite set_at,holds_eq. exact (eq_via _ _ read_send_nat (v X) 0). Qed.
Lemma checked_branch_1 : ltac:(compare_types BigStepExamples.branch_1 ICTAC_branch_1).
Proof.
  pose proof (example_branches (fun v => update v X 42) (Empty_set _)) as h.
  rewrite <- example_assign, <- example_empty in h. exact (iff_sym h).
Qed.
Lemma checked_branch_2 : ltac:(compare_types BigStepExamples.branch_2 ICTAC_branch_2).
Proof.
  pose proof (example_branches (fun v => update v X 42) (Empty_set _)) as h.
  rewrite <- example_assign, <- example_empty in h. exact (iff_sym h).
Qed.
Lemma checked_branch_3 : ltac:(compare_types BigStepExamples.branch_3 ICTAC_branch_3).
Proof.
  pose proof (example_branches (fun v => update v X 0) (fun v => v X = 0)) as h.
  rewrite <- example_assign, <- example_zero in h. exact (iff_sym h).
Qed.
Lemma checked_branch_4 : ltac:(compare_types BigStepExamples.branch_4 ICTAC_branch_4).
Proof.
  pose proof (example_branches (fun v => update v X 1) (fun v => v X > 0)) as h.
  rewrite <- example_assign, <- example_positive in h. exact (iff_sym h).
Qed.
Lemma checked_loop_0 : ltac:(compare_types BigStepExamples.loop_0 ICTAC_loop_0).
Proof.
  pose proof (example_loop (fun v => v) (fun v => v X > 10)) as h.
  rewrite <- identity_transport, <- example_positive in h. exact (iff_sym h).
Qed.
