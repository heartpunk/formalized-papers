From Stdlib Require Import Strings.String Logic.FunctionalExtensionality Lists.List Sets.Ensembles Relations.
From BigStepSymbEx Require Import Expr Maps Syntax Utils Traces Programs Deterministic Operational.
From LeanImport Require Lean.
Require Import Port Compare.
Import Maps Trace NonDet.
Close Scope lean_scope.

(* Compare the types of the declarations after translating their arguments. *)
Ltac compare_types r l :=
  let P := type of r in let Q := type of l in exact (P <-> Holds Q).
Lemma upd_val v x n :
  TCS_update _ _ TCS_string_eqb (send_val v) (send_string x) (send_nat n) = send_val (update v x n).
Proof. exact (send_update send_nat v x n). Qed.
Lemma upd_sub s x e :
  TCS_update _ _ TCS_string_eqb (send_sub s) (send_string x) (send_a e) = send_sub (update s x e).
Proof. exact (send_update send_a s x e). Qed.
Ltac transport :=
  repeat first [rewrite holds_eq | rewrite holds_and | rewrite holds_iff | rewrite holds_or
    | rewrite holds_imp | rewrite holds_false | rewrite <- send_id
    | rewrite send_Aapply | rewrite send_Bapply | rewrite send_Aeval | rewrite send_Beval
    | rewrite send_Comp | rewrite upd_val | rewrite upd_sub
    | rewrite send_compose | rewrite send_Sub | rewrite send_PC
    | rewrite (eq_via _ _ read_send_val) | rewrite (eq_via _ _ read_send_sub)
    | rewrite (eq_via _ _ read_send_nat) | rewrite (eq_via _ _ read_send_bool)
    | rewrite (eq_via _ _ read_send_a) | rewrite (eq_via _ _ read_send_b)
    | rewrite (eq_via _ _ read_send_string) | rewrite (eq_via _ _ read_send_stmt)
    | rewrite (eq_via _ _ read_send_trace)].
Section TotalMaps.
Context {X A : Type} (e : HasEqb X) (d : TCS_HasEqb X) (x y : X) (m m' : X -> A) (v w : A).
Lemma op_match a b : TCS_HasEqb_eqb X d a b = send_bool (@eqb X e a b).
Proof. exact (compare_eqb (fun x:X => x) (fun x:X => x) (fun x => Logic.eq_refl x)
    (@eqb X e) (@eqb_spec X e) d a b). Qed.
Lemma checked_eqb_refl : ltac:(compare_types (@eqb_refl X e x) (TCS_eqb_refl X d x)).
Proof. rewrite holds_eq,op_match. exact (iff_sym (eq_via _ _ read_send_bool _ true)). Qed.
Lemma checked_eqb_neq : ltac:(compare_types (@eqb_neq X e x y) (TCS_eqb_neq X d x y)).
Proof.
  rewrite holds_iff,holds_eq,op_match. change ((@eqb X e x y = false <-> x <> y) <->
    (send_bool (@eqb X e x y) = send_bool false <-> Holds (Lean.eq x y -> Port.False))).
  rewrite (eq_via _ _ read_send_bool),holds_imp,holds_false,holds_eq. reflexivity.
Qed.
Lemma checked_apply_empty : ltac:(compare_types (@apply_empty X A x v) (TCS_apply_empty X A x v)).
Proof. rewrite holds_eq. reflexivity. Qed.
Lemma checked_update_eq : ltac:(compare_types (@update_eq X A e x m v) (TCS_update_eq X A d x m v)).
Proof. rewrite holds_eq,(generic_update e d). reflexivity. Qed.
Lemma checked_update_shadow : ltac:(compare_types (@update_shadow X A e m x v w) (TCS_update_shadow X A d m x v w)).
Proof. rewrite holds_eq,!(generic_update e d). reflexivity. Qed.
Lemma checked_update_comm : ltac:(compare_types (@update_comm X A e m x y v w) (TCS_update_comm X A d m x y v w)).
Proof. rewrite holds_imp,holds_eq,!(generic_update e d). unfold Ne,Not. transport. reflexivity. Qed.
Lemma checked_equal_maps : ltac:(compare_types (@equal_maps X A m m') (TCS_equal_maps X A m m')).
Proof. rewrite holds_imp,holds_eq,holds_forall. now setoid_rewrite holds_eq. Qed.
End TotalMaps.
Lemma checked_Aapply_id (e : Aexpr) :
  ltac:(compare_types (Aapply_id e) (TCS_Aapply_id (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_Bapply_id (b : Bexpr) :
  ltac:(compare_types (Bapply_id b) (TCS_Bapply_id (send_b b))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_sub (v : Valuation) (s : sub) (e : Aexpr) :
  ltac:(compare_types (comp_sub v s e) (TCS_comp_sub (send_val v) (send_sub s) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_subB (v : Valuation) (s : sub) (b : Bexpr) :
  ltac:(compare_types (comp_subB v s b) (TCS_comp_subB (send_val v) (send_sub s) (send_b b))).
Proof. transport. reflexivity. Qed.
Lemma checked_comp_id (v : Valuation) :
  ltac:(compare_types (comp_id v) (TCS_comp_id (send_val v))).
Proof. transport. reflexivity. Qed.
Lemma checked_asgn_sound (v : Valuation) (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_sound v s x e) (TCS_asgn_sound (send_val v) (send_sub s) (send_string x) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_asgn_sound' (v : Valuation) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_sound' v x e) (TCS_asgn_sound' (send_val v) (send_string x) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_compose_subs_id (s : sub) :
  ltac:(compare_types (compose_subs_id s) (TCS_compose_subs_id (send_sub s))).
Proof. transport. reflexivity. Qed.
Lemma checked_compose_subs_id' (s : sub) :
  ltac:(compare_types (compose_subs_id' s) (TCS_compose_subs_id' (send_sub s))).
Proof. transport. reflexivity. Qed.
Lemma checked_compose_subs_assoc (s : sub) (t : sub) (r : sub) :
  ltac:(compare_types (compose_subs_assoc s t r) (TCS_compose_subs_assoc (send_sub s) (send_sub t) (send_sub r))).
Proof. transport. reflexivity. Qed.
Lemma checked_compose_comp (v : Valuation) (s : sub) (t : sub) :
  ltac:(compare_types (compose_comp v s t) (TCS_compose_comp (send_val v) (send_sub s) (send_sub t))).
Proof. transport. reflexivity. Qed.
Lemma checked_asgn_compose (s : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_compose s x e) (TCS_asgn_compose (send_sub s) (send_string x) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_asgn_compose' (s : sub) (t : sub) (x : string) (e : Aexpr) :
  ltac:(compare_types (asgn_compose' s t x e) (TCS_asgn_compose' (send_sub s) (send_sub t) (send_string x) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_Aapply_compose (s : sub) (t : sub) (e : Aexpr) :
  ltac:(compare_types (Aapply_compose s t e) (TCS_Aapply_compose (send_sub s) (send_sub t) (send_a e))).
Proof. transport. reflexivity. Qed.
Lemma checked_Bapply_compose (s : sub) (t : sub) (b : Bexpr) :
  ltac:(compare_types (Bapply_compose s t b) (TCS_Bapply_compose (send_sub s) (send_sub t) (send_b b))).
Proof. transport. reflexivity. Qed.

Definition wrap {X : Type} (A : Ensemble X) := fun x => BoxP (A x).
Lemma boxed (p : Prop) : Holds (BoxP p) <-> p.
Proof. split; [intros [h]; now apply unbox|intro h; constructor; now constructor]. Qed.
Lemma pointwise {X : Type} (f g : TCS_Ensemble X) :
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
  unfold inverse_image, TCS_inverse_image, Complement, In, wrap,
    TCS_Complement, TCS_Intersection, TCS_Full_set, TCS_Empty_set, Not;
  repeat first [rewrite boxed | rewrite holds_and | rewrite holds_imp | rewrite holds_false
    | rewrite meet | rewrite top_set | rewrite bottom_set]; reflexivity.

Section Ensembles.
Context (X : Type) (A B C : Ensemble X) (f g : X -> X).
Lemma checked_intersect_full : ltac:(compare_types (@intersect_full X A)
  (TCS_intersect_full X (wrap A))).
Proof. sets. Qed.
Lemma checked_intersect_full' : ltac:(compare_types (@intersect_full' X A)
  (TCS_intersect_full' X (wrap A))).
Proof. sets. Qed.
Lemma checked_intersect_comm : ltac:(compare_types (@intersect_comm X A B)
  (TCS_intersect_comm X (wrap A) (wrap B))).
Proof. sets. Qed.
Lemma checked_intersect_assoc : ltac:(compare_types (@intersect_assoc X A B C)
  (TCS_intersect_assoc X (wrap A) (wrap B) (wrap C))).
Proof. sets. Qed.
Lemma checked_inverse_id : ltac:(compare_types (@inverse_id X A)
  (TCS_inverse_id X (wrap A))).
Proof. sets. Qed.
Lemma checked_inverse_full : ltac:(compare_types (@inverse_full X f)
  (TCS_inverse_full X f)).
Proof. sets. Qed.
Lemma checked_inverse_empty : ltac:(compare_types (@inverse_empty X f)
  (TCS_inverse_empty X f)).
Proof. sets. Qed.
Lemma checked_inverse_complement : ltac:(compare_types (@inverse_complement X f A)
  (TCS_inverse_complement X f (wrap A))).
Proof. sets. Qed.
Lemma checked_inverse_intersection : ltac:(compare_types (@inverse_intersection X f A B)
  (TCS_inverse_intersection X f (wrap A) (wrap B))).
Proof. sets. Qed.
Lemma checked_inverse_inverse : ltac:(compare_types (@inverse_inverse X f g A)
  (TCS_inverse_inverse X f g (wrap A))).
Proof. sets. Qed.
End Ensembles.

Section Iteration.
Context (X : Type) (n : nat) (f : X -> X) (x y z : X).
Lemma checked_n_fold_inversion : ltac:(compare_types (@n_fold_inversion X n f x)
  (TCS_n_fold_inversion X (send_nat n) f x)).
Proof. rewrite holds_eq,iterate_transport. rewrite <- (iterate_transport f (S n) x). reflexivity. Qed.
Lemma checked_n_fold_step : ltac:(compare_types (@n_fold_step X n f x y)
  (TCS_n_fold_step X (send_nat n) f x y)).
Proof.
  rewrite holds_imp,holds_exists. rewrite holds_eq,<- (iterate_transport f (S n) x). apply iff_refl_impl.
  apply ex_iff_morphism. intro u. now rewrite holds_and,!holds_eq,iterate_transport.
Qed.
Lemma checked_n_fold_construct : ltac:(compare_types (@n_fold_construct X n f x y z)
  (TCS_n_fold_construct X (send_nat n) f x y z)).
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
Lemma bind_o : TCS_option_bind _ _ (send_o a) (fun x => send_o (f x)) = send_o (option_bind a f).
Proof. destruct a; reflexivity. Qed.
Lemma inversion_result :
  Holds (Port.Exists X (fun x => Lean.And (Lean.eq (send_o a) (Option_some_inst1 _ x))
    (Lean.eq (send_o (f x)) (Option_some_inst1 _ y)))) <-> exists x, a = Some x /\ f x = Some y.
Proof. rewrite holds_exists. apply ex_iff_morphism. intro x. now rewrite holds_and,!o_some. Qed.
Lemma checked_option_inversion : ltac:(compare_types (@option_inversion X Y a f y)
  (TCS_option_inversion X Y (send_o a) (fun x => send_o (f x)) y)).
Proof. now rewrite holds_imp,bind_o,o_some,inversion_result. Qed.
Lemma checked_option_inversion' : ltac:(compare_types (@option_inversion' X Y a f y)
  (TCS_option_inversion' X Y (send_o a) (fun x => send_o (f x)) y)).
Proof. now rewrite holds_imp,bind_o,o_some,inversion_result. Qed.
Local Lemma or_iff_compat (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> (P \/ R <-> Q \/ S).
Proof. tauto. Qed.
Lemma checked_option_inversion_none : ltac:(compare_types (@option_inversion_none X Y a f)
  (TCS_option_inversion_none X Y (send_o a) (fun x => send_o (f x)))).
Proof.
  rewrite holds_imp,bind_o,o_none,holds_or,o_none,holds_exists.
  apply impl_match; [reflexivity|apply (or_iff_compat); [reflexivity|apply ex_iff_morphism; intro]].
  now rewrite holds_and,o_some,o_none.
Qed.
Lemma checked_some_not_none (x : X) : ltac:(compare_types (@some_not_none X x) (TCS_some_not_none X x)).
Proof. unfold not,Ne,Not. rewrite holds_imp,holds_false. apply impl_match; [exact (iff_sym (o_none (Some x)))|reflexivity]. Qed.
End Options.

Section Closures.
Context (X : Type) (R : X -> X -> Prop).
Definition relL := fun x y => BoxP (R x y).

Lemma clos_n1 x y : Holds (TCS_clos_refl_trans_n1 X relL x y) <-> clos_refl_trans_n1 _ R x y.
Proof.
  split.
  - intros [h]. apply unbox. induction h.
    + constructor; constructor.
    + constructor. econstructor 2; apply unbox; eassumption.
  - intro h. constructor. induction h.
    + constructor.
    + econstructor 2; [constructor; eassumption|assumption].
Qed.

Lemma clos_1n x y : Holds (TCS_clos_refl_trans_1n X relL x y) <-> clos_refl_trans_1n _ R x y.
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
  ltac:(compare_types (@clos_rtn1_rt1n X R x y) (TCS_clos_rtn1_rt1n X relL x y)).
Proof. now rewrite holds_imp,clos_n1,clos_1n. Qed.

Lemma checked_clos_rt1n_rtn1 (x y : X) :
  ltac:(compare_types (@clos_rt1n_rtn1 X R x y) (TCS_clos_rt1n_rtn1 X relL x y)).
Proof. now rewrite holds_imp,clos_n1,clos_1n. Qed.

Lemma checked_clos_rt1n_rtn1_iff (x y : X) :
  ltac:(compare_types (@clos_rt1n_rtn1_iff X R x y) (TCS_clos_rt1n_rtn1_iff X relL x y)).
Proof. now rewrite holds_iff,clos_n1,clos_1n. Qed.
End Closures.



Lemma checked_denot_id_sub : ltac:(compare_types denot_id_sub TCS_denot_id_sub).
Proof.
  rewrite holds_eq. unfold TCS_denot_sub,denot_sub. rewrite <- send_id.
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

Lemma either {X : Type} (A B : Ensemble X) x : Union _ A B x <-> A x \/ B x.
Proof. split; [intro h; inversion h; auto|intros [h|h]; [left|right]; assumption]. Qed.
Lemma subsingle {X : Type} (a : Ensemble X) (b : TCS_Ensemble X)
   (h : forall x, a x <-> Holds (b x)) : sub_singleton a <-> Holds (TCS_sub_singleton _ b).
Proof.
  unfold sub_singleton,TCS_sub_singleton. rewrite holds_or,holds_exists. apply both_or.
  - rewrite set_eq,pointwise. apply forall_iff_local. intro x. unfold TCS_Empty_set.
    now rewrite h,bottom_set,holds_false.
  - apply ex_iff_morphism. intro x. rewrite set_eq,pointwise. apply forall_iff_local. intro y.
    unfold TCS_Singleton. now rewrite h,one_set,holds_eq.
Qed.
Definition wrel {X Y : Type} (f : X -> Ensemble Y) := fun x => wrap (f x).
Lemma cond_true (X : Type) (x y : X) : cond X Bool_true x y = x.
Proof. reflexivity. Qed.
Lemma cond_false (X : Type) (x y : X) : cond X Bool_false x y = y.
Proof. reflexivity. Qed.
Ltac util :=
  unfold In, Included, TCS_Included, TCS_Union, TCS_Singleton, TCS_Empty_set, TCS_set_compose,
    set_compose, wrel, wrap, TCS_inverse_image,inverse_image;
  repeat first [logic_step
    | match goal with
      | |- sub_singleton _ <-> Holds (TCS_sub_singleton _ _) => apply subsingle; intro
      | |- (exists _, _) <-> Holds (Port.Exists _ _) => rewrite holds_exists; apply ex_iff_morphism; intro
      | |- (forall _, _) <-> Holds (forall _, _) => rewrite holds_forall; apply forall_iff_local; intro
      | |- ?a = ?b <-> Holds (Lean.eq ?c ?d) => rewrite (set_eq a b),(pointwise c d); apply forall_iff_local; intro
      | |- @eq (Ensemble _) _ _ <-> _ => rewrite set_eq,pointwise; apply forall_iff_local; intro
      | |- _ <-> Holds (BoxP _) => symmetry; apply boxed
      | |- _ <-> Holds (Lean.eq _ _) => rewrite holds_eq; reflexivity
      end
    | rewrite cond_true | rewrite cond_false | rewrite bottom_set | rewrite one_set | rewrite either | rewrite holds_false | rewrite boxed | rewrite holds_or | rewrite holds_and | rewrite holds_eq | rewrite holds_exists | apply both_iff | apply ex_iff_morphism; intro | apply both_and | apply both_or
    | progress unfold In,not,Ne,Not | reflexivity];
  match goal with |- ?G => fail 1 G end.
Section Sets.
Context (X Y Z : Type) (A B : Ensemble X) (x u : X) (y : Y) (z : Z)
  (f : X -> Ensemble Y) (g : Y -> Ensemble Z) (k : X -> X) (b : bool).
Lemma checked_sub_singleton_empty : ltac:(compare_types (@sub_singleton_empty X)
  (TCS_sub_singleton_empty X)).
Proof. util. Qed.
Lemma checked_sub_singleton_singleton : ltac:(compare_types (@sub_singleton_singleton X x)
  (TCS_sub_singleton_singleton X x)).
Proof. util. Qed.
Lemma checked_singleton_not_empty : ltac:(compare_types (@singleton_not_empty X x)
  (TCS_singleton_not_empty X x)).
Proof. util. Qed.
Lemma checked_singleton_inv : ltac:(compare_types (@singleton_inv X x u)
  (TCS_singleton_inv X x u)).
Proof. util. Qed.
Lemma checked_inverse_union : ltac:(compare_types (@inverse_union X k A B)
  (TCS_inverse_union X k (wrap A) (wrap B))).
Proof. util. Qed.
Lemma checked_union_unit_r : ltac:(compare_types (@union_unit_r X A)
  (TCS_union_unit_r X (wrap A))).
Proof. util. Qed.
Lemma checked_union_unit_l : ltac:(compare_types (@union_unit_l X A)
  (TCS_union_unit_l X (wrap A))).
Proof. util. Qed.
Lemma checked_set_compose_singleton : ltac:(compare_types (@set_compose_singleton X Y Z f g x y z)
  (TCS_set_compose_singleton X Y Z (wrel f) (wrel g) x y z)).
Proof. util. Qed.
Lemma checked_set_compose_empty : ltac:(compare_types (@set_compose_empty X Y Z f g x)
  (TCS_set_compose_empty X Y Z (wrel f) (wrel g) x)).
Proof. util. Qed.
Lemma checked_set_compose_inv' : ltac:(compare_types (@set_compose_inv' X Y Z f g x z)
  (TCS_set_compose_inv' X Y Z (wrel f) (wrel g) x z)).
Proof. util. Qed.
Lemma checked_set_compose_singleton_first : ltac:(compare_types (@set_compose_singleton_first X Y Z f g x y)
  (TCS_set_compose_singleton_first X Y Z (wrel f) (wrel g) x y)).
Proof. util. Qed.
Lemma checked_sub_singleton_set_compose_first : ltac:(compare_types (@sub_singleton_set_compose_first X Y Z f g x)
  (TCS_sub_singleton_set_compose_first X Y Z (wrel f) (wrel g) x)).
Proof. util. Qed.
Lemma checked_sub_singleton_set_compose_snd : ltac:(compare_types (@sub_singleton_set_compose_snd X Y Z f g x y)
  (TCS_sub_singleton_set_compose_snd X Y Z (wrel f) (wrel g) x y)).
Proof. util. Qed.
Lemma checked_sub_singleton_if : ltac:(compare_types (@sub_singleton_if X b x)
  (TCS_sub_singleton_if X (send_bool b) x)).
Proof. destruct b; cbn [send_bool cond]; util. Qed.
Lemma checked_sub_singleton_if' : ltac:(compare_types (@sub_singleton_if' X b x)
  (TCS_sub_singleton_if' X (send_bool b) x)).
Proof. destruct b; cbn [send_bool cond]; util. Qed.
Lemma checked_set_compose_inv :
  ltac:(compare_types (@set_compose_inv X Y Z f g x z) (TCS_set_compose_inv X Y Z (wrel f) (wrel g) x z)).
Proof. util. Qed.
End Sets.

Lemma bool_equality b c :
  Holds (Lean.eq (send_bool b) (send_bool c)) <-> b = c.
Proof. rewrite holds_eq. apply (eq_via _ _ read_send_bool). Qed.
Lemma Btrue b : Holds (Lean.eq (send_bool b) Bool_true) <-> b = true.
Proof. exact (bool_equality b true). Qed.
Lemma Bfalse b : Holds (Lean.eq (send_bool b) Bool_false) <-> b = false.
Proof. exact (bool_equality b false). Qed.
Ltac boolsets :=
  first [rewrite set_eq,val_ext; apply forall_iff_local; intro; apply both_iff | idtac];
  unfold Complement,In,not,TCS_Complement,TCS_Intersection,TCS_Empty_set,TCS_Full_set,
    inverse_image,TCS_inverse_image,TCS_denot_sub,denot_sub,Not,TCS_Union;
  repeat first [logic_step | progress unfold In, not | rewrite send_Bapply | rewrite send_Comp
    | match goal with
      | |- denot__B ?b ?v <-> _ => exact (iff_sym (send_condition b v))
      | |- _ <-> Holds (TCS_denot__B _ _) => rewrite send_condition
      end
    | rewrite holds_false | progress unfold In, not | rewrite meet | rewrite bottom_set | rewrite top_set
    | rewrite either
    | rewrite send_Beval | rewrite Btrue | rewrite Bfalse | reflexivity];
    match goal with |- ?G => fail 1 G end.
Lemma checked_denotB_true (v : Valuation) (b : Bexpr) :
  ltac:(compare_types (denotB_true v b) (TCS_denotB_true (send_val v) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_false (v : Valuation) (b : Bexpr) :
  ltac:(compare_types (denotB_false v b) (TCS_denotB_false (send_val v) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_top :
  ltac:(compare_types (denotB_top ) (TCS_denotB_top )).
Proof. boolsets. Qed.
Lemma checked_denotB_bot :
  ltac:(compare_types (denotB_bot ) (TCS_denotB_bot )).
Proof. boolsets. Qed.
Lemma checked_denotB_neg (b : Bexpr) :
  ltac:(compare_types (denotB_neg b) (TCS_denotB_neg (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_and (b : Bexpr) (c : Bexpr) :
  ltac:(compare_types (denotB_and b c) (TCS_denotB_and (send_b b) (send_b c))).
Proof. boolsets. Qed.
Lemma checked_inverse_denotB (s : sub) (b : Bexpr) :
  ltac:(compare_types (inverse_denotB s b) (TCS_inverse_denotB (send_sub s) (send_b b))).
Proof. boolsets. Qed.
Lemma checked_denotB_impl (b : Bexpr) (c : Bexpr) :
  ltac:(compare_types (denotB_impl b c) (TCS_denotB_impl (send_b b) (send_b c))).
Proof. boolsets. Qed.
Lemma checked_denot_sub_sound (s : sub) (v : Valuation) (e : Aexpr) :
  ltac:(compare_types (denot_sub_sound s v e) (TCS_denot_sub_sound (send_sub s) (send_val v) (send_a e))).
Proof. unfold TCS_denot_sub,denot_sub. transport. reflexivity. Qed.

Ltac operations :=
  unfold In;
  repeat first [logic_step | rewrite <- send_id | rewrite send_Aapply | rewrite send_Bapply
    | rewrite send_compose | rewrite upd_sub | rewrite send_Sub | rewrite send_PC
    | match goal with
      | |- (exists _ : sub, _) <-> _ => rewrite (exists_via _ _ send_read_sub); apply ex_iff_morphism; intro
      | |- (exists _ : Bexpr, _) <-> _ => rewrite exists_b; apply ex_iff_morphism; intro
      | |- (forall _ : sub, _) <-> _ => rewrite (forall_via _ _ send_read_sub); apply forall_iff_local; intro
      | |- (forall _ : Bexpr, _) <-> _ => rewrite (forall_via _ _ send_read_b); apply forall_iff_local; intro
      | |- Sstep ?x ?y <-> _ => exact (Sstep_correspondence x y)
      | |- multi_Sstep ?x ?y <-> _ => exact (multi_correspondence x y)
      | |- multi_Sstep' ?x ?y <-> _ => exact (iff_sym (operational x y))
      | |- In' (denot__S ?p) ?z <-> _ => exact (iff_sym (branch_membership p z))
      | |- denot__S ?p ?z <-> _ => exact (iff_sym (program_symbolic p z))
      | |- traces_of ?p ?t <-> _ => exact (iff_sym (program_traces p t))
      | |- denot__B ?a = denot__B ?b <-> _ => exact (iff_sym (condition_equal a b))
      | |- ?x = ?y <-> Holds _ => rewrite holds_eq; first
        [exact (iff_sym (eq_via _ _ read_send_prog x y)) |exact (iff_sym (eq_via _ _ read_send_sub x y))
        |exact (iff_sym (eq_via _ _ read_send_b x y))]
      end | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_Asgn' (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) (x : string) (e : Aexpr) :
  ltac:(compare_types (Asgn' p q s t a b x e) (TCS_Asgn' (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b) (send_string x) (send_a e))).
Proof. operations. Qed.
Lemma checked_Asrt' (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) (c : Bexpr) :
  ltac:(compare_types (Asrt' p q s t a b c) (TCS_Asrt' (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b) (send_b c))).
Proof. operations. Qed.
Lemma checked_step_to_step' (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) :
  ltac:(compare_types (step_to_step' p q s t a b) (TCS_step_to_step' (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b))).
Proof. operations. Qed.
Lemma checked_canonical_SE_step (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) :
  ltac:(compare_types (canonical_SE_step p q s t a b) (TCS_canonical_SE_step (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b))).
Proof. operations. Qed.
Lemma checked_canonical_soundness_step (p : Prg) (q : Prg) (s : sub) (a : Bexpr) (t : sub) (b : Bexpr) :
  ltac:(compare_types (canonical_soundness_step p q s a t b) (TCS_canonical_soundness_step (send_prog p) (send_prog q) (send_sub s) (send_b a) (send_sub t) (send_b b))).
Proof. operations. Qed.
Lemma checked_trace_to_denotS (p : Prg) (l : Trc) :
  ltac:(compare_types (trace_to_denotS p l) (TCS_trace_to_denotS (send_prog p) (send_trace l))).
Proof. operations. Qed.
Lemma checked_seq_star (p : Prg) (q : Prg) (r : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) :
  ltac:(compare_types (seq_star p q r s t a b) (TCS_seq_star (send_prog p) (send_prog q) (send_prog r) (send_sub s) (send_sub t) (send_b a) (send_b b))).
Proof. operations. Qed.
Lemma checked_equiv_pc_step (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (c : Bexpr) (b : Bexpr) :
  ltac:(compare_types (equiv_pc_step p q s t a c b) (TCS_equiv_pc_step (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b c) (send_b b))).
Proof. operations. Qed.
Lemma checked_SE_semantic_step (p : Prg) (q : Prg) (r : Prg) (s : sub) (t : sub) (u : sub) (a : Bexpr) (b : Bexpr) (c : Bexpr) :
  ltac:(compare_types (SE_semantic_step p q r s t u a b c) (TCS_SE_semantic_step (send_prog p) (send_prog q) (send_prog r) (send_sub s) (send_sub t) (send_sub u) (send_b a) (send_b b) (send_b c))).
Proof. operations. Qed.
Lemma checked_compose_step (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) :
  ltac:(let P := type of (compose_step p q s t a b) in let T := type of TCS_compose_step in
    lazymatch T with forall _ : TCS_BAnd_assoc, forall arg0 arg1 arg2 arg3 arg4 arg5, @?F arg0 arg1 arg2 arg3 arg4 arg5 =>
      let Q := eval cbv beta in (F (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b)) in exact (P <-> Holds Q) end).
Proof. operations. Qed.
Lemma checked_SE_canonical (p : Prg) (q : Prg) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (SE_canonical p q s a) in let T := type of TCS_SE_canonical in
    lazymatch T with forall _ : TCS_BAnd_assoc, forall arg0 arg1 arg2 arg3, @?F arg0 arg1 arg2 arg3 =>
      let Q := eval cbv beta in (F (send_prog p) (send_prog q) (send_sub s) (send_b a)) in exact (P <-> Holds Q) end).
Proof. operations. Qed.
Lemma checked_seq_canonical (p : Prg) (q : Prg) (s : sub) (t : sub) (a : Bexpr) (b : Bexpr) :
  ltac:(let P := type of (seq_canonical p q s t a b) in let T := type of TCS_seq_canonical in
    lazymatch T with forall _ : TCS_BAnd_assoc, forall arg0 arg1 arg2 arg3 arg4 arg5, @?F arg0 arg1 arg2 arg3 arg4 arg5 =>
      let Q := eval cbv beta in (F (send_prog p) (send_prog q) (send_sub s) (send_sub t) (send_b a) (send_b b)) in exact (P <-> Holds Q) end).
Proof. operations. Qed.
Lemma checked_loop_complete (p : Prg) (l : Trc) :
  ltac:(let P := type of (loop_complete p l) in let T := type of TCS_loop_complete in
    lazymatch T with forall _ : TCS_BAnd_assoc, forall arg0 arg1, @?F arg0 arg1 =>
      let Q := eval cbv beta in (F (send_prog p) (send_trace l)) in exact (P <-> Holds Q) end).
Proof. operations. Qed.

Lemma opt_inj (a b : option Valuation) : send_option send_val a = send_option send_val b <-> a = b.
Proof.
  destruct a,b; cbn; split; intro h; try discriminate; try congruence.
  injection h as i. apply (eq_via _ _ read_send_val) in i. now subst.
Qed.
Lemma result_eq (a b : Trc) :
  denot_fun a = denot_fun b <-> Holds (Lean.eq (TCS_denot_fun (send_trace a)) (TCS_denot_fun (send_trace b))).
Proof.
  rewrite holds_eq. split; intro h; extensionality v.
  - rewrite <- (send_read_val v),(trace_concrete a _),(trace_concrete b _),h. reflexivity.
  - apply opt_inj. now rewrite <- (trace_concrete a _), <- (trace_concrete b _),h.
Qed.
Lemma no_result t v : (denot_fun t v <> None) <->
  Holds (Ne _ (TCS_denot_fun (send_trace t) (send_val v)) (Option_none_inst1 _)).
Proof.
  unfold Ne,Not. rewrite holds_imp,holds_eq,holds_false,(trace_concrete t v).
  exact (impl_match _ _ _ _ (iff_sym (opt_inj (denot_fun t v) None)) (iff_refl _)).
Qed.
Lemma has_result t v w : (denot_fun t v = Some w) <->
  Holds (Lean.eq (TCS_denot_fun (send_trace t) (send_val v)) (Option_some_inst1 _ (send_val w))).
Proof. rewrite holds_eq,(trace_concrete t v). apply some_value. Qed.
Ltac trace_laws :=
  try rewrite send_PC; try rewrite send_Sub;
  repeat first [logic_step
   | match goal with
     | |- denot_fun ?a = denot_fun ?b <-> _ => exact (result_eq a b)
     | |- denot_fun ?t ?v <> None <-> _ => exact (no_result t v)
     | |- denot_fun ?t ?v = Some ?w <-> _ => exact (has_result t v w)
     | |- Beval ?v ?b = true <-> _ => exact (iff_sym (send_condition b v))
     | |- @eq sub ?x ?y <-> _ => rewrite holds_eq,<- (eq_via _ _ read_send_sub x y)
     | |- @eq Bexpr ?x ?y <-> _ => rewrite holds_eq,<- (eq_via _ _ read_send_b x y)
     end
   | rewrite <- send_Sub | rewrite <- send_PC | rewrite <- send_compose | rewrite <- send_Bapply
   | progress cbn [send_b send_trace] | progress unfold TCS_denot_sub | rewrite send_Comp
   | reflexivity];
   match goal with |- ?G => fail 1 G end.
Lemma checked_denot_fun_unit_l (l : Trc) :
  ltac:(compare_types (denot_fun_unit_l l) (TCS_denot_fun_unit_l (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_denot_fun_unit_r (l : Trc) :
  ltac:(compare_types (denot_fun_unit_r l) (TCS_denot_fun_unit_r (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_Sub_unit_l (l : Trc) :
  ltac:(compare_types (Sub_unit_l l) (TCS_Sub_unit_l (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_Sub_unit_r (l : Trc) :
  ltac:(compare_types (Sub_unit_r l) (TCS_Sub_unit_r (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_Sub_skip_unit_l (l : Trc) :
  ltac:(compare_types (Sub_skip_unit_l l) (TCS_Sub_skip_unit_l (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_Sub_skip_unit_r (l : Trc) :
  ltac:(compare_types (Sub_skip_unit_r l) (TCS_Sub_skip_unit_r (send_trace l))).
Proof. trace_laws. Qed.
Lemma checked_sub_trace_app (l : Trc) (k : Trc) :
  ltac:(compare_types (sub_trace_app l k) (TCS_sub_trace_app (send_trace l) (send_trace k))).
Proof. trace_laws. Qed.
Lemma checked_pc_trace_app (l : Trc) (k : Trc) :
  ltac:(compare_types (pc_trace_app l k) (TCS_pc_trace_app (send_trace l) (send_trace k))).
Proof. trace_laws. Qed.
Lemma checked_not_none_monotone (v : Valuation) (l : Trc) (k : Trc) :
  ltac:(compare_types (not_none_monotone v l k) (TCS_not_none_monotone (send_val v) (send_trace l) (send_trace k))).
Proof. trace_laws. Qed.
Lemma checked_not_none_monotone' (v : Valuation) (w : Valuation) (l : Trc) (k : Trc) :
  ltac:(compare_types (not_none_monotone' v w l k) (TCS_not_none_monotone' (send_val v) (send_val w) (send_trace l) (send_trace k))).
Proof. trace_laws. Qed.
Lemma checked_trace_correspondence_aux (l : Trc) (v : Valuation) :
  ltac:(compare_types (trace_correspondence_aux l v) (TCS_trace_correspondence_aux (send_trace l) (send_val v))).
Proof. rewrite holds_iff,send_PC. apply both_iff; [apply no_result|exact (iff_sym (send_condition _ _))]. Qed.
Lemma checked_trace_sub_correct (l : Trc) (v : Valuation) :
  ltac:(compare_types (trace_sub_correct l v) (TCS_trace_sub_correct (send_trace l) (send_val v))).
Proof. rewrite holds_imp,send_Sub; unfold TCS_denot_sub; rewrite send_Comp; apply impl_match; [apply no_result|apply has_result]. Qed.

From BigStepSymbEx Require TraceDL ProgramDL.
Lemma truth a : a = true <-> Holds (Lean.eq (send_bool a) Bool_true).
Proof. rewrite holds_eq. exact (iff_sym (eq_via _ _ read_send_bool a true)). Qed.
Lemma checked_nat_eq_dec (n : nat) (m : nat) :
  ltac:(compare_types (nat_eq_dec n m) (TCS_nat_eq_dec (send_nat n) (send_nat m))).
Proof. unfold not,Ne,Not. now rewrite holds_or,holds_imp,holds_false,holds_eq,(eq_via _ _ read_send_nat). Qed.
Lemma checked_TraceDL_DLapply_embed (b : Bexpr) (s : sub) :
  ltac:(compare_types (TraceDL.DLapply_embed b s) (TCS_TraceDL_DLapply_embed (send_b b) (send_sub s))).
Proof. now rewrite holds_eq, send_Bapply, !tdl_embed, tdl_apply, (eq_via _ _ read_send_tdl). Qed.
Lemma checked_TraceDL_DLeval_embed (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (TraceDL.DLeval_embed b v) (TCS_TraceDL_DLeval_embed (send_b b) (send_val v))).
Proof. now rewrite holds_eq,tdl_embed,tdl_eval,send_Beval,(eq_via _ _ read_send_bool). Qed.
Lemma checked_ProgramDL_DLapply_embed (b : Bexpr) (s : sub) :
  ltac:(compare_types (ProgramDL.DLapply_embed b s) (TCS_ProgramDL_DLapply_embed (send_b b) (send_sub s))).
Proof. now rewrite holds_eq, send_Bapply, !pdl_embed, pdl_apply, (eq_via _ _ read_send_pdl). Qed.
Lemma checked_ProgramDL_DLeval_embed (b : Bexpr) (v : Valuation) :
  ltac:(compare_types (ProgramDL.DLeval_embed b v) (TCS_ProgramDL_DLeval_embed (send_b b) (send_val v))).
Proof. rewrite holds_iff,pdl_embed,pdl_eval,send_Beval. apply both_iff; [reflexivity|apply truth]. Qed.
Lemma checked_ProgramDL_DLeval_diamond (v : Valuation) (p : Prg) (h : ProgramDL.DLexpr) :
  ltac:(compare_types (ProgramDL.DLeval_diamond v p h) (TCS_ProgramDL_DLeval_diamond (send_val v) (send_prog p) (send_pdl h))).
Proof. pose proof (pdl_eval (ProgramDL.DLdiamond p h) v) as D. try unfold TraceDL.DLdiamond in D; try unfold ProgramDL.DLdiamond in D. cbn [send_tdl send_pdl] in D. try unfold TCS_TraceDL_DLdiamond. rewrite holds_iff,D. apply both_iff; [reflexivity| ].
  rewrite (exists_via _ _ send_read_val). apply ex_iff_morphism. intro w. now rewrite holds_and,program_concrete,pdl_eval. Qed.
Lemma checked_TraceDL_DLeval_diamond (v : Valuation) (l : Trc) (a : TraceDL.DLexpr) :
  ltac:(compare_types (TraceDL.DLeval_diamond v l a) (TCS_TraceDL_DLeval_diamond (send_val v) (send_trace l) (send_tdl a))).
Proof. pose proof (tdl_eval (TraceDL.DLdiamond l a) v) as D. try unfold TraceDL.DLdiamond in D; try unfold ProgramDL.DLdiamond in D. cbn [send_tdl send_pdl] in D. try unfold TCS_TraceDL_DLdiamond. rewrite holds_iff,D. apply both_iff; [apply truth| ].
  rewrite (exists_via _ _ send_read_val). apply ex_iff_morphism. intro w. rewrite holds_and,tdl_eval. apply both_and; [apply has_result|apply truth]. Qed.
Lemma checked_TraceDL_DLdiamond_charact (v : Valuation) (l : Trc) (a : TraceDL.DLexpr) :
  ltac:(compare_types (TraceDL.DLdiamond_charact v l a) (TCS_TraceDL_DLdiamond_charact (send_val v) (send_trace l) (send_tdl a))).
Proof. pose proof (tdl_eval (TraceDL.DLdiamond l a) v) as D. unfold TraceDL.DLdiamond in D. cbn [send_tdl] in D. unfold TCS_TraceDL_DLdiamond. rewrite holds_eq,D,(trace_concrete l v).
  destruct (denot_fun l v) as [w| ];
    try exact (iff_sym (eq_via _ _ read_send_bool _ false)).
  rewrite <- (eq_via _ _ read_send_bool _ (TraceDL.DLeval w a)), <- (tdl_eval a w). reflexivity. Qed.
Lemma checked_in_m_loop_charact (m : nat) (b : Bexpr) (p : Prg) (v : Valuation) (w : Valuation) :
  ltac:(compare_types (in_m_loop_charact m b p v w) (TCS_in_m_loop_charact (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w))).
Proof. rewrite holds_imp,deterministic_statement,holds_imp,(m_loop_match m b p v w).
  split; intros h d; specialize (h d); [rewrite <- (history_match m b p v w d)|rewrite <- (history_match m b p v w d) in h]; exact h. Qed.
Lemma checked_in_m_loop_charact' (m : nat) (b : Bexpr) (p : Prg) (v : Valuation) (w : Valuation) :
  ltac:(compare_types (in_m_loop_charact' m b p v w) (TCS_in_m_loop_charact' (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w))).
Proof. rewrite holds_imp,deterministic_statement,holds_imp,(m_loop_match m b p v w).
  split; intros h d; specialize (h d); [rewrite <- (history_match m b p v w d)|rewrite <- (history_match m b p v w d) in h]; exact h. Qed.

Lemma checked_m_loop_unique (m : nat) (b : Bexpr) (p : Prg) (v : Valuation) (w : Valuation) :
  ltac:(compare_types (m_loop_unique m b p v w) (TCS_m_loop_unique (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w))).
Proof. rewrite holds_imp,deterministic_statement,holds_imp,(m_loop_match m b p v w).
  do 2 (apply impl_match; [reflexivity| ]). rewrite (forall_via _ _ send_read_nat). apply forall_iff_local. intro n.
  unfold Ne,Not,not. rewrite !holds_imp,holds_false,holds_eq,(eq_via _ _ read_send_nat).
  apply impl_match; [reflexivity| ]. rewrite val_ext,val_extR. apply forall_iff_local. intro x.
  unfold TCS_Empty_set. rewrite (m_loop_match n b p v x),holds_false,bottom_set. reflexivity. Qed.
Lemma checked_deterministic_loop_charact (m : nat) (b : Bexpr) (p : Prg) (v : Valuation) :
  ltac:(compare_types (deterministic_loop_charact m b p v) (TCS_deterministic_loop_charact (send_nat m) (send_b b) (send_prog p) (send_val v))).
Proof. rewrite holds_imp,deterministic_statement. apply impl_match; [reflexivity| ].
  unfold sub_singleton,TCS_sub_singleton. rewrite holds_or,(exists_via _ _ send_read_val). apply both_or.
  - rewrite val_ext,val_extR. apply forall_iff_local. intro x. unfold TCS_Empty_set. now rewrite (m_loop_match m b p v x),holds_false,bottom_set.
  - apply ex_iff_morphism. intro w. symmetry. apply loop_single. Qed.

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
  ltac:(compare_types (@app_tail_inj X a b c) (TCS_app_tail_inj X (to_list a) (to_list b) (to_list c))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. now rewrite !join_match,!(eq_via _ _ list_left). Qed.

Lemma checked_app_nil_unique_r (a b : list X) :
  ltac:(compare_types (@app_nil_unique_r X a b) (TCS_app_nil_unique_r X (to_list a) (to_list b))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. rewrite join_match,(eq_via _ _ list_left).
  apply iff_refl_impl. exact (iff_sym (eq_via _ _ list_left b nil)). Qed.

Lemma checked_app_nil_unique_l (a b : list X) :
  ltac:(compare_types (@app_nil_unique_l X a b) (TCS_app_nil_unique_l X (to_list a) (to_list b))).
Proof. rewrite holds_imp,!holds_eq. fold joinL. rewrite join_match,(eq_via _ _ list_left).
  apply iff_refl_impl. exact (iff_sym (eq_via _ _ list_left b nil)). Qed.

Lemma size_match xs : List_length_inst1 X (to_list xs) = send_nat (List.length xs).
Proof. induction xs; [reflexivity|exact (f_equal Lean.Nat_succ IHxs)]. Qed.
Lemma hd_match xs d : List_headD_inst1 X (to_list xs) d = hd d xs.
Proof. destruct xs; reflexivity. Qed.
Lemma last_match xs d : List_getLastD_inst1 X (to_list xs) d = last xs d.
Proof. induction xs as [ |x xs IH]; [reflexivity| ]. destruct xs; [reflexivity|exact IH]. Qed.
Lemma nth_match xs n d : List_headD_inst1 X (List_drop_inst1 X (send_nat n) (to_list xs)) d = nth n xs d.
Proof. revert xs. induction n; intros [ |x xs]; try reflexivity. exact (IHn xs). Qed.
Lemma pred_match n : Nat_pred (send_nat n) = send_nat (Nat.pred n).
Proof. destruct n; reflexivity. Qed.
Lemma nonempty xs : xs <> nil <-> Holds (Ne _ (to_list xs) (List_nil_inst1 X)).
Proof. unfold Ne,Not,not. rewrite holds_imp,holds_false,holds_eq. apply impl_match; [exact (iff_sym (eq_via _ _ list_left xs nil))|reflexivity]. Qed.
Ltac list_laws :=
  repeat first [apply nonempty | logic_step
    | match goal with
      | |- (forall _, _) <-> _ => rewrite holds_forall; apply forall_iff_local; intro
      | |- (exists _ : list X, _) <-> _ => rewrite (exists_via _ _ list_right); apply ex_iff_morphism; intro
      | |- (exists _, _) <-> _ => rewrite holds_exists; apply ex_iff_morphism; intro
      | |- @eq (list X) ?a ?b <-> Holds _ => rewrite holds_eq; exact (iff_sym (eq_via _ _ list_left a b))
      | |- @eq nat ?a ?b <-> _ => exact (iff_sym (eq_via _ _ read_send_nat a b))
      | |- @eq (list X) ?a ?b <-> _ => exact (iff_sym (eq_via _ _ list_left a b))
      | |- @eq nat ?a ?b <-> Holds _ => rewrite holds_eq; exact (iff_sym (eq_via _ _ read_send_nat a b))
      end
    | match goal with
      | |- context [List_drop_inst1 _ (HAdd_hAdd_inst7 _ _ _ _ (send_nat ?j) _) (to_list ?xs)] => change (HAdd_hAdd_inst7 Lean.Nat Lean.Nat Lean.Nat (instHAdd_inst1 Lean.Nat instAddNat) (send_nat j) (OfNat_ofNat_inst1 Lean.Nat (Lean.Nat_succ Lean.Nat_zero) (instOfNatNat (Lean.Nat_succ Lean.Nat_zero)))) with (send_nat (S j))
      | |- context [List_cons_inst1 _ ?x (List_nil_inst1 _)] => change (List_cons_inst1 X x (List_nil_inst1 X)) with (to_list (x::nil))
      | |- context [List_cons_inst1 _ ?x (to_list ?xs)] => change (List_cons_inst1 X x (to_list xs)) with (to_list (x::xs))
      end
    | rewrite holds_eq | progress fold joinL | rewrite join_match | rewrite size_match | rewrite pred_match
    | rewrite nth_match | rewrite hd_match | rewrite last_match | reflexivity];
  match goal with |- ?G => fail 1 G end.
Lemma checked_head_app (xs : list X) (x : X) :
  ltac:(compare_types (@head_app X xs x) (TCS_head_app X (to_list xs) x)).
Proof. list_laws. Qed.
Lemma checked_last_cons (xs : list X) (x : X) :
  ltac:(compare_types (@last_cons X xs x) (TCS_last_cons X (to_list xs) x)).
Proof. list_laws. Qed.
Lemma checked_last_non_empty (xs : list X)  :
  ltac:(compare_types (@last_non_empty X xs ) (TCS_last_non_empty X (to_list xs) )).
Proof. list_laws. Qed.
Lemma checked_head_non_empty (xs : list X)  :
  ltac:(compare_types (@head_non_empty X xs ) (TCS_head_non_empty X (to_list xs) )).
Proof. list_laws. Qed.
Lemma checked_nth_cons (xs : list X) (j : nat) (x : X) :
  ltac:(compare_types (@nth_cons X xs j x) (TCS_nth_cons X (to_list xs) (send_nat j) x)).
Proof. list_laws. Qed.
Lemma checked_nth_last (xs : list X)  :
  ltac:(compare_types (@nth_last X xs ) (TCS_nth_last X (to_list xs) )).
Proof. list_laws. Qed.
Lemma checked_nth_length_cons (xs : list X) (x : X) :
  ltac:(compare_types (@nth_length_cons X xs x) (TCS_nth_length_cons X (to_list xs) x)).
Proof. list_laws. Qed.
Lemma checked_nth_length_app (xs : list X) (x : X) :
  ltac:(compare_types (@nth_length_app X xs x) (TCS_nth_length_app X (to_list xs) x)).
Proof. list_laws. Qed.
Lemma checked_length_one_iff_singl (xs : list X)  :
  ltac:(compare_types (@length_one_iff_singl X xs ) (TCS_length_one_iff_singl X (to_list xs) )).
Proof. list_laws. Qed.
Lemma checked_length_two_iff (xs : list X)  :
  ltac:(compare_types (@length_two_iff X xs ) (TCS_length_two_iff X (to_list xs) )).
Proof. list_laws. Qed.
Lemma checked_length_SSm_iff (xs : list X) (j : nat) :
  ltac:(compare_types (@length_SSm_iff X xs j) (TCS_length_SSm_iff X (to_list xs) (send_nat j))).
Proof. list_laws. Qed.
End Lists.

Lemma fold_wrap (X : Type) n (f : X -> Ensemble X) x y :
  n_fold_set n f x y <-> Holds (TCS_n_fold_set X (send_nat n) (wrel f) x y).
Proof.
  revert x y. induction n; intros x y.
  - change (Singleton _ x y <-> Holds (Lean.eq y x)). now rewrite one_set,holds_eq.
  - change (set_compose f (n_fold_set n f) x y <-> Holds
      (TCS_set_compose _ _ _ (wrel f) (TCS_n_fold_set X (send_nat n) (wrel f)) x y)).
    unfold set_compose,TCS_set_compose. rewrite holds_exists. apply ex_iff_morphism.
    intro z. rewrite holds_and. apply both_and; [symmetry;apply boxed|apply IHn].
Qed.
Lemma checked_sub_singleton_n_fold_set (X : Type) n (f : X -> Ensemble X) x :
  ltac:(compare_types (@sub_singleton_n_fold_set X n f x)
   (TCS_sub_singleton_n_fold_set X (send_nat n) (wrel f) x)).
Proof.
  rewrite holds_imp,holds_forall. apply impl_match.
  - apply forall_iff_local. intro. apply subsingle. intro. symmetry. apply boxed.
  - apply subsingle. intro. apply fold_wrap.
Qed.
Section Families.
Context (X I : Type) (F : I -> Ensemble X).
Lemma wrapped_family : TCS_Union_Fam X I (wrel F) = wrap (Union_Fam F).
Proof.
  apply holds_eq. apply pointwise. intro x. rewrite (family_transport F _ (fun n y => boxed (F n y)) x).
  symmetry. apply boxed.
Qed.
Lemma checked_union_fam_empty :
  ltac:(compare_types (@union_fam_empty X I F) (TCS_union_fam_empty X I (wrel F))).
Proof. rewrite wrapped_family. util. Qed.
Lemma decision_type : (forall i j : I, i = j \/ i <> j) <-> Holds (forall i j : I, Lean.Or (Lean.eq i j) (Ne _ i j)).
Proof. util. Qed.
Context (d : forall i j : I, i = j \/ i <> j) (e : forall i j : I, Lean.Or (Lean.eq i j) (Ne _ i j)).
Lemma checked_union_fam_singleton (x : X) :
  ltac:(compare_types (@union_fam_singleton X I d F x) (TCS_union_fam_singleton X I e (wrel F) x)).
Proof. rewrite wrapped_family. util. Qed.
Lemma checked_union_fam_sub_singleton :
  ltac:(compare_types (@union_fam_sub_singleton X I d F) (TCS_union_fam_sub_singleton X I e (wrel F))).
Proof. rewrite wrapped_family. util. Qed.
End Families.

Lemma nat_family {X Y : Type} (f : nat -> Ensemble X) (g : Lean.Nat -> TCS_Ensemble Y) x y
    (i : forall n, f n x <-> Holds (g (send_nat n) y)) :
    Union_Fam f x <-> Holds (TCS_Union_Fam _ _ g y).
Proof.
  rewrite (proj1 (holds_iff _ _) (witness _ (TCS_fam_iff _ _ _ _))), (exists_via _ _ send_read_nat).
  split.
  - intro h. revert i. destruct h as [n z e]. intro i. exists n. apply (i n). exact e.
  - intros [n e]. refine (@Fam_intro _ _ _ n _ _). apply (i n). exact e.
Qed.
Lemma checked_while_m_loop (b : Bexpr) (s : Stmt) (v : Valuation) :
  ltac:(compare_types (while_m_loop b s v) (TCS_while_m_loop (send_b b) (send_stmt s) (send_val v))).
Proof. pose proof (send_encode (While b s)) as E. cbn [send_stmt] in E.
  rewrite E,send_encode,val_extR,val_ext. apply forall_iff_local. intro w. rewrite program_concrete.
  apply both_iff; [reflexivity| ]. apply nat_family. intro n. symmetry. apply m_loop_match. Qed.
Lemma checked_traces_of_loop_step (p : Prg) (n : nat) (l : Trc) (k : Trc) :
  ltac:(compare_types (traces_of_loop_step p n l k) (TCS_traces_of_loop_step (send_prog p) (send_nat n) (send_trace l) (send_trace k))).
Proof. rewrite !holds_imp,(program_traces p l),(iter_trace _ _ _ (program_traces p) k).
  do 2 (apply impl_match; [reflexivity| ]). exact (iff_sym (iter_trace (S n) _ _ (program_traces p) (TSeq l k))). Qed.
Lemma checked_n_fold_prg_trace (n : nat) (p : Prg) (l : Trc) :
  ltac:(compare_types (n_fold_prg_trace n p l) (TCS_n_fold_prg_trace (send_nat n) (send_prog p) (send_trace l))).
Proof. rewrite holds_iff,prog_iteration,(iter_trace _ _ _ (program_traces p) l),(program_traces _ l). reflexivity. Qed.

Lemma fun_eq {A B : Type} (f g : A -> B) : f = g <-> forall a, f a = g a.
Proof. split; [intros ->; auto|apply functional_extensionality]. Qed.
Lemma via_input {Y : Type} (f g : TCS_Valuation -> Y) :
  Holds (Lean.eq f g) <-> forall v, Holds (Lean.eq (f (send_val v)) (g (send_val v))).
Proof.
  rewrite holds_eq. split; [intros -> v; apply holds_eq; reflexivity|intro e].
  extensionality v. rewrite <- (send_read_val v). apply holds_eq. apply e.
Qed.
Lemma same_concrete p q :
  denot_fun_nondet p = denot_fun_nondet q <->
  Holds (Lean.eq (TCS_denot_fun_nondet (send_prog p)) (TCS_denot_fun_nondet (send_prog q))).
Proof.
  rewrite fun_eq,via_input. apply forall_iff_local. intro v. rewrite val_extR,val_ext.
  apply forall_iff_local. intro w. now rewrite !program_concrete.
Qed.
Lemma branch_ext (f g : TCS_Ensemble TCS_Branch) :
  Holds (Lean.eq f g) <-> forall z, Holds (f (send_branch z)) <-> Holds (g (send_branch z)).
Proof.
  rewrite pointwise. split; [auto|intros h z; rewrite <- (send_read_branch z); apply h].
Qed.
Lemma choice_statement p q r :
  denot__S p = Union _ (denot__S q) (denot__S r) <->
  Holds (Lean.eq (TCS_denot__S (send_prog p))
    (TCS_Union _ (TCS_denot__S (send_prog q)) (TCS_denot__S (send_prog r)))).
Proof.
  rewrite set_eq,branch_ext. apply forall_iff_local. intro z. unfold TCS_Union.
  now rewrite either,holds_or,!program_symbolic.
Qed.
Lemma checked_compose_sub_spec (s : sub) (t : sub) :
  ltac:(compare_types (compose_sub_spec s t) (TCS_compose_sub_spec (send_sub s) (send_sub t))).
Proof. rewrite fun_eq,via_input. apply forall_iff_local. intro v.
  unfold TCS_denot_sub. rewrite holds_eq,send_compose,!send_Comp,(eq_via _ _ read_send_val). reflexivity. Qed.
Lemma checked_unfolding_iterations (p : Prg) :
  ltac:(compare_types (unfolding_iterations p) (TCS_unfolding_iterations (send_prog p))).
Proof. exact (same_concrete (PStar p) (PChoice PSkip (PSeq p (PStar p)))). Qed.
Lemma checked_choice_distributes (p : Prg) (q : Prg) (r : Prg) :
  ltac:(compare_types (choice_distributes p q r) (TCS_choice_distributes (send_prog p) (send_prog q) (send_prog r))).
Proof. exact (same_concrete (PSeq (PChoice p q) r) (PChoice (PSeq p r) (PSeq q r))). Qed.
Lemma checked_denotS_spec_choice (p : Prg) (q : Prg) :
  ltac:(compare_types (denotS_spec_choice p q) (TCS_denotS_spec_choice (send_prog p) (send_prog q))).
Proof. exact (choice_statement (PChoice p q) p q). Qed.
Lemma checked_denotS_spec_unfold (p : Prg) :
  ltac:(compare_types (denotS_spec_unfold p) (TCS_denotS_spec_unfold (send_prog p))).
Proof. exact (choice_statement (PStar p) PSkip (PSeq p (PStar p))). Qed.
Lemma checked_denotS_spec_ind (p : Prg) :
  ltac:(compare_types (denotS_spec_ind p) (TCS_denotS_spec_ind (send_prog p))).
Proof. rewrite set_eq,branch_ext. apply forall_iff_local. intro z. apply both_iff.
  - exact (iff_sym (program_symbolic (PStar p) z)).
  - apply nat_family. intro n. rewrite prog_iteration. symmetry. apply program_symbolic. Qed.
Lemma checked_denotS_spec_seq (p : Prg) (q : Prg) :
  ltac:(compare_types (denotS_spec_seq p q) (TCS_denotS_spec_seq (send_prog p) (send_prog q))).
Proof. rewrite set_eq,branch_ext. apply forall_iff_local. intros [s b]. apply both_iff.
  - exact (iff_sym (program_symbolic (PSeq p q) (s,b))).
  - unfold TCS_denot__S_match_1,send_branch. cbn [Datatypes.fst Datatypes.snd]. match goal with |- _ <-> Holds ?P => let Q := eval hnf in P in change (Holds P) with (Holds Q) end.
    rewrite (exists_via _ _ send_read_sub). apply ex_iff_morphism. intro u.
    rewrite (exists_via _ _ send_read_sub). apply ex_iff_morphism. intro v.
    rewrite (exists_via _ _ send_read_b). apply ex_iff_morphism. intro a.
    rewrite (exists_via _ _ send_read_b). apply ex_iff_morphism. intro c.
    rewrite !holds_and, !holds_eq,send_compose,send_Bapply.
    apply both_and; [exact (iff_sym (program_symbolic p (u,a)))| ].
    apply both_and; [exact (iff_sym (program_symbolic q (v,c)))| ].
    apply both_and; [exact (iff_sym (eq_via _ _ read_send_sub s (compose_subs u v)))| ].
    match goal with |- ?x = ?y <-> _ => exact (iff_sym (eq_via _ _ read_send_b x y)) end. Qed.
