From Stdlib Require Import Strings.Ascii Strings.String.
From BigStepSymbEx Require Import Expr Syntax Maps.
From LeanImport Require Lean.
Require Import Port.
Import Maps While.
Close Scope lean_scope.

Definition send_bool (x : bool) : Bool :=
  match x with
  | true => Bool_true
  | false => Bool_false
  end.
Definition read_bool (x : Bool) : bool :=
  match x with
  | Bool_true => true
  | Bool_false => false
  end.
Lemma read_send_bool (x : bool) : read_bool (send_bool x) = x.
Proof. induction x; cbn; f_equal; auto. Qed.
Lemma send_read_bool (x : Bool) : send_bool (read_bool x) = x.
Proof. induction x; cbn; f_equal; auto. Qed.

Fixpoint send_nat (x : nat) : Lean.Nat :=
  match x with
  | O => Lean.Nat_zero
  | S v0 => Lean.Nat_succ (send_nat v0)
  end.
Fixpoint read_nat (x : Lean.Nat) : nat :=
  match x with
  | Lean.Nat_zero => O
  | Lean.Nat_succ v0 => S (read_nat v0)
  end.
Lemma read_send_nat (x : nat) : read_nat (send_nat x) = x.
Proof. induction x; cbn; f_equal; auto. Qed.
Lemma send_read_nat (x : Lean.Nat) : send_nat (read_nat x) = x.
Proof. induction x; cbn; f_equal; auto. Qed.

From Stdlib Require Import Classical_Prop.
Inductive BoxP (P : Prop) : SProp := boxP : P -> BoxP P.
Lemma unbox (P : Prop) (h : BoxP P) : P.
Proof.
  apply NNPP. intro n.
  assert (bad : Port.False) by (destruct h as [p]; destruct (n p)).
  destruct bad.
Qed.
Lemma send_le_proof i j (h : i <= j) : Lean.Nat_le (send_nat i) (send_nat j).
Proof. induction h; constructor; assumption. Qed.
Lemma imported_eq {A : Type} (x y : A) (e : Lean.eq x y) : x = y.
Proof. destruct e. reflexivity. Qed.
Lemma read_le_proof i j (h : Lean.Nat_le i j) : read_nat i <= read_nat j.
Proof.
  apply unbox. induction h.
  - constructor. constructor.
  - constructor. apply le_S. apply unbox. assumption.
Qed.

Definition send_byte (a : ascii) : UInt8 :=
  UInt8_ofBitVec (BitVec_ofFin (send_nat 8)
    (Lean.Fin_mk (send_nat 256) (send_nat (nat_of_ascii a))
      (send_le_proof _ _ (nat_ascii_bounded a)))).
Definition read_byte (u : UInt8) : ascii :=
  ascii_of_nat (read_nat (Lean.val _ (toFin _ (toBitVec u)))).
Lemma read_send_byte a : read_byte (send_byte a) = a.
Proof. change (ascii_of_nat (read_nat (send_nat (nat_of_ascii a))) = a).
  rewrite read_send_nat. apply ascii_nat_embedding. Qed.

Lemma byte_ext u v : Lean.val _ (toFin _ (toBitVec u)) = Lean.val _ (toFin _ (toBitVec v)) -> u = v.
Proof. destruct u as [[[x h]]], v as [[[y k]]]. intro e. change (x = y) in e. subst y. reflexivity. Qed.
Lemma send_read_byte u : send_byte (read_byte u) = u.
Proof.
  apply byte_ext. set (n := Lean.val _ (toFin _ (toBitVec u))).
  change (send_nat (nat_of_ascii (ascii_of_nat (read_nat n))) = n).
  rewrite nat_ascii_embedding; [apply send_read_nat |].
  exact (read_le_proof (Lean.Nat_succ n) (send_nat 256) (Lean.isLt _ (toFin _ (toBitVec u)))).
Qed.

Fixpoint send_string (x : string) : ICTAC_string :=
  match x with
  | EmptyString => List_nil_inst1 UInt8
  | String a s => List_cons_inst1 UInt8 (send_byte a) (send_string s)
  end.
Fixpoint read_string (x : ICTAC_string) : string :=
  match x with
  | List_nil_inst1 _ => EmptyString
  | List_cons_inst1 _ a s => String (read_byte a) (read_string s)
  end.
Lemma read_send_string x : read_string (send_string x) = x.
Proof. induction x; cbn [send_string read_string]; f_equal; auto using read_send_byte. Qed.
Lemma send_read_string x : send_string (read_string x) = x.
Proof. induction x; cbn [send_string read_string]; f_equal; auto using send_read_byte. Qed.
Fixpoint send_a (x : Aexpr) : ICTAC_Aexpr :=
  match x with
  | AConst v0 => ICTAC_Aexpr_AConst (send_nat v0)
  | AVar v0 => ICTAC_Aexpr_AVar (send_string v0)
  | APlus v0 v1 => ICTAC_Aexpr_APlus (send_a v0) (send_a v1)
  end.
Fixpoint read_a (x : ICTAC_Aexpr) : Aexpr :=
  match x with
  | ICTAC_Aexpr_AConst v0 => AConst (read_nat v0)
  | ICTAC_Aexpr_AVar v0 => AVar (read_string v0)
  | ICTAC_Aexpr_APlus v0 v1 => APlus (read_a v0) (read_a v1)
  end.
Lemma read_send_a (x : Aexpr) : read_a (send_a x) = x.
Proof. induction x; cbn [send_a read_a]; f_equal; auto using read_send_nat, read_send_string. Qed.
Lemma send_read_a (x : ICTAC_Aexpr) : send_a (read_a x) = x.
Proof. induction x; cbn [send_a read_a]; f_equal; auto using send_read_nat, send_read_string. Qed.

Fixpoint send_b (x : Bexpr) : ICTAC_Bexpr :=
  match x with
  | BTrue => ICTAC_Bexpr_BTrue
  | BFalse => ICTAC_Bexpr_BFalse
  | BNot v0 => ICTAC_Bexpr_BNot (send_b v0)
  | BAnd v0 v1 => ICTAC_Bexpr_BAnd (send_b v0) (send_b v1)
  | BLeq v0 v1 => ICTAC_Bexpr_BLeq (send_a v0) (send_a v1)
  end.
Fixpoint read_b (x : ICTAC_Bexpr) : Bexpr :=
  match x with
  | ICTAC_Bexpr_BTrue => BTrue
  | ICTAC_Bexpr_BFalse => BFalse
  | ICTAC_Bexpr_BNot v0 => BNot (read_b v0)
  | ICTAC_Bexpr_BAnd v0 v1 => BAnd (read_b v0) (read_b v1)
  | ICTAC_Bexpr_BLeq v0 v1 => BLeq (read_a v0) (read_a v1)
  end.
Lemma read_send_b (x : Bexpr) : read_b (send_b x) = x.
Proof. induction x; cbn [send_b read_b]; f_equal; auto using read_send_a. Qed.
Lemma send_read_b (x : ICTAC_Bexpr) : send_b (read_b x) = x.
Proof. induction x; cbn [send_b read_b]; f_equal; auto using send_read_a. Qed.

Fixpoint send_stmt (x : While.Stmt) : ICTAC_While_Stmt :=
  match x with
  | SSkip => ICTAC_While_Stmt_SSkip
  | SAsgn v0 v1 => ICTAC_While_Stmt_SAsgn (send_string v0) (send_a v1)
  | SSeq v0 v1 => ICTAC_While_Stmt_SSeq (send_stmt v0) (send_stmt v1)
  | SIf v0 v1 v2 => ICTAC_While_Stmt_SIf (send_b v0) (send_stmt v1) (send_stmt v2)
  | SWhile v0 v1 => ICTAC_While_Stmt_SWhile (send_b v0) (send_stmt v1)
  end.
Fixpoint read_stmt (x : ICTAC_While_Stmt) : While.Stmt :=
  match x with
  | ICTAC_While_Stmt_SSkip => SSkip
  | ICTAC_While_Stmt_SAsgn v0 v1 => SAsgn (read_string v0) (read_a v1)
  | ICTAC_While_Stmt_SSeq v0 v1 => SSeq (read_stmt v0) (read_stmt v1)
  | ICTAC_While_Stmt_SIf v0 v1 v2 => SIf (read_b v0) (read_stmt v1) (read_stmt v2)
  | ICTAC_While_Stmt_SWhile v0 v1 => SWhile (read_b v0) (read_stmt v1)
  end.
Lemma read_send_stmt (x : While.Stmt) : read_stmt (send_stmt x) = x.
Proof. induction x; cbn [send_stmt read_stmt]; f_equal; auto using read_send_string, read_send_a, read_send_b. Qed.
Lemma send_read_stmt (x : ICTAC_While_Stmt) : send_stmt (read_stmt x) = x.
Proof. induction x; cbn [send_stmt read_stmt]; f_equal; auto using send_read_string, send_read_a, send_read_b. Qed.

Theorem names : send_string X = ICTAC_While_X /\ send_string Y = ICTAC_While_Y /\ send_string Z = ICTAC_While_Z.
Proof. repeat split. Qed.
Print Assumptions read_send_stmt.
Print Assumptions send_read_stmt.
Print Assumptions names.

From Stdlib Require Import Logic.FunctionalExtensionality.
Definition send_sub (s : sub) : ICTAC_sub := fun x => send_a (s (read_string x)).
Definition send_val (v : Valuation) : ICTAC_Valuation := fun x => send_nat (v (read_string x)).
Definition read_sub (s : ICTAC_sub) : sub := fun x => read_a (s (send_string x)).
Definition read_val (v : ICTAC_Valuation) : Valuation := fun x => read_nat (v (send_string x)).
Lemma read_send_sub s : read_sub (send_sub s) = s.
Proof. extensionality x. unfold read_sub, send_sub. now rewrite read_send_string, read_send_a. Qed.
Lemma send_read_sub s : send_sub (read_sub s) = s.
Proof. extensionality x. unfold read_sub, send_sub. now rewrite send_read_string, send_read_a. Qed.
Lemma read_send_val v : read_val (send_val v) = v.
Proof. extensionality x. unfold read_val, send_val. now rewrite read_send_string, read_send_nat. Qed.
Lemma send_read_val v : send_val (read_val v) = v.
Proof. extensionality x. unfold read_val, send_val. now rewrite send_read_string, send_read_nat. Qed.

Lemma send_id : send_sub id_sub = ICTAC_id_sub.
Proof. extensionality x. change (ICTAC_Aexpr_AVar (send_string (read_string x)) = ICTAC_Aexpr_AVar x).
  now rewrite send_read_string. Qed.

Lemma send_plus a b : Nat_add (send_nat a) (send_nat b) = send_nat (a+b).
Proof.
  induction b.
  - rewrite PeanoNat.Nat.add_0_r. reflexivity.
  - rewrite PeanoNat.Nat.add_succ_r. exact (f_equal Lean.Nat_succ IHb).
Qed.
Lemma send_le a b : Nat_ble (send_nat a) (send_nat b) = send_bool (Nat.leb a b).
Proof. revert b. induction a; intros [|b]; try reflexivity. exact (IHa b). Qed.
Lemma send_and a b : Bool_and (send_bool a) (send_bool b) = send_bool (andb a b).
Proof. destruct a, b; reflexivity. Qed.
Lemma send_not a : Bool_not (send_bool a) = send_bool (negb a).
Proof. destruct a; reflexivity. Qed.

Theorem send_Aapply s e : ICTAC_Aapply (send_sub s) (send_a e) = send_a (Aapply s e).
Proof.
  induction e as [n|x|a i b j].
  - reflexivity.
  - change (send_a (s (read_string (send_string x))) = send_a (s x)).
    now rewrite read_send_string.
  - exact (f_equal2 ICTAC_Aexpr_APlus i j).
Qed.
Theorem send_Bapply s b : ICTAC_Bapply (send_sub s) (send_b b) = send_b (Bapply s b).
Proof.
  induction b as [ | |b i|a i b j|a b]; try reflexivity.
  - exact (f_equal ICTAC_Bexpr_BNot i).
  - exact (f_equal2 ICTAC_Bexpr_BAnd i j).
  - exact (f_equal2 ICTAC_Bexpr_BLeq (send_Aapply s a) (send_Aapply s b)).
Qed.
Theorem send_Aeval v e : ICTAC_Aeval (send_val v) (send_a e) = send_nat (Aeval v e).
Proof.
  induction e as [n|x|a i b j].
  - reflexivity.
  - change (send_nat (v (read_string (send_string x))) = send_nat (v x)).
    now rewrite read_send_string.
  - exact (Logic.eq_trans (f_equal2 Nat_add i j) (send_plus _ _)).
Qed.
Theorem send_Beval v b : ICTAC_Beval (send_val v) (send_b b) = send_bool (Beval v b).
Proof.
  induction b as [ | |b i|a i b j|a b]; try reflexivity.
  - exact (Logic.eq_trans (f_equal Bool_not i) (send_not _)).
  - exact (Logic.eq_trans (f_equal2 Bool_and i j) (send_and _ _)).
  - exact (Logic.eq_trans (f_equal2 Nat_ble (send_Aeval v a) (send_Aeval v b)) (send_le _ _)).
Qed.
Theorem send_Comp v s : ICTAC_Comp (send_val v) (send_sub s) = send_val (Comp v s).
Proof. extensionality x. exact (send_Aeval v (s (read_string x))). Qed.
Print Assumptions send_Aapply.
Print Assumptions send_Bapply.
Print Assumptions send_Aeval.
Print Assumptions send_Beval.
Print Assumptions send_Comp.
Lemma compare_eqb {X Y : Type} (f : X -> Y) (g : Y -> X) (inv : forall x, g (f x) = x)
    (eq : X -> X -> bool) (spec : forall x y, Bool.reflect (x = y) (eq x y))
    (d : ICTAC_HasEqb Y) (x y : X) :
    ICTAC_HasEqb_eqb Y d (f x) (f y) = send_bool (eq x y).
Proof.
  destruct d as [op law]. change (op (f x) (f y) = send_bool (eq x y)).
  specialize (law (f x) (f y)).
  destruct (spec x y) as [e|ne].
  - subst. destruct (op (f y) (f y)); [ | reflexivity].
    destruct (law (Lean.eq_refl _)).
  - destruct (op (f x) (f y)); [reflexivity |].
    exfalso. apply ne. rewrite <- (inv x), <- (inv y).
    exact (f_equal g (imported_eq _ _ law)).
Qed.

Lemma send_nat_eqb n m :
    ICTAC_HasEqb_eqb Lean.Nat ICTAC_nat_eqb (send_nat n) (send_nat m) = send_bool (Nat.eqb n m).
Proof. exact (compare_eqb send_nat read_nat read_send_nat Nat.eqb PeanoNat.Nat.eqb_spec ICTAC_nat_eqb n m). Qed.
Lemma send_string_eq x y :
    ICTAC_HasEqb_eqb ICTAC_string ICTAC_string_eqb (send_string x) (send_string y) =
    send_bool (String.eqb x y).
Proof. exact (compare_eqb send_string read_string read_send_string String.eqb String.eqb_spec ICTAC_string_eqb x y). Qed.
Lemma send_update {A B : Type} (f : A -> B) (m : string -> A) x e :
  ICTAC_update ICTAC_string B ICTAC_string_eqb (fun k => f (m (read_string k)))
    (send_string x) (f e) = (fun k => f (update m x e (read_string k))).
Proof.
  extensionality k. rewrite <- (send_read_string k).
  unfold ICTAC_update, update. rewrite send_string_eq, read_send_string.
  change (cond B (send_bool (String.eqb x (read_string k))) (f e) (f (m (read_string k))) =
          f (if String.eqb x (read_string k) then e else m (read_string k))).
  destruct (String.eqb x (read_string k)); reflexivity.
Qed.
Print Assumptions send_nat_eqb.
Print Assumptions send_string_eq.
Print Assumptions send_update.
From BigStepSymbEx Require Import Limits.
From Stdlib Require Import Arith.PeanoNat.

Definition send_option {A B : Type} (f : A -> B) (x : option A) : Option_inst1 B :=
  match x with None => Option_none_inst1 B | Some a => Option_some_inst1 B (f a) end.

Theorem send_bind {A B C D : Type} (f : A -> C) (g : B -> D)
  (x : option A) (k : A -> option B) (h : C -> Option_inst1 D)
  (hk : forall a, h (f a) = send_option g (k a)) :
  ICTAC_option_bind C D (send_option f x) h = send_option g (option_bind x k).
Proof. destruct x; [apply hk | reflexivity]. Qed.





Theorem send_limit {A B : Type} (tr : A -> B) (f : nat -> option A) (g : Lean.Nat -> Option_inst1 B)
  (hf : forall i j, i <= j -> lessdef (f i) (f j))
  (hg : forall i j, Lean.Nat_le i j -> ICTAC_lessdef B (g i) (g j))
  (h : forall n, g (send_nat n) = send_option tr (f n)) :
  Lean.eq (ICTAC_limit B g hg) (send_option tr (Limits.limit f hf)).
Proof.
  destruct (Limits.limit_charact f hf) as [i hi].
  destruct (ICTAC_limit_charact B g hg) as [j hj].
  pose (k := Nat.max i (read_nat j)).
  assert (jk : Lean.Nat_le j (send_nat k)).
  { pose proof (send_le_proof _ _ (Nat.le_max_r i (read_nat j))) as le.
    rewrite send_read_nat in le. exact le. }
  pose proof (imported_eq _ _ (hj _ jk)) as e.
  rewrite <- e, h, hi by apply Nat.le_max_l. constructor.
Qed.
Print Assumptions send_limit.
From BigStepSymbEx Require Import BigStep.

Definition compatible (f : Valuation -> option Valuation)
  (g : ICTAC_Valuation -> Option_inst1 ICTAC_Valuation) :=
  forall v, g (send_val v) = send_option send_val (f v).

Lemma send_fuel f g (h : compatible f g) b n :
  compatible (loop_fuel__C n f b) (ICTAC_loop_fuel__C (send_nat n) g (send_b b)).
Proof.
  induction n as [|n ih]; intro v.
  - reflexivity.
  - change (cond _ (ICTAC_Beval (send_val v) (send_b b))
      (ICTAC_option_bind _ _ (g (send_val v)) (ICTAC_loop_fuel__C (send_nat n) g (send_b b)))
      (Option_some_inst1 _ (send_val v)) =
      send_option send_val (if Beval v b then option_bind (f v) (loop_fuel__C n f b) else Some v)).
    rewrite send_Beval, h. destruct (Beval v b).
    + exact (send_bind send_val send_val (f v) _ _ ih).
    + reflexivity.
Qed.

Lemma send_loop f g (h : compatible f g) b :
  compatible (loop__C f b) (ICTAC_loop__C g (send_b b)).
Proof.
  intro v. apply imported_eq. unfold loop__C, ICTAC_loop__C.
  apply send_limit. intro n. exact (send_fuel f g h b n v).
Qed.

Theorem send_denot_fun p : compatible (denot_fun p) (ICTAC_denot_fun (send_stmt p)).
Proof.
  induction p as [|x e|p i q j|b p i q j|b p i]; intro v.
  - reflexivity.
  - change (Option_some_inst1 _ (ICTAC_update _ _ ICTAC_string_eqb (send_val v) (send_string x)
      (ICTAC_Aeval (send_val v) (send_a e))) =
      Option_some_inst1 _ (send_val (update v x (Aeval v e)))).
    rewrite send_Aeval. exact (f_equal (Option_some_inst1 _) (send_update send_nat v x _)).
  - change (ICTAC_option_bind _ _ (ICTAC_denot_fun (send_stmt p) (send_val v))
      (ICTAC_denot_fun (send_stmt q)) = send_option send_val (option_bind (denot_fun p v) (denot_fun q))).
    rewrite i. exact (send_bind send_val send_val _ _ _ j).
  - change (cond _ (ICTAC_Beval (send_val v) (send_b b))
      (ICTAC_denot_fun (send_stmt p) (send_val v)) (ICTAC_denot_fun (send_stmt q) (send_val v)) =
      send_option send_val (if Beval v b then denot_fun p v else denot_fun q v)).
    rewrite send_Beval. destruct (Beval v b); [apply i | apply j].
  - exact (send_loop _ _ i b v).
Qed.
Print Assumptions send_denot_fun.
(* LF Lean represents Lean propositions in SProp. The wrapper permits
   quantification over their evidence in the authors' Prop statements. *)
Inductive Holds (P : SProp) : Prop := witness : P -> Holds P.

Lemma some_value (o : option Valuation) (w : Valuation) :
  o = Some w <-> send_option send_val o = Option_some_inst1 _ (send_val w).
Proof.
  split; [intros ->; reflexivity |].
  destruct o as [v|]; intro h; [ | discriminate].
  change (Option_some_inst1 _ (send_val v) = Option_some_inst1 _ (send_val w)) in h.
  injection h as e. apply (f_equal read_val) in e. now rewrite !read_send_val in e; subst.
Qed.

Theorem concrete_side p v w :
  denot_fun p v = Some w <->
  Holds (Lean.eq (ICTAC_denot_fun (send_stmt p) (send_val v)) (Option_some_inst1 _ (send_val w))).
Proof.
  rewrite (send_denot_fun p v), some_value.
  split; [intro e; rewrite e; constructor; constructor |].
  intros [e]. exact (imported_eq _ _ e).
Qed.

Theorem symbolic_side p v w :
  big_step_partial p v w <->
  Holds (ICTAC_big_step_partial (send_stmt p) (send_val v) (send_val w)).
Proof.
  rewrite <- (concrete_symbolic_correspondence p v w), concrete_side.
  pose proof (ICTAC_concrete_symbolic_correspondence (send_stmt p) (send_val v) (send_val w)) as h.
  split; intros [e]; constructor.
  - exact (Iff_mp _ _ h e).
  - exact (Iff_mpr _ _ h e).
Qed.

Theorem theorem1_correspondence p v w :
  (denot_fun p v = Some w <-> big_step_partial p v w) <->
  Holds (Iff (Lean.eq (ICTAC_denot_fun (send_stmt p) (send_val v)) (Option_some_inst1 _ (send_val w)))
             (ICTAC_big_step_partial (send_stmt p) (send_val v) (send_val w))).
Proof.
  rewrite concrete_side, symbolic_side.
  split.
  - intros [to from]. constructor. constructor.
    + intro e. destruct (to (witness _ e)) as [h]. exact h.
    + intro e. destruct (from (witness _ e)) as [h]. exact h.
  - intros [h]. split; intros [e]; constructor.
    + exact (Iff_mp _ _ h e).
    + exact (Iff_mpr _ _ h e).
Qed.
Print Assumptions concrete_side.
Print Assumptions symbolic_side.
Print Assumptions theorem1_correspondence.
From Stdlib Require Import Lists.List Relations Classical_Prop.
From BigStepSymbEx Require Import SmallStep.
Import ListNotations.
Open Scope list_scope.
Definition send_event (x : trace_step) : ICTAC_trace_step :=
  match x with
  | Asgn v0 v1 => ICTAC_trace_step_Asgn (send_string v0) (send_a v1)
  | Cond v0 => ICTAC_trace_step_Cond (send_b v0)
  end.
Definition read_event (x : ICTAC_trace_step) : trace_step :=
  match x with
  | ICTAC_trace_step_Asgn v0 v1 => Asgn (read_string v0) (read_a v1)
  | ICTAC_trace_step_Cond v0 => Cond (read_b v0)
  end.
Lemma read_send_event (x : trace_step) : read_event (send_event x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_string, read_send_a, read_send_b. Qed.
Lemma send_read_event (x : ICTAC_trace_step) : send_event (read_event x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_string, send_read_a, send_read_b. Qed.

Fixpoint send_trace (t : trace__S) : ICTAC_trace__S :=
  match t with
  | [] => List_nil_inst1 ICTAC_trace_step
  | e :: u => List_cons_inst1 ICTAC_trace_step (send_event e) (send_trace u)
  end.
Fixpoint read_trace (t : ICTAC_trace__S) : trace__S :=
  match t with
  | List_nil_inst1 _ => []
  | List_cons_inst1 _ e u => read_event e :: read_trace u
  end.
Lemma read_send_trace t : read_trace (send_trace t) = t.
Proof. induction t; cbn [read_trace send_trace]; f_equal; auto using read_send_event. Qed.
Lemma send_read_trace t : send_trace (read_trace t) = t.
Proof. induction t; cbn [read_trace send_trace]; f_equal; auto using send_read_event. Qed.

Definition append := HAppend_hAppend_inst7 ICTAC_trace__S (List_inst1 ICTAC_trace_step)
  ICTAC_trace__S (instHAppendOfAppend_inst1 ICTAC_trace__S (List_instAppend_inst1 ICTAC_trace_step)).
Lemma send_append s t : send_trace (s ++ t) = append (send_trace s) (send_trace t).
Proof.
  induction s as [|x s ih]; [reflexivity |].
  exact (f_equal (List_cons_inst1 _ (send_event x)) ih).
Qed.
Lemma read_append s t : read_trace (append s t) = read_trace s ++ read_trace t.
Proof.
  rewrite <- (send_read_trace s), <- (send_read_trace t), <- send_append.
  now rewrite !read_send_trace.
Qed.

Definition send_state (c : trace__S * Stmt) :=
  Prod_mk_inst3 ICTAC_trace__S ICTAC_While_Stmt (send_trace (Datatypes.fst c)) (send_stmt (Datatypes.snd c)).
Definition read_state (c : Prod_inst3 ICTAC_trace__S ICTAC_While_Stmt) :=
  match c with Prod_mk_inst3 _ _ t p => (read_trace t, read_stmt p) end.
Lemma read_send_state c : read_state (send_state c) = c.
Proof. destruct c; unfold send_state, read_state. cbn [Datatypes.fst Datatypes.snd]. now rewrite read_send_trace,read_send_stmt. Qed.

Lemma send_red a b (e : red__S a b) : ICTAC_red__S (send_state a) (send_state b).
Proof.
  induction e; unfold send_state in *; cbn [Datatypes.fst Datatypes.snd send_stmt] in *;
    try rewrite send_append; constructor; assumption.
Qed.



Lemma read_red a b (e : ICTAC_red__S a b) : BoxP (red__S (read_state a) (read_state b)).
Proof.
  induction e; unfold read_state in *; cbn [read_stmt] in *; constructor;
    try (fold append; rewrite read_append);
    cbn [read_trace read_event read_b]; constructor; apply unbox; assumption.
Qed.

Theorem step_correspondence a b :
  red__S a b <-> Holds (ICTAC_red__S (send_state a) (send_state b)).
Proof.
  split; [intro h; constructor; now apply send_red |].
  intros [e]. pose proof (read_red _ _ e) as k.
  rewrite !read_send_state in k. exact (unbox _ k).
Qed.
Lemma send_star a b (h : red_star__S a b) : ICTAC_red_star__S (send_state a) (send_state b).
Proof.
  induction h.
  - constructor.
  - eapply ICTAC_clos_refl_trans_n1_tail; [apply send_red; eassumption | assumption].
Qed.

Lemma read_star a b (h : ICTAC_red_star__S a b) :
    BoxP (red_star__S (read_state a) (read_state b)).
Proof.
  induction h.
  - constructor; constructor.
  - constructor. econstructor 2.
    + apply unbox. apply read_red. eassumption.
    + apply unbox; assumption.
Qed.

Theorem star_correspondence a b :
  red_star__S a b <-> Holds (ICTAC_red_star__S (send_state a) (send_state b)).
Proof.
  split; [intro h; constructor; now apply send_star |].
  intros [e]. pose proof (read_star _ _ e) as k.
  rewrite !read_send_state in k. exact (unbox _ k).
Qed.
Theorem canonical_correspondence p t :
  canonical p t <-> Holds (ICTAC_canonical (send_stmt p) (send_trace t)).
Proof. exact (star_correspondence ([],p) (t,SSkip)). Qed.
Print Assumptions step_correspondence.
Print Assumptions canonical_correspondence.
From BigStepSymbEx Require Import Correspondence.

Lemma send_asgn s x e :
  ICTAC_update _ _ ICTAC_string_eqb (send_sub s) (send_string x)
    (ICTAC_Aapply (send_sub s) (send_a e)) =
  send_sub (update s x (Aapply s e)).
Proof. rewrite send_Aapply. exact (send_update send_a s x _). Qed.

Theorem send_acc t s :
  ICTAC_acc_subst (send_trace t) (send_sub s) = send_sub (acc_subst t s).
Proof.
  revert s. induction t as [|[x e | b] t ih]; intro s; try reflexivity.
  - change (ICTAC_acc_subst (send_trace t) (ICTAC_update _ _ ICTAC_string_eqb (send_sub s)
      (send_string x) (ICTAC_Aapply (send_sub s) (send_a e))) =
      send_sub (acc_subst t (update s x (Aapply s e)))).
    rewrite send_asgn. apply ih.
  - exact (ih s).
Qed.

Theorem send_pc t s :
  ICTAC_acc_pc (send_trace t) (send_sub s) = send_b (acc_pc t s).
Proof.
  revert s. induction t as [|[x e | b] t ih]; intro s; try reflexivity.
  - change (ICTAC_acc_pc (send_trace t) (ICTAC_update _ _ ICTAC_string_eqb (send_sub s)
      (send_string x) (ICTAC_Aapply (send_sub s) (send_a e))) =
      send_b (acc_pc t (update s x (Aapply s e)))).
    rewrite send_asgn. apply ih.
  - exact (f_equal2 ICTAC_Bexpr_BAnd (send_Bapply s b) (ih s)).
Qed.
From Stdlib Require Import Sets.Ensembles.
Lemma holds_exists {A : Type} (P : A -> SProp) :
  Holds (Port.Exists A P) <-> exists a, Holds (P a).
Proof.
  split.
  - intros [h]. apply unbox. destruct h as [a ha]. constructor. exists a. constructor. exact ha.
  - intros [a [h]]. constructor. econstructor. exact h.
Qed.
Lemma holds_and P Q : Holds (Lean.And P Q) <-> Holds P /\ Holds Q.
Proof.
  split.
  - intros [h]. apply unbox. destruct h as [i j]. constructor. split; constructor; assumption.
  - intros [[i] [j]]. constructor. constructor; assumption.
Qed.
Lemma holds_iff P Q : Holds (Iff P Q) <-> (Holds P <-> Holds Q).
Proof.
  split.
  - intros [h]. split; intros [e]; constructor; [exact (Iff_mp _ _ h e)|exact (Iff_mpr _ _ h e)].
  - intros [i j]. constructor. constructor.
    + intro e. destruct (i (witness _ e)) as [h]. exact h.
    + intro e. destruct (j (witness _ e)) as [h]. exact h.
Qed.
Lemma holds_eq {A : Type} (x y : A) : Holds (Lean.eq x y) <-> x = y.
Proof. split; [intros [e]; exact (imported_eq _ _ e) | intros ->; constructor; constructor]. Qed.

Lemma send_condition b v :
  Holds (ICTAC_denot__B (send_b b) (send_val v)) <-> Beval v b = true.
Proof.
  unfold ICTAC_denot__B. rewrite holds_eq, send_Beval.
  destruct (Beval v b); cbn; split; intro h; try reflexivity; discriminate.
Qed.

Theorem feasible_correspondence t : feasible t <-> Holds (ICTAC_feasible (send_trace t)).
Proof.
  unfold ICTAC_feasible, ICTAC_Inhabited.
  rewrite <- send_id, send_pc, holds_exists.
  split.
  - intros [v hv]. exists (send_val v). now apply send_condition.
  - intros [v hv]. exists (read_val v). apply send_condition. now rewrite send_read_val.
Qed.

Definition lean_traces p := Port.Exists ICTAC_trace__S
  (fun t => Lean.And (ICTAC_canonical p t) (ICTAC_feasible t)).
Definition lean_branches p := Port.Exists (ICTAC_Valuation -> ICTAC_Valuation)
  (fun F => Port.Exists (ICTAC_Ensemble ICTAC_Valuation)
    (fun B => Lean.And (ICTAC_denot__S p (Prod_mk_inst3 _ _ F B)) (ICTAC_Inhabited _ B))).

Theorem traces_side p :
  (exists t, canonical p t /\ feasible t) <-> Holds (lean_traces (send_stmt p)).
Proof.
  unfold lean_traces. rewrite holds_exists. split.
  - intros [t [i j]]. exists (send_trace t).
    rewrite holds_and, <- canonical_correspondence, <- feasible_correspondence. auto.
  - intros [t h]. exists (read_trace t). rewrite canonical_correspondence,
      feasible_correspondence, send_read_trace, <- holds_and. exact h.
Qed.

Theorem branches_side p :
  (exists F B, In _ (denot__S p) (F,B) /\ Inhabited _ B) <-> Holds (lean_branches (send_stmt p)).
Proof.
  rewrite big_small_correspondence, traces_side.
  symmetry. apply holds_iff. constructor. apply ICTAC_big_small_correspondence.
Qed.

Theorem theorem2_correspondence p :
  ((exists F B, In _ (denot__S p) (F,B) /\ Inhabited _ B) <->
    exists t, canonical p t /\ feasible t) <->
  Holds (Iff (lean_branches (send_stmt p)) (lean_traces (send_stmt p))).
Proof. rewrite holds_iff, branches_side, traces_side. reflexivity. Qed.
Print Assumptions send_acc.
Print Assumptions send_pc.
Print Assumptions feasible_correspondence.
Print Assumptions branches_side.
Print Assumptions theorem2_correspondence.
From BigStepSymbEx Require Import Direct.

Check ICTAC_correctness.
Check ICTAC_completeness.
Definition send_cfg (c : SConfig) :=
  Prod_mk_inst3 (Prod_inst3 ICTAC_While_Stmt ICTAC_sub) ICTAC_Bexpr
    (Prod_mk_inst3 _ _ (send_stmt (Datatypes.fst (Datatypes.fst c))) (send_sub (Datatypes.snd (Datatypes.fst c))))
    (send_b (Datatypes.snd c)).
Definition read_cfg (c : ICTAC_SConfig) : SConfig :=
  match c with
  | Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ p s) a => (read_stmt p,read_sub s,read_b a)
  end.
Lemma read_send_cfg c : read_cfg (send_cfg c) = c.
Proof. destruct c as [[p s] a]. unfold read_cfg,send_cfg. cbn [Datatypes.fst Datatypes.snd].
  now rewrite read_send_stmt,read_send_sub,read_send_b. Qed.

Lemma read_asgn s x e :
  read_sub (ICTAC_update _ _ ICTAC_string_eqb s x (ICTAC_Aapply s e)) =
    update (read_sub s) (read_string x) (Aapply (read_sub s) (read_a e)).
Proof.
  rewrite <- (send_read_sub s), <- (send_read_string x), <- (send_read_a e), send_asgn.
  now rewrite !read_send_sub,read_send_string,read_send_a.
Qed.
Lemma read_Bapply s b :
  read_b (ICTAC_Bapply s b) = Bapply (read_sub s) (read_b b).
Proof.
  rewrite <- (send_read_sub s), <- (send_read_b b), send_Bapply.
  now rewrite !read_send_b,read_send_sub.
Qed.
Lemma send_step a b (h : Sstep a b) : ICTAC_Sstep (send_cfg a) (send_cfg b).
Proof.
  induction h; unfold send_cfg in *; cbn [Datatypes.fst Datatypes.snd send_stmt send_b] in *;
    try rewrite <- send_asgn; try rewrite <- send_Bapply; constructor; assumption.
Qed.
Lemma read_step a b (h : ICTAC_Sstep a b) : BoxP (Sstep (read_cfg a) (read_cfg b)).
Proof.
  induction h; unfold read_cfg in *; cbn [read_stmt read_b] in *; constructor;
    try rewrite read_asgn; try rewrite read_Bapply; constructor; apply unbox; assumption.
Qed.
Theorem Sstep_correspondence a b : Sstep a b <-> Holds (ICTAC_Sstep (send_cfg a) (send_cfg b)).
Proof.
  split; [intro h; constructor; now apply send_step |].
  intros [e]. pose proof (read_step _ _ e) as k.
  rewrite !read_send_cfg in k. exact (unbox _ k).
Qed.

Lemma send_multi a b (h : multi_Sstep a b) : ICTAC_multi_Sstep (send_cfg a) (send_cfg b).
Proof.
  induction h.
  - constructor.
  - eapply ICTAC_clos_refl_trans_n1_tail; [apply send_step; eassumption | assumption].
Qed.

Lemma read_multi a b (h : ICTAC_multi_Sstep a b) :
    BoxP (multi_Sstep (read_cfg a) (read_cfg b)).
Proof.
  induction h.
  - constructor; constructor.
  - constructor. econstructor 2.
    + apply unbox. apply read_step. eassumption.
    + apply unbox; assumption.
Qed.

Theorem multi_correspondence a b :
  multi_Sstep a b <-> Holds (ICTAC_multi_Sstep (send_cfg a) (send_cfg b)).
Proof.
  split; [intro h; constructor; now apply send_multi |].
  intros [e]. pose proof (read_multi _ _ e) as k.
  rewrite !read_send_cfg in k. exact (unbox _ k).
Qed.

Print Assumptions Sstep_correspondence.
Print Assumptions multi_correspondence.
Lemma condition_equal a b :
  Holds (Lean.eq (ICTAC_denot__B (send_b a)) (ICTAC_denot__B (send_b b))) <->
  denot__B a = denot__B b.
Proof.
  rewrite holds_eq. split.
  - intro e. apply Extensionality_Ensembles. split; intros v h;
      unfold In, denot__B in *.
    + apply send_condition. rewrite <- e. now apply send_condition.
    + apply send_condition. rewrite e. now apply send_condition.
  - intro e. extensionality x. rewrite <- (send_read_val x).
    apply imported_eq. apply propext. assert (k : Holds (ICTAC_denot__B (send_b a) (send_val (read_val x))) <->
      Holds (ICTAC_denot__B (send_b b) (send_val (read_val x)))).
    { rewrite !send_condition. change (denot__B a (read_val x) <-> denot__B b (read_val x)). now rewrite e. }
    destruct (proj2 (holds_iff _ _) k). assumption.
Qed.

Lemma exists_b (f : ICTAC_Bexpr -> SProp) :
  Holds (Port.Exists _ f) <-> exists b, Holds (f (send_b b)).
Proof.
  rewrite holds_exists. split.
  - intros [x i]. exists (read_b x). now rewrite send_read_b.
  - intros [x i]. now exists (send_b x).
Qed.
Lemma holds_imp (P Q : SProp) : Holds (P -> Q) <-> (Holds P -> Holds Q).
Proof. split.
  - intros [h] [i]. constructor. now apply h.
  - intro h. constructor. intro i. destruct (h (witness _ i)). assumption.
Qed.
Lemma holds_false : Holds Port.False <-> Logic.False.
Proof. split; [intros [h]; apply unbox; destruct h|contradiction]. Qed.
Lemma holds_forall {X : Type} (P : X -> SProp) : Holds (forall x, P x) <-> forall x, Holds (P x).
Proof. split; [intros [h] x; constructor; apply h|intro h; constructor; intro x; destruct (h x); assumption]. Qed.
Lemma holds_or P Q : Holds (Lean.Or P Q) <-> Holds P \/ Holds Q.
Proof.
  split.
  - intros [h]. apply unbox. destruct h; constructor; [left|right]; constructor; assumption.
  - intros [[h]| [h]]; constructor; [left|right]; exact h.
Qed.
Lemma eq_via {A B : Type} (f : A -> B) (g : B -> A) (h : forall x, g (f x) = x) x y :
  f x = f y <-> x = y.
Proof. split; [intro i; apply (f_equal g) in i; now rewrite !h in i|congruence]. Qed.
Lemma ex_iff_morphism {A : Type} (P Q : A -> Prop) (h : forall x, P x <-> Q x) :
  (exists x, P x) <-> (exists x, Q x).
Proof. split; intros [x i]; exists x; now apply h. Qed.

Definition send_F (f : Valuation -> Valuation) := fun v => send_val (f (read_val v)).
Definition read_F (f : ICTAC_Valuation -> ICTAC_Valuation) := fun v => read_val (f (send_val v)).
Definition send_set (A : Ensemble Valuation) := fun v => BoxP (A (read_val v)).
Definition read_set (A : ICTAC_Ensemble ICTAC_Valuation) := fun v => Holds (A (send_val v)).
Lemma holds_box P : Holds (BoxP P) <-> P.
Proof. split; [intros [h]; now apply unbox|intro h; constructor; now constructor]. Qed.
Lemma pred_ext (f g : ICTAC_Ensemble ICTAC_Valuation)
    (h : forall x, Holds (f (send_val x)) <-> Holds (g (send_val x))) : f = g.
Proof.
  extensionality x. rewrite <- (send_read_val x).
  apply imported_eq. apply propext. destruct (proj2 (holds_iff _ _) (h (read_val x))). assumption.
Qed.
Lemma send_read_F f : send_F (read_F f) = f.
Proof. extensionality x. unfold send_F,read_F. now rewrite !send_read_val. Qed.
Lemma read_send_F f : read_F (send_F f) = f.
Proof. extensionality x. unfold send_F,read_F. now rewrite !read_send_val. Qed.
Lemma send_read_set A : send_set (read_set A) = A.
Proof. apply pred_ext. intro x. unfold send_set,read_set. now rewrite holds_box,read_send_val. Qed.
Lemma read_send_set A : read_set (send_set A) = A.
Proof. apply Extensionality_Ensembles. split; intros x h; unfold In,read_set,send_set in *;
  rewrite ?holds_box, ?read_send_val in *; assumption. Qed.
Lemma exists_via {X Y : Type} (f : X -> Y) (g : Y -> X) (h : forall y, f (g y) = y) (P : Y -> SProp) :
  Holds (Port.Exists Y P) <-> exists x, Holds (P (f x)).
Proof.
  rewrite holds_exists. split; intros [x i]; [exists (g x); now rewrite h|now exists (f x)].
Qed.

Definition pairL := Prod_mk_inst3 (ICTAC_Valuation -> ICTAC_Valuation) (ICTAC_Ensemble ICTAC_Valuation).
Definition related (a : Ensemble Branch) (b : ICTAC_Ensemble ICTAC_Branch) :=
  forall f A, Holds (b (pairL (send_F f) (send_set A))) <-> a (f,A).
Lemma full_transport : ICTAC_Full_set ICTAC_Valuation = send_set (Full_set _).
Proof.
  apply pred_ext. intro x. unfold send_set. rewrite holds_box.
  split; intro; constructor; constructor.
Qed.
Lemma guard_transport b : ICTAC_denot__B (send_b b) = send_set (denot__B b).
Proof. apply pred_ext. intro v. unfold send_set. rewrite holds_box,read_send_val. apply send_condition. Qed.
Lemma complement_transport A :
  ICTAC_Complement _ (send_set A) = send_set (Complement _ A).
Proof.
  apply pred_ext. intro v. unfold send_set, ICTAC_Complement.
  change (Holds (BoxP (A (read_val (send_val v))) -> Port.False) <-> Holds (BoxP (Complement _ A (read_val (send_val v))))).
  rewrite holds_imp,holds_false,!holds_box. reflexivity.
Qed.
Lemma intersect_transport A B :
  ICTAC_Intersection _ (send_set A) (send_set B) = send_set (Intersection _ A B).
Proof.
  apply pred_ext. intro v. unfold send_set, ICTAC_Intersection. rewrite holds_and,!holds_box.
  split; [intros [i j]; constructor; assumption |intro h; inversion h; auto].
Qed.
Lemma inverse_transport f A :
  ICTAC_inverse_image _ (send_F f) (send_set A) = send_set (inverse_image f A).
Proof. extensionality x. unfold ICTAC_inverse_image,send_F,send_set,inverse_image.
  now rewrite read_send_val. Qed.
Lemma compose_transport f g :
  (fun v => send_F f (send_F g v)) = send_F (fun v => f (g v)).
Proof. extensionality x. unfold send_F. now rewrite read_send_val. Qed.
Lemma identity_transport : (fun v : ICTAC_Valuation => v) = send_F (fun v => v).
Proof. extensionality x. unfold send_F. now rewrite send_read_val. Qed.
Lemma assign_transport x e :
  (fun v => ICTAC_update _ _ ICTAC_string_eqb v (send_string x) (ICTAC_Aeval v (send_a e))) =
  send_F (fun v => update v x (Aeval v e)).
Proof.
  extensionality v. rewrite <- (send_read_val v),send_Aeval. unfold send_F. rewrite read_send_val.
  exact (send_update send_nat _ _ _).
Qed.
Lemma singleton_transport f A :
  related (Singleton _ (f,A)) (ICTAC_Singleton _ (pairL (send_F f) (send_set A))).
Proof.
  intros g B. unfold ICTAC_Singleton. rewrite holds_eq. split.
  - unfold pairL. intro h. injection h as i j.
    apply (eq_via _ _ read_send_F) in i. apply (eq_via _ _ read_send_set) in j. subst. constructor.
  - intro h. inversion h. reflexivity.
Qed.


Tactic Notation "viaF" ident(f) := rewrite (exists_via _ _ send_read_F); apply ex_iff_morphism; intro f.
Tactic Notation "viaSet" ident(b) := rewrite (exists_via _ _ send_read_set); apply ex_iff_morphism; intro b.
Lemma sequence_transport p q (i : related (denot__S p) (ICTAC_denot__S (send_stmt p)))
  (j : related (denot__S q) (ICTAC_denot__S (send_stmt q))) :
  related (denot__S (SSeq p q)) (ICTAC_denot__S (send_stmt (SSeq p q))).
Proof.
  intros f A.
  change (Holds (Port.Exists _ (fun u => Port.Exists _ (fun v =>
    Port.Exists _ (fun U => Port.Exists _ (fun V =>
      Lean.And (ICTAC_denot__S (send_stmt p) (pairL u U))
        (Lean.And (ICTAC_denot__S (send_stmt q) (pairL v V))
          (Lean.And (Lean.eq (send_F f) (fun x => v (u x)))
            (Lean.eq (send_set A) (ICTAC_Intersection _ U (ICTAC_inverse_image _ u V))))))))))
    <-> denot__S (SSeq p q) (f,A)).
  viaF g. viaF h. viaSet B. viaSet C.
  rewrite !holds_and, (i g B), (j h C), !holds_eq, compose_transport,inverse_transport,intersect_transport,
    (eq_via _ _ read_send_F), (eq_via _ _ read_send_set). reflexivity.
Qed.

Lemma or_iff_compat_local (a b c d : Prop) : (a <-> b) -> (c <-> d) -> (a \/ c <-> b \/ d).
Proof. intros i j. now rewrite i,j. Qed.
Lemma test_transport p q b (i : related (denot__S p) (ICTAC_denot__S (send_stmt p)))
  (j : related (denot__S q) (ICTAC_denot__S (send_stmt q))) :
  related (denot__S (SIf b p q)) (ICTAC_denot__S (send_stmt (SIf b p q))).
Proof.
  intros f A.
  change (Holds (Lean.Or
   (Port.Exists _ (fun g => Port.Exists _ (fun B =>
    Lean.And (ICTAC_denot__S (send_stmt p) (pairL g B))
     (Lean.And (Lean.eq (send_F f) g) (Lean.eq (send_set A) (ICTAC_Intersection _ B (ICTAC_denot__B (send_b b))))))))
   (Port.Exists _ (fun g => Port.Exists _ (fun B =>
    Lean.And (ICTAC_denot__S (send_stmt q) (pairL g B))
     (Lean.And (Lean.eq (send_F f) g) (Lean.eq (send_set A) (ICTAC_Intersection _ B (ICTAC_Complement _ (ICTAC_denot__B (send_b b))))))))))
    <-> denot__S (SIf b p q) (f,A)).
  rewrite holds_or, guard_transport,complement_transport.
  apply or_iff_compat_local; viaF g; viaSet B;
    rewrite !holds_and, ?(i g B), ?(j g B), !holds_eq, intersect_transport,
    (eq_via _ _ read_send_F), (eq_via _ _ read_send_set); reflexivity.
Qed.

Lemma helper_transport p b a c
  (i : related (denot__S p) (ICTAC_denot__S (send_stmt p))) (j : related a c) :
  related (loop_helper (denot__S p) b p a)
    (ICTAC_loop_helper (ICTAC_denot__S (send_stmt p)) (send_b b) (send_stmt p) c).
Proof.
  intros f A. unfold ICTAC_loop_helper,loop_helper.
  viaF g. viaSet B. viaF h. viaSet C. cbn [Datatypes.fst Datatypes.snd].
  rewrite !holds_and, (j g B), (i h C), !holds_eq, compose_transport,guard_transport,
    inverse_transport,!intersect_transport. rewrite <- (eq_via _ _ read_send_F f (fun v => g (h v))), <- (eq_via _ _ read_send_set A (Intersection _ (denot__B b) (Intersection _ C (inverse_image h B)))). reflexivity.
Qed.
Lemma iter_transport p b (i : related (denot__S p) (ICTAC_denot__S (send_stmt p))) n :
  related (n_fold n (loop_helper (denot__S p) b p) (Singleton _ (fun v => v, Complement _ (denot__B b))))
    (ICTAC_n_fold _ (send_nat n) (ICTAC_loop_helper (ICTAC_denot__S (send_stmt p)) (send_b b) (send_stmt p))
      (ICTAC_Singleton _ (pairL (fun v => v) (ICTAC_Complement _ (ICTAC_denot__B (send_b b)))))).
Proof.
  induction n.
  - rewrite guard_transport, complement_transport,identity_transport. exact (singleton_transport _ _).
  - exact (helper_transport _ _ _ _ i IHn).
Qed.

Lemma union_transport (a : nat -> Ensemble Branch) (c : Lean.Nat -> ICTAC_Ensemble ICTAC_Branch)
   (i : forall n, related (a n) (c (send_nat n))) :
   related (Union_Fam a) (ICTAC_Union_Fam _ _ c).
Proof.
  intros f A. split.
  - intros [h]. apply unbox. remember (pairL (send_F f) (send_set A)) as x eqn:e in h.
    destruct h as [n y k]. subst y. constructor. refine (@Fam_intro _ _ _ (read_nat n) _ _).
    apply (i _ f A). rewrite send_read_nat. now constructor.
  - intro h. inversion h; subst. constructor. eapply ICTAC_Union_Fam_Fam_intro.
    match goal with H : In _ (a ?n) _ |- _ => destruct (proj2 (i n f A) H); eassumption end.
Qed.
Theorem all_branches p : related (denot__S p) (ICTAC_denot__S (send_stmt p)).
Proof.
  induction p as [ |x e|p i q j|b p i q j|b p i].
  - change (related (Singleton _ (fun v => v, Full_set _))
      (ICTAC_Singleton _ (pairL (fun v => v) (ICTAC_Full_set _)))).
    rewrite identity_transport,full_transport. apply singleton_transport.
  - change (related (Singleton _ (fun v => update v x (Aeval v e), Full_set _))
      (ICTAC_Singleton _ (pairL (fun v => ICTAC_update _ _ ICTAC_string_eqb v (send_string x)
        (ICTAC_Aeval v (send_a e))) (ICTAC_Full_set _)))).
    rewrite assign_transport,full_transport. apply singleton_transport.
  - exact (sequence_transport _ _ i j).
  - exact (test_transport _ _ _ i j).
  - apply union_transport. intro n. exact (iter_transport p b i n).
Qed.
Print Assumptions all_branches.
Definition finished p s a := multi_Sstep (p,id_sub,BTrue) (SSkip,s,a).
Definition finishedL p s a := ICTAC_multi_Sstep
  (Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ (send_stmt p) ICTAC_id_sub) ICTAC_Bexpr_BTrue)
  (Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ ICTAC_While_Stmt_SSkip s) a).
Lemma finished_iff p s a : Holds (finishedL p (send_sub s) (send_b a)) <-> finished p s a.
Proof. unfold finishedL,finished. rewrite <- send_id. symmetry. apply multi_correspondence. Qed.
Theorem direct_correctness p s a v :
  (finished p s a -> Beval v a = true -> denot_fun p v = Some (denot_sub s v)) <->
  Holds (finishedL p (send_sub s) (send_b a) -> ICTAC_denot__B (send_b a) (send_val v) ->
    Lean.eq (ICTAC_denot_fun (send_stmt p) (send_val v))
      (Option_some_inst1 _ (ICTAC_denot_sub (send_sub s) (send_val v)))).
Proof.
  unfold ICTAC_denot_sub. rewrite send_Comp,!holds_imp,finished_iff,send_condition,<- concrete_side. reflexivity.
Qed.
Lemma iff_refl_impl (P Q R : Prop) : (Q <-> R) -> ((P -> Q) <-> (P -> R)).
Proof. intro h. now rewrite h. Qed.
Theorem direct_completeness p v w :
  (denot_fun p v = Some w -> exists s a, finished p s a /\ Beval v a = true) <->
  Holds (Lean.eq (ICTAC_denot_fun (send_stmt p) (send_val v)) (Option_some_inst1 _ (send_val w)) ->
    Port.Exists _ (fun s => Port.Exists _ (fun a => Lean.And (finishedL p s a) (ICTAC_denot__B a (send_val v))))).
Proof.
  rewrite holds_imp,<- concrete_side. apply iff_refl_impl. symmetry.
  rewrite (exists_via _ _ send_read_sub). apply ex_iff_morphism. intro s.
  rewrite exists_b. apply ex_iff_morphism. intro a. now rewrite holds_and,finished_iff,send_condition.
Qed.
Print Assumptions direct_correctness.
Print Assumptions direct_completeness.
Theorem direct_if_trace_step_statement p q t u a :
  (red__S (t,p) (u,q) -> denot__B a = denot__B (acc_pc t id_sub) ->
    exists d, Sstep (p,acc_subst t id_sub,a) (q,acc_subst u id_sub,d) /\ denot__B d = denot__B (acc_pc u id_sub)) <->
  Holds (ICTAC_red__S (send_state (t,p)) (send_state (u,q)) ->
    Lean.eq (ICTAC_denot__B (send_b a)) (ICTAC_denot__B (ICTAC_acc_pc (send_trace t) ICTAC_id_sub)) ->
    Port.Exists _ (fun d => Lean.And (ICTAC_Sstep (send_cfg (p,acc_subst t id_sub,a))
      (Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ (send_stmt q) (ICTAC_acc_subst (send_trace u) ICTAC_id_sub)) d))
      (Lean.eq (ICTAC_denot__B d) (ICTAC_denot__B (ICTAC_acc_pc (send_trace u) ICTAC_id_sub))))).
Proof.
  rewrite !holds_imp,<- step_correspondence,<- send_id,send_pc,condition_equal.
  apply iff_refl_impl. apply iff_refl_impl. symmetry. rewrite exists_b.
  apply ex_iff_morphism. intro d. rewrite holds_and,send_acc,send_pc,condition_equal,
    (Sstep_correspondence (p,acc_subst t id_sub,a) (q,acc_subst u id_sub,d)). reflexivity.
Qed.
Theorem trace_if_direct_step_statement p q t s a r d :
  (Sstep (p,s,a) (q,r,d) -> acc_subst t id_sub = s -> denot__B (acc_pc t id_sub) = denot__B a ->
    exists u, red__S (t,p) (u,q) /\ acc_subst u id_sub = r /\ denot__B (acc_pc u id_sub) = denot__B d) <->
  Holds (ICTAC_Sstep (send_cfg (p,s,a)) (send_cfg (q,r,d)) ->
    Lean.eq (ICTAC_acc_subst (send_trace t) ICTAC_id_sub) (send_sub s) ->
    Lean.eq (ICTAC_denot__B (ICTAC_acc_pc (send_trace t) ICTAC_id_sub)) (ICTAC_denot__B (send_b a)) ->
    Port.Exists _ (fun u => Lean.And (ICTAC_red__S (send_state (t,p)) (Prod_mk_inst3 _ _ u (send_stmt q)))
      (Lean.And (Lean.eq (ICTAC_acc_subst u ICTAC_id_sub) (send_sub r))
      (Lean.eq (ICTAC_denot__B (ICTAC_acc_pc u ICTAC_id_sub)) (ICTAC_denot__B (send_b d)))))).
Proof.
  rewrite !holds_imp,<- Sstep_correspondence,<- send_id,send_acc,send_pc,condition_equal,holds_eq,(eq_via _ _ read_send_sub).
  apply iff_refl_impl. apply iff_refl_impl. apply iff_refl_impl. symmetry.
  rewrite (exists_via _ _ send_read_trace). apply ex_iff_morphism. intro u.
  rewrite !holds_and,send_acc,send_pc,condition_equal,holds_eq,(eq_via _ _ read_send_sub),
    (step_correspondence (t,p) (u,q)). reflexivity.
Qed.
Print Assumptions direct_if_trace_step_statement.
Print Assumptions trace_if_direct_step_statement.

Theorem direct_if_trace_star_statement p q t u a :
  (red_star__S (t,p) (u,q) -> denot__B a = denot__B (acc_pc t id_sub) ->
    exists d, multi_Sstep (p,acc_subst t id_sub,a) (q,acc_subst u id_sub,d) /\ denot__B d = denot__B (acc_pc u id_sub)) <->
  Holds (ICTAC_red_star__S (send_state (t,p)) (send_state (u,q)) ->
    Lean.eq (ICTAC_denot__B (send_b a)) (ICTAC_denot__B (ICTAC_acc_pc (send_trace t) ICTAC_id_sub)) ->
    Port.Exists _ (fun d => Lean.And (ICTAC_multi_Sstep (send_cfg (p,acc_subst t id_sub,a))
      (Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ (send_stmt q) (ICTAC_acc_subst (send_trace u) ICTAC_id_sub)) d))
      (Lean.eq (ICTAC_denot__B d) (ICTAC_denot__B (ICTAC_acc_pc (send_trace u) ICTAC_id_sub))))).
Proof.
  rewrite !holds_imp,<- star_correspondence,<- send_id,send_pc,condition_equal.
  apply iff_refl_impl. apply iff_refl_impl. symmetry. rewrite exists_b.
  apply ex_iff_morphism. intro d. rewrite holds_and,send_acc,send_pc,condition_equal,
    (multi_correspondence (p,acc_subst t id_sub,a) (q,acc_subst u id_sub,d)). reflexivity.
Qed.
Theorem trace_if_direct_star_statement p q t s a r d :
  (multi_Sstep (p,s,a) (q,r,d) -> acc_subst t id_sub = s -> denot__B (acc_pc t id_sub) = denot__B a ->
    exists u, red_star__S (t,p) (u,q) /\ acc_subst u id_sub = r /\ denot__B (acc_pc u id_sub) = denot__B d) <->
  Holds (ICTAC_multi_Sstep (send_cfg (p,s,a)) (send_cfg (q,r,d)) ->
    Lean.eq (ICTAC_acc_subst (send_trace t) ICTAC_id_sub) (send_sub s) ->
    Lean.eq (ICTAC_denot__B (ICTAC_acc_pc (send_trace t) ICTAC_id_sub)) (ICTAC_denot__B (send_b a)) ->
    Port.Exists _ (fun u => Lean.And (ICTAC_red_star__S (send_state (t,p)) (Prod_mk_inst3 _ _ u (send_stmt q)))
      (Lean.And (Lean.eq (ICTAC_acc_subst u ICTAC_id_sub) (send_sub r))
      (Lean.eq (ICTAC_denot__B (ICTAC_acc_pc u ICTAC_id_sub)) (ICTAC_denot__B (send_b d)))))).
Proof.
  rewrite !holds_imp,<- multi_correspondence,<- send_id,send_acc,send_pc,condition_equal,holds_eq,(eq_via _ _ read_send_sub).
  apply iff_refl_impl. apply iff_refl_impl. apply iff_refl_impl. symmetry.
  rewrite (exists_via _ _ send_read_trace). apply ex_iff_morphism. intro u.
  rewrite !holds_and,send_acc,send_pc,condition_equal,holds_eq,(eq_via _ _ read_send_sub),
    (star_correspondence (t,p) (u,q)). reflexivity.
Qed.
Print Assumptions direct_if_trace_star_statement.
Print Assumptions trace_if_direct_star_statement.

Theorem checked_concrete_symbolic_correspondence (p : Stmt) (v : Valuation) (w : Valuation) :
  ltac:(let P := type of (concrete_symbolic_correspondence p v w) in
        let Q := type of (ICTAC_concrete_symbolic_correspondence (send_stmt p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof. exact (theorem1_correspondence p v w). Qed.
Print Assumptions checked_concrete_symbolic_correspondence.

Theorem checked_big_small_correspondence (p : Stmt) :
  ltac:(let P := type of (big_small_correspondence p) in
        let Q := type of (ICTAC_big_small_correspondence (send_stmt p)) in exact (P <-> Holds Q)).
Proof. exact (theorem2_correspondence p). Qed.
Print Assumptions checked_big_small_correspondence.

Theorem checked_direct_if_trace_step (p : Stmt) (q : Stmt) (t : trace__S) (u : trace__S) (a : Bexpr) :
  ltac:(let P := type of (direct_if_trace_step p q t u a) in
        let Q := type of (ICTAC_direct_if_trace_step (send_stmt p) (send_stmt q) (send_trace t) (send_trace u) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  replace (ICTAC_acc_subst (send_trace t) ICTAC_id_sub) with (send_sub (acc_subst t id_sub))
    by (rewrite <- send_id; symmetry; apply send_acc).
  exact (direct_if_trace_step_statement p q t u a). Qed.
Print Assumptions checked_direct_if_trace_step.

Theorem checked_direct_if_trace (p : Stmt) (q : Stmt) (t : trace__S) (u : trace__S) (a : Bexpr) :
  ltac:(let P := type of (direct_if_trace p q t u a) in
        let Q := type of (ICTAC_direct_if_trace (send_stmt p) (send_stmt q) (send_trace t) (send_trace u) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  replace (ICTAC_acc_subst (send_trace t) ICTAC_id_sub) with (send_sub (acc_subst t id_sub))
    by (rewrite <- send_id; symmetry; apply send_acc).
  exact (direct_if_trace_star_statement p q t u a). Qed.
Print Assumptions checked_direct_if_trace.

Theorem checked_trace_if_direct_step (p : Stmt) (q : Stmt) (t : trace__S) (s : sub) (a : Bexpr) (r : sub) (d : Bexpr) :
  ltac:(let P := type of (trace_if_direct_step p q t s a r d) in
        let Q := type of (ICTAC_trace_if_direct_step (send_stmt p) (send_stmt q) (send_trace t) (send_sub s) (send_b a) (send_sub r) (send_b d)) in exact (P <-> Holds Q)).
Proof. exact (trace_if_direct_step_statement p q t s a r d). Qed.
Print Assumptions checked_trace_if_direct_step.

Theorem checked_trace_if_direct (p : Stmt) (q : Stmt) (t : trace__S) (s : sub) (a : Bexpr) (r : sub) (d : Bexpr) :
  ltac:(let P := type of (trace_if_direct p q t s a r d) in
        let Q := type of (ICTAC_trace_if_direct (send_stmt p) (send_stmt q) (send_trace t) (send_sub s) (send_b a) (send_sub r) (send_b d)) in exact (P <-> Holds Q)).
Proof. exact (trace_if_direct_star_statement p q t s a r d). Qed.
Print Assumptions checked_trace_if_direct.

Theorem checked_completeness (p : Stmt) (v : Valuation) (w : Valuation) :
  ltac:(let P := type of (completeness p v w) in
        let Q := type of (ICTAC_completeness (send_stmt p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof. exact (direct_completeness p v w). Qed.
Print Assumptions checked_completeness.

Theorem checked_correctness (p : Stmt) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (correctness p s a) in
        let Q := type of (ICTAC_correctness (send_stmt p) (send_sub s) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp. change ((finished p s a -> forall v, Beval v a = true -> denot_fun p v = Some (denot_sub s v)) <->
    (Holds (finishedL p (send_sub s) (send_b a)) ->
      Holds (forall v, ICTAC_denot__B (send_b a) v ->
        Lean.eq (ICTAC_denot_fun (send_stmt p) v) (Option_some_inst1 _ (ICTAC_denot_sub (send_sub s) v))))).
  rewrite finished_iff,holds_forall. apply iff_refl_impl.
  assert (k : forall v, Holds (ICTAC_denot__B (send_b a) (send_val v) ->
      Lean.eq (ICTAC_denot_fun (send_stmt p) (send_val v)) (Option_some_inst1 _ (ICTAC_denot_sub (send_sub s) (send_val v))))
    <-> (Beval v a = true -> denot_fun p v = Some (denot_sub s v))).
  { intro v. unfold ICTAC_denot_sub. rewrite holds_imp,send_Comp,send_condition,<- concrete_side. reflexivity. }
  split; intros h v; [rewrite <- (send_read_val v); apply k; apply h|apply k; apply h].
Qed.
Print Assumptions checked_correctness.

Lemma partial_iff {X Y : Type} (f : X -> Y) (g : Y -> X) (h : forall y, f (g y) = y) (P : Y -> SProp) :
  Holds (forall y, P y) <-> forall x, Holds (P (f x)).
Proof. rewrite holds_forall. split; [auto|intros k y; rewrite <- (h y); apply k]. Qed.
Lemma forall_iff_local {X : Type} (P Q : X -> Prop) (h : forall x, P x <-> Q x) :
  (forall x, P x) <-> forall x, Q x.
Proof. split; intros i x; apply h; apply i. Qed.
Lemma send_PHI t :
  ICTAC_PHI (send_trace t) = pairL (send_F (Datatypes.fst (PHI t))) (send_set (Datatypes.snd (PHI t))).
Proof.
  unfold ICTAC_PHI,PHI,pairL. cbn [Datatypes.fst Datatypes.snd].
  rewrite <- send_id,send_acc,send_pc,guard_transport. f_equal.
  extensionality v. rewrite <- (send_read_val v). unfold ICTAC_denot_sub,send_F.
  now rewrite send_Comp,read_send_val.
Qed.
Theorem checked_small_to_big (p : Stmt) (t : trace__S) :
  ltac:(let P := type of (small_to_big p t) in
        let Q := type of (ICTAC_small_to_big (send_stmt p) (send_trace t)) in exact (P <-> Holds Q)).
Proof.
  rewrite !holds_imp,<- canonical_correspondence,<- feasible_correspondence,send_PHI,(all_branches p _ _).
  reflexivity.
Qed.
Lemma pair_eq f A g B :
  Holds (Lean.eq (pairL (send_F f) (send_set A)) (pairL (send_F g) (send_set B))) <->
  (f,A) = (g,B).
Proof.
  rewrite holds_eq. unfold pairL. split; intro e; injection e as i j.
  - apply (eq_via _ _ read_send_F) in i. apply (eq_via _ _ read_send_set) in j. now subst.
  - now subst.
Qed.
Theorem checked_big_to_small (p : Stmt) (f : Valuation -> Valuation) (B : Ensemble Valuation) :
  ltac:(let P := type of (big_to_small p f B) in
        let Q := type of (ICTAC_big_to_small (send_stmt p) (send_F f) (send_set B)) in exact (P <-> Holds Q)).
Proof.
  rewrite !holds_imp,(all_branches p f B). apply iff_refl_impl.
  assert (e : Inhabited _ B <-> Holds (ICTAC_Inhabited _ (send_set B))).
  { unfold ICTAC_Inhabited. rewrite (exists_via _ _ send_read_val). unfold send_set.
    split; intros [v h]; exists v; [now rewrite holds_box,read_send_val|now rewrite holds_box,read_send_val in h]. }
  rewrite e. apply iff_refl_impl. symmetry.
  rewrite (exists_via _ _ send_read_trace). apply ex_iff_morphism. intro t.
  rewrite holds_and,<- canonical_correspondence,send_PHI,(pair_eq _ _ f B). reflexivity.
Qed.
Print Assumptions checked_small_to_big.
Print Assumptions checked_big_to_small.

Lemma inhabited_match A :
  Holds (ICTAC_Inhabited _ (send_set A)) <-> Inhabited _ A.
Proof.
  unfold ICTAC_Inhabited. rewrite (exists_via _ _ send_read_val). unfold send_set.
  split; intros [v h]; exists v; [now rewrite holds_box,read_send_val in h|now rewrite holds_box,read_send_val].
Qed.
Lemma impl_match (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> ((P -> R) <-> (Q -> S)).
Proof. intros i j. now rewrite i,j. Qed.
Theorem checked_partial :
  ltac:(let P := type of big_step_is_partial_function in
        let Q := type of ICTAC_big_step_is_partial_function in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp. apply impl_match.
  - symmetry. rewrite (partial_iff _ _ send_read_stmt). apply forall_iff_local. intro p.
    do 2 (rewrite (partial_iff _ _ send_read_F); apply forall_iff_local; intro;
          rewrite (partial_iff _ _ send_read_set); apply forall_iff_local; intro).
    fold pairL. rewrite !holds_imp,!(all_branches p _ _),intersect_transport,inhabited_match,pair_eq. reflexivity.
  - symmetry. rewrite (partial_iff _ _ send_read_stmt). apply forall_iff_local. intro p.
    unfold ICTAC_partial_function,partial_function.
    do 3 (rewrite (partial_iff _ _ send_read_val); apply forall_iff_local; intro).
    rewrite !holds_imp, <- !symbolic_side, holds_eq,(eq_via _ _ read_send_val). reflexivity.
Qed.
Print Assumptions checked_partial.

From BigStepSymbEx Require BigStepExamples.
Lemma send_example : send_stmt BigStepExamples.branch_example = ICTAC_branch_example.
Proof. reflexivity. Qed.
Lemma send_loop_example : send_stmt BigStepExamples.loop_example = ICTAC_loop_example.
Proof. reflexivity. Qed.
Theorem example_branches f A :
  Holds (ICTAC_denot__S ICTAC_branch_example (pairL (send_F f) (send_set A))) <->
  denot__S BigStepExamples.branch_example (f,A).
Proof. rewrite <- send_example. apply all_branches. Qed.
Theorem example_loop f A :
  Holds (ICTAC_denot__S ICTAC_loop_example (pairL (send_F f) (send_set A))) <->
  denot__S BigStepExamples.loop_example (f,A).
Proof. rewrite <- send_loop_example. apply all_branches. Qed.
Print Assumptions example_branches.
Print Assumptions example_loop.

Section MapComparisons.
Context {X A : Type} (e : HasEqb X) (d : ICTAC_HasEqb X).
Lemma generic_update (m : X -> A) x a :
  ICTAC_update X A d m x a = @update X A e m x a.
Proof.
  extensionality y. unfold ICTAC_update, update.
  pose proof (compare_eqb (fun x:X => x) (fun x:X => x) (fun x => Logic.eq_refl x)
    (@eqb X e) (@eqb_spec X e) d x y) as h. rewrite h. destruct (@eqb X e x y); reflexivity.
Qed.
Theorem checked_update_neq (m : X -> A) (x y : X) (a : A) :
  ltac:(let P := type of (@update_neq X A e m x y a) in
        let Q := type of (ICTAC_update_neq X A d m x y a) in exact (P <-> Holds Q)).
Proof.
  change ((x <> y -> @update X A e m x a y = m y) <->
          Holds ((Lean.eq x y -> Port.False) -> Lean.eq (ICTAC_update X A d m x a y) (m y))).
  rewrite !holds_imp,holds_false,!holds_eq,(generic_update m x a). reflexivity.
Qed.
End MapComparisons.
Print Assumptions checked_update_neq.

Theorem checked_lt_not_eqb (n m : nat) :
  ltac:(let P := type of (lt_not_eqb n m) in
        let Q := type of (ICTAC_lt_not_eqb (send_nat n) (send_nat m)) in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp,holds_eq. apply impl_match.
  - split; [intro h; constructor; exact (send_le_proof (S n) m h)|intros [h]].
    pose proof (read_le_proof _ _ h) as k. change (read_nat (send_nat (S n)) <= read_nat (send_nat m)) in k.
    now rewrite !read_send_nat in k.
  - change (Nat.eqb n m = false <-> Nat_beq (send_nat n) (send_nat m) = Bool_false).
    change (Nat.eqb n m = false <-> ICTAC_HasEqb_eqb _ ICTAC_nat_eqb (send_nat n) (send_nat m) = Bool_false).
    rewrite send_nat_eqb. exact (iff_sym (eq_via _ _ read_send_bool _ false)).
Qed.

Print Assumptions checked_lt_not_eqb.
Print Assumptions ICTAC_concrete_symbolic_correspondence.
Print Assumptions ICTAC_big_small_correspondence.
Print Assumptions ICTAC_direct_if_trace.
Print Assumptions ICTAC_trace_if_direct.
Print Assumptions ICTAC_correctness.
Print Assumptions ICTAC_completeness.

Lemma empty_transport {X A : Type} (a : A) : ICTAC_empty_map X A a = @empty_map X A a.
Proof. reflexivity. Qed.
Lemma iterate_transport {X : Type} (f : X -> X) n x :
  ICTAC_n_fold X (send_nat n) f x = n_fold n f x.
Proof. induction n; [reflexivity|exact (f_equal f IHn)]. Qed.
Lemma lift_transport {X Y : Type} (f : X -> Y) x :
  ICTAC_option_lift X Y f x = send_option (fun y => y) (option_lift f x).
Proof. reflexivity. Qed.
Lemma compose_option_transport {X Y Z : Type} (f : X -> option Y) (g : Y -> option Z) x :
  ICTAC_option_compose X Y Z (fun y => send_option (fun z => z) (f y))
     (fun z => send_option (fun u => u) (g z)) x =
    send_option (fun z => z) (option_compose f g x).
Proof. unfold ICTAC_option_compose,option_compose. destruct (f x); reflexivity. Qed.

Lemma lessdef_transport {X : Type} (a b : option X) :
  lessdef a b <-> Holds (ICTAC_lessdef X (send_option (fun x => x) a) (send_option (fun x => x) b)).
Proof.
  split; [intro h; destruct h; constructor; constructor| ].
  intros [h]. apply unbox. destruct a as [x| ]; [ |constructor; constructor].
  destruct b as [y| ]; cbn [send_option] in h; inversion h; subst; constructor; constructor.
Qed.
Lemma apply_transport {X Y : Type} (f : option (X -> Y)) x :
  ICTAC_option_apply X Y (send_option (fun g => g) f) x =
    send_option (fun y => y) (BigStepExamples.option_apply f x).
Proof. destruct f; reflexivity. Qed.
Lemma loop_trace_transport b m ts :
  ICTAC_build_loop_trace (send_b b) (send_nat m) (fun n => send_trace (ts (read_nat n))) =
    send_trace (build_loop_trace b m ts).
Proof.
  induction m; [reflexivity| ].
  change (append (send_trace [Cond b]) (append (send_trace (ts (read_nat (send_nat m))))
    (ICTAC_build_loop_trace (send_b b) (send_nat m) (fun n => send_trace (ts (read_nat n))))) =
    send_trace ([Cond b] ++ ts m ++ build_loop_trace b m ts)).
  now rewrite IHm,read_send_nat,!send_append.
Qed.
Print Assumptions loop_trace_transport.
