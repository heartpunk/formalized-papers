From Stdlib Require Import Strings.Ascii Strings.String.
From BigStepSymbEx Require Import Expr Syntax Maps.
From LeanImport Require Lean.
Require Import Port.
Import Maps Trace NonDet.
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
  rewrite nat_ascii_embedding; [apply send_read_nat | ].
  exact (read_le_proof (Lean.Nat_succ n) (send_nat 256) (Lean.isLt _ (toFin _ (toBitVec u)))).
Qed.

Fixpoint send_string (x : string) : TCS_string :=
  match x with
  | EmptyString => List_nil_inst1 UInt8
  | String a s => List_cons_inst1 UInt8 (send_byte a) (send_string s)
  end.
Fixpoint read_string (x : TCS_string) : string :=
  match x with
  | List_nil_inst1 _ => EmptyString
  | List_cons_inst1 _ a s => String (read_byte a) (read_string s)
  end.
Lemma read_send_string x : read_string (send_string x) = x.
Proof. induction x; cbn [send_string read_string]; f_equal; auto using read_send_byte. Qed.
Lemma send_read_string x : send_string (read_string x) = x.
Proof. induction x; cbn [send_string read_string]; f_equal; auto using send_read_byte. Qed.
Fixpoint send_a (x : Aexpr) : TCS_Aexpr :=
  match x with
  | AConst v0 => TCS_Aexpr_AConst (send_nat v0)
  | AVar v0 => TCS_Aexpr_AVar (send_string v0)
  | APlus v0 v1 => TCS_Aexpr_APlus (send_a v0) (send_a v1)
  end.
Fixpoint read_a (x : TCS_Aexpr) : Aexpr :=
  match x with
  | TCS_Aexpr_AConst v0 => AConst (read_nat v0)
  | TCS_Aexpr_AVar v0 => AVar (read_string v0)
  | TCS_Aexpr_APlus v0 v1 => APlus (read_a v0) (read_a v1)
  end.
Lemma read_send_a (x : Aexpr) : read_a (send_a x) = x.
Proof. induction x; cbn [send_a read_a]; f_equal; auto using read_send_nat, read_send_string. Qed.
Lemma send_read_a (x : TCS_Aexpr) : send_a (read_a x) = x.
Proof. induction x; cbn [send_a read_a]; f_equal; auto using send_read_nat, send_read_string. Qed.

Fixpoint send_b (x : Bexpr) : TCS_Bexpr :=
  match x with
  | BTrue => TCS_Bexpr_BTrue
  | BFalse => TCS_Bexpr_BFalse
  | BNot v0 => TCS_Bexpr_BNot (send_b v0)
  | BAnd v0 v1 => TCS_Bexpr_BAnd (send_b v0) (send_b v1)
  | BImpl v0 v1 => TCS_Bexpr_BImpl (send_b v0) (send_b v1)
  | BLeq v0 v1 => TCS_Bexpr_BLeq (send_a v0) (send_a v1)
  end.
Fixpoint read_b (x : TCS_Bexpr) : Bexpr :=
  match x with
  | TCS_Bexpr_BTrue => BTrue
  | TCS_Bexpr_BFalse => BFalse
  | TCS_Bexpr_BNot v0 => BNot (read_b v0)
  | TCS_Bexpr_BAnd v0 v1 => BAnd (read_b v0) (read_b v1)
  | TCS_Bexpr_BImpl v0 v1 => BImpl (read_b v0) (read_b v1)
  | TCS_Bexpr_BLeq v0 v1 => BLeq (read_a v0) (read_a v1)
  end.
Lemma read_send_b (x : Bexpr) : read_b (send_b x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_a. Qed.
Lemma send_read_b (x : TCS_Bexpr) : send_b (read_b x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_a. Qed.

Fixpoint send_stmt (x : Stmt) : TCS_Stmt :=
  match x with
  | Skip => TCS_Stmt_Skip
  | Asgn v0 v1 => TCS_Stmt_Asgn (send_string v0) (send_a v1)
  | Seq v0 v1 => TCS_Stmt_Seq (send_stmt v0) (send_stmt v1)
  | If v0 v1 v2 => TCS_Stmt_If (send_b v0) (send_stmt v1) (send_stmt v2)
  | While v0 v1 => TCS_Stmt_While (send_b v0) (send_stmt v1)
  end.
Fixpoint read_stmt (x : TCS_Stmt) : Stmt :=
  match x with
  | TCS_Stmt_Skip => Skip
  | TCS_Stmt_Asgn v0 v1 => Asgn (read_string v0) (read_a v1)
  | TCS_Stmt_Seq v0 v1 => Seq (read_stmt v0) (read_stmt v1)
  | TCS_Stmt_If v0 v1 v2 => If (read_b v0) (read_stmt v1) (read_stmt v2)
  | TCS_Stmt_While v0 v1 => While (read_b v0) (read_stmt v1)
  end.
Lemma read_send_stmt (x : Stmt) : read_stmt (send_stmt x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_string, read_send_a, read_send_b. Qed.
Lemma send_read_stmt (x : TCS_Stmt) : send_stmt (read_stmt x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_string, send_read_a, send_read_b. Qed.

Fixpoint send_trace (x : Trc) : TCS_Trace_Trc :=
  match x with
  | TSkip => TCS_Trace_Trc_TSkip
  | TAsgn v0 v1 => TCS_Trace_Trc_TAsgn (send_string v0) (send_a v1)
  | TAsrt v0 => TCS_Trace_Trc_TAsrt (send_b v0)
  | TSeq v0 v1 => TCS_Trace_Trc_TSeq (send_trace v0) (send_trace v1)
  end.
Fixpoint read_trace (x : TCS_Trace_Trc) : Trc :=
  match x with
  | TCS_Trace_Trc_TSkip => TSkip
  | TCS_Trace_Trc_TAsgn v0 v1 => TAsgn (read_string v0) (read_a v1)
  | TCS_Trace_Trc_TAsrt v0 => TAsrt (read_b v0)
  | TCS_Trace_Trc_TSeq v0 v1 => TSeq (read_trace v0) (read_trace v1)
  end.
Lemma read_send_trace (x : Trc) : read_trace (send_trace x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_string, read_send_a, read_send_b. Qed.
Lemma send_read_trace (x : TCS_Trace_Trc) : send_trace (read_trace x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_string, send_read_a, send_read_b. Qed.

Fixpoint send_prog (x : Prg) : TCS_NonDet_Prg :=
  match x with
  | PSkip => TCS_NonDet_Prg_PSkip
  | PAsgn v0 v1 => TCS_NonDet_Prg_PAsgn (send_string v0) (send_a v1)
  | PAsrt v0 => TCS_NonDet_Prg_PAsrt (send_b v0)
  | PSeq v0 v1 => TCS_NonDet_Prg_PSeq (send_prog v0) (send_prog v1)
  | PChoice v0 v1 => TCS_NonDet_Prg_PChoice (send_prog v0) (send_prog v1)
  | PStar v0 => TCS_NonDet_Prg_PStar (send_prog v0)
  end.
Fixpoint read_prog (x : TCS_NonDet_Prg) : Prg :=
  match x with
  | TCS_NonDet_Prg_PSkip => PSkip
  | TCS_NonDet_Prg_PAsgn v0 v1 => PAsgn (read_string v0) (read_a v1)
  | TCS_NonDet_Prg_PAsrt v0 => PAsrt (read_b v0)
  | TCS_NonDet_Prg_PSeq v0 v1 => PSeq (read_prog v0) (read_prog v1)
  | TCS_NonDet_Prg_PChoice v0 v1 => PChoice (read_prog v0) (read_prog v1)
  | TCS_NonDet_Prg_PStar v0 => PStar (read_prog v0)
  end.
Lemma read_send_prog (x : Prg) : read_prog (send_prog x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_string, read_send_a, read_send_b. Qed.
Lemma send_read_prog (x : TCS_NonDet_Prg) : send_prog (read_prog x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_string, send_read_a, send_read_b. Qed.

Theorem encoding s : send_prog (encode s) = TCS_encode (send_stmt s).
Proof. induction s; cbn [encode send_prog send_stmt send_b]; rewrite ?IHs,?IHs1,?IHs2; reflexivity. Qed.
Lemma send_impl a b : Bool_or (Bool_not (send_bool a)) (send_bool b) = send_bool (implb a b).
Proof. destruct a,b; reflexivity. Qed.
From Stdlib Require Import Logic.FunctionalExtensionality.
Definition send_sub (s : sub) : TCS_sub := fun x => send_a (s (read_string x)).
Definition send_val (v : Valuation) : TCS_Valuation := fun x => send_nat (v (read_string x)).
Definition read_sub (s : TCS_sub) : sub := fun x => read_a (s (send_string x)).
Definition read_val (v : TCS_Valuation) : Valuation := fun x => read_nat (v (send_string x)).
Lemma read_send_sub s : read_sub (send_sub s) = s.
Proof. extensionality x. unfold read_sub, send_sub. now rewrite read_send_string, read_send_a. Qed.
Lemma send_read_sub s : send_sub (read_sub s) = s.
Proof. extensionality x. unfold read_sub, send_sub. now rewrite send_read_string, send_read_a. Qed.
Lemma read_send_val v : read_val (send_val v) = v.
Proof. extensionality x. unfold read_val, send_val. now rewrite read_send_string, read_send_nat. Qed.
Lemma send_read_val v : send_val (read_val v) = v.
Proof. extensionality x. unfold read_val, send_val. now rewrite send_read_string, send_read_nat. Qed.

Lemma send_id : send_sub id_sub = TCS_id_sub.
Proof. extensionality x. change (TCS_Aexpr_AVar (send_string (read_string x)) = TCS_Aexpr_AVar x).
  now rewrite send_read_string. Qed.

Lemma send_plus a b : Nat_add (send_nat a) (send_nat b) = send_nat (a+b).
Proof.
  induction b.
  - rewrite PeanoNat.Nat.add_0_r. reflexivity.
  - rewrite PeanoNat.Nat.add_succ_r. exact (f_equal Lean.Nat_succ IHb).
Qed.
Lemma send_le a b : Nat_ble (send_nat a) (send_nat b) = send_bool (Nat.leb a b).
Proof. revert b. induction a; intros [ |b]; try reflexivity. exact (IHa b). Qed.
Lemma send_and a b : Bool_and (send_bool a) (send_bool b) = send_bool (andb a b).
Proof. destruct a, b; reflexivity. Qed.
Lemma send_not a : Bool_not (send_bool a) = send_bool (negb a).
Proof. destruct a; reflexivity. Qed.

Theorem send_Aapply s e : TCS_Aapply (send_sub s) (send_a e) = send_a (Aapply s e).
Proof.
  induction e as [n|x|a i b j].
  - reflexivity.
  - change (send_a (s (read_string (send_string x))) = send_a (s x)).
    now rewrite read_send_string.
  - exact (f_equal2 TCS_Aexpr_APlus i j).
Qed.
Theorem send_Bapply s b : TCS_Bapply (send_sub s) (send_b b) = send_b (Bapply s b).
Proof.
  induction b as [ | |b i|a i b j|a i b j|a b]; try reflexivity.
  - exact (f_equal TCS_Bexpr_BNot i).
  - exact (f_equal2 TCS_Bexpr_BAnd i j).
  - exact (f_equal2 TCS_Bexpr_BImpl i j).
  - exact (f_equal2 TCS_Bexpr_BLeq (send_Aapply s a) (send_Aapply s b)).
Qed.
Theorem send_Aeval v e : TCS_Aeval (send_val v) (send_a e) = send_nat (Aeval v e).
Proof.
  induction e as [n|x|a i b j].
  - reflexivity.
  - change (send_nat (v (read_string (send_string x))) = send_nat (v x)).
    now rewrite read_send_string.
  - exact (Logic.eq_trans (f_equal2 Nat_add i j) (send_plus _ _)).
Qed.
Theorem send_Beval v b : TCS_Beval (send_val v) (send_b b) = send_bool (Beval v b).
Proof.
  induction b as [ | |b i|a i b j|a i b j|a b]; try reflexivity.
  - exact (Logic.eq_trans (f_equal Bool_not i) (send_not _)).
  - exact (Logic.eq_trans (f_equal2 Bool_and i j) (send_and _ _)).
  - exact (Logic.eq_trans (f_equal2 Bool_or (f_equal Bool_not i) j) (send_impl _ _)).
  - exact (Logic.eq_trans (f_equal2 Nat_ble (send_Aeval v a) (send_Aeval v b)) (send_le _ _)).
Qed.
Theorem send_Comp v s : TCS_Comp (send_val v) (send_sub s) = send_val (Comp v s).
Proof. extensionality x. exact (send_Aeval v (s (read_string x))). Qed.
Print Assumptions send_Aapply.
Print Assumptions send_Bapply.
Print Assumptions send_Aeval.
Print Assumptions send_Beval.
Print Assumptions send_Comp.
Lemma compare_eqb {X Y : Type} (f : X -> Y) (g : Y -> X) (inv : forall x, g (f x) = x)
    (eq : X -> X -> bool) (spec : forall x y, Bool.reflect (x = y) (eq x y))
    (d : TCS_HasEqb Y) (x y : X) :
    TCS_HasEqb_eqb Y d (f x) (f y) = send_bool (eq x y).
Proof.
  destruct d as [op law]. change (op (f x) (f y) = send_bool (eq x y)).
  specialize (law (f x) (f y)).
  destruct (spec x y) as [e|ne].
  - subst. destruct (op (f y) (f y)); [ | reflexivity].
    destruct (law (Lean.eq_refl _)).
  - destruct (op (f x) (f y)); [reflexivity | ].
    exfalso. apply ne. rewrite <- (inv x), <- (inv y).
    exact (f_equal g (imported_eq _ _ law)).
Qed.

Lemma send_nat_eqb n m :
    TCS_HasEqb_eqb Lean.Nat TCS_nat_eqb (send_nat n) (send_nat m) = send_bool (Nat.eqb n m).
Proof. exact (compare_eqb send_nat read_nat read_send_nat Nat.eqb PeanoNat.Nat.eqb_spec TCS_nat_eqb n m). Qed.
Lemma send_string_eq x y :
    TCS_HasEqb_eqb TCS_string TCS_string_eqb (send_string x) (send_string y) =
    send_bool (String.eqb x y).
Proof. exact (compare_eqb send_string read_string read_send_string String.eqb String.eqb_spec TCS_string_eqb x y). Qed.
Lemma send_update {A B : Type} (f : A -> B) (m : string -> A) x e :
  TCS_update TCS_string B TCS_string_eqb (fun k => f (m (read_string k)))
    (send_string x) (f e) = (fun k => f (update m x e (read_string k))).
Proof.
  extensionality k. rewrite <- (send_read_string k).
  unfold TCS_update, update. rewrite send_string_eq, read_send_string.
  change (cond B (send_bool (String.eqb x (read_string k))) (f e) (f (m (read_string k))) =
          f (if String.eqb x (read_string k) then e else m (read_string k))).
  destruct (String.eqb x (read_string k)); reflexivity.
Qed.
Print Assumptions send_nat_eqb.
Print Assumptions send_string_eq.
Print Assumptions send_update.

From BigStepSymbEx Require Import Utils Traces Programs Deterministic Operational.
From Stdlib Require Import Arith.PeanoNat.

Definition send_option {A B : Type} (f : A -> B) (x : option A) : Option_inst1 B :=
  match x with None => Option_none_inst1 B | Some a => Option_some_inst1 B (f a) end.

Theorem send_bind {A B C D : Type} (f : A -> C) (g : B -> D)
  (x : option A) (k : A -> option B) (h : C -> Option_inst1 D)
  (hk : forall a, h (f a) = send_option g (k a)) :
  TCS_option_bind C D (send_option f x) h = send_option g (option_bind x k).
Proof. destruct x; [apply hk | reflexivity]. Qed.

Definition compatible (f : Valuation -> option Valuation)
  (g : TCS_Valuation -> Option_inst1 TCS_Valuation) :=
  forall v, g (send_val v) = send_option send_val (f v).
Inductive Holds (P : SProp) : Prop := witness : P -> Holds P.

Lemma some_value (o : option Valuation) (w : Valuation) :
  o = Some w <-> send_option send_val o = Option_some_inst1 _ (send_val w).
Proof.
  split; [intros ->; reflexivity | ].
  destruct o as [v| ]; intro h; [ | discriminate].
  change (Option_some_inst1 _ (send_val v) = Option_some_inst1 _ (send_val w)) in h.
  injection h as e. apply (f_equal read_val) in e. now rewrite !read_send_val in e; subst.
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
  Holds (TCS_denot__B (send_b b) (send_val v)) <-> Beval v b = true.
Proof.
  unfold TCS_denot__B. rewrite holds_eq, send_Beval.
  destruct (Beval v b); cbn; split; intro h; try reflexivity; discriminate.
Qed.


Theorem trace_concrete t : compatible (denot_fun t) (TCS_denot_fun (send_trace t)).
Proof.
  induction t as [ |x e|b|p i q j]; intro v.
  - reflexivity.
  - change (Option_some_inst1 _ (TCS_update _ _ TCS_string_eqb (send_val v) (send_string x)
      (TCS_Aeval (send_val v) (send_a e))) = Option_some_inst1 _ (send_val (update v x (Aeval v e)))).
    rewrite send_Aeval. f_equal. exact (send_update send_nat v x _).
  - change (cond _ (TCS_Beval (send_val v) (send_b b)) (Option_some_inst1 _ (send_val v))
      (Option_none_inst1 _) = send_option send_val (if Beval v b then Some v else None)).
    rewrite send_Beval. destruct (Beval v b); reflexivity.
  - change (TCS_option_bind _ _ (TCS_denot_fun (send_trace p) (send_val v))
      (TCS_denot_fun (send_trace q)) = send_option send_val (option_bind (denot_fun p v) (denot_fun q))).
    unfold compatible in *. rewrite i. apply send_bind. exact j.
Qed.
Lemma send_compose s t : TCS_compose_subs (send_sub s) (send_sub t) = send_sub (compose_subs s t).
Proof. extensionality x. exact (send_Aapply s (t (read_string x))). Qed.

Definition send_branch (z : Branch) := Prod_mk_inst3 _ _ (send_sub (Datatypes.fst z)) (send_b (Datatypes.snd z)).
Theorem trace_symbolic t :
  TCS_trace_denot__S (send_trace t) = send_branch (trace_denot__S t).
Proof.
  induction t as [ |x e|b|p i q j].
  - unfold send_branch. cbn [trace_denot__S Datatypes.fst Datatypes.snd]. rewrite send_id. reflexivity.
  - change (Prod_mk_inst3 _ _ (TCS_update _ _ TCS_string_eqb TCS_id_sub (send_string x) (send_a e))
      (send_b BTrue) = Prod_mk_inst3 _ _ (send_sub (update id_sub x e)) (send_b BTrue)).
    rewrite <- send_id. f_equal. exact (send_update send_a id_sub x e).
  - unfold send_branch. cbn [trace_denot__S Datatypes.fst Datatypes.snd]. rewrite send_id. reflexivity.
  - cbn [trace_denot__S]. destruct (trace_denot__S p) as [s a], (trace_denot__S q) as [r b].
    change (Prod_mk_inst3 _ _ (TCS_compose_subs (TCS_Sub (send_trace p)) (TCS_Sub (send_trace q)))
      (TCS_Bexpr_BAnd (TCS_PC (send_trace p)) (TCS_Bapply (TCS_Sub (send_trace p)) (TCS_PC (send_trace q))))
      = send_branch (compose_subs s r,BAnd a (Bapply s b))).
    unfold TCS_Sub, TCS_PC. rewrite i,j.
    change (Prod_mk_inst3 _ _ (TCS_compose_subs (send_sub s) (send_sub r))
      (TCS_Bexpr_BAnd (send_b a) (TCS_Bapply (send_sub s) (send_b b))) = send_branch (compose_subs s r,BAnd a (Bapply s b))).
    now rewrite send_compose, send_Bapply.
Qed.
Lemma holds_or P Q : Holds (Lean.Or P Q) <-> Holds P \/ Holds Q.
Proof.
  split.
  - intros [h]. apply unbox. destruct h; constructor; [left|right]; constructor; assumption.
  - intros [[h]| [h]]; constructor; [left|right]; exact h.
Qed.
Lemma exists_trace (f : TCS_Trace_Trc -> SProp) :
  Holds (Port.Exists _ f) <-> exists t, Holds (f (send_trace t)).
Proof.
  rewrite holds_exists. split.
  - intros [x i]. exists (read_trace x). now rewrite send_read_trace.
  - intros [x i]. now exists (send_trace x).
Qed.
Lemma eq_trace x y : Holds (Lean.eq (send_trace x) (send_trace y)) <-> x = y.
Proof.
  rewrite holds_eq. split; [intro e; apply (f_equal read_trace) in e; now rewrite !read_send_trace in e|congruence].
Qed.

Definition matches_traces (a : Ensemble Trc) (b : TCS_Ensemble TCS_Trace_Trc) :=
  forall t, Holds (b (send_trace t)) <-> a t.

Lemma singleton_trace t : matches_traces (Singleton _ t) (TCS_Singleton _ (send_trace t)).
Proof. intro u. unfold TCS_Singleton. rewrite eq_trace.
  split; [intros ->; constructor|intro h; inversion h; reflexivity]. Qed.

Lemma ex_iff_morphism {A : Type} (P Q : A -> Prop) (h : forall x, P x <-> Q x) :
  (exists x, P x) <-> (exists x, Q x).
Proof. split; intros [x i]; exists x; now apply h. Qed.
Lemma seq_trace a b c d (i : matches_traces a b) (j : matches_traces c d) :
  matches_traces (fun x => exists t u, a t /\ c u /\ x = TSeq t u)
    (fun x => Port.Exists _ (fun t => Port.Exists _ (fun u =>
      Lean.And (b t) (Lean.And (d u) (Lean.eq x (TCS_Trace_Trc_TSeq t u)))))).
Proof.
  intro x. rewrite exists_trace.
  apply ex_iff_morphism. intro t. rewrite exists_trace. apply ex_iff_morphism. intro u.
  rewrite !holds_and, (i t), (j u). change (a t /\ c u /\ Holds (Lean.eq (send_trace x) (send_trace (TSeq t u))) <-> a t /\ c u /\ x = TSeq t u).
  now rewrite eq_trace.
Qed.

Lemma iter_trace n a b (i : matches_traces a b) :
  matches_traces (n_fold_seq n a) (TCS_n_fold_seq (send_nat n) b).
Proof. induction n; [exact (singleton_trace TSkip)|exact (seq_trace _ _ _ _ i IHn)]. Qed.

Lemma union_trace a b c d (i : matches_traces a b) (j : matches_traces c d) :
  matches_traces (Union _ a c) (TCS_Union _ b d).
Proof. intro x. unfold TCS_Union. rewrite holds_or, (i x),(j x).
  split; [intros [h|h]; [left|right]; assumption|intro h; inversion h; auto]. Qed.

Lemma star_trace a b (i : matches_traces a b) :
  matches_traces (Union_Fam (fun n => n_fold_seq n a))
    (TCS_Union_Fam _ _ (fun n => TCS_n_fold_seq n b)).
Proof.
  intro x. rewrite (proj1 (holds_iff _ _) (witness _ (TCS_fam_iff _ _ _ _))), holds_exists.
  split.
  - intros [n h]. refine (@Fam_intro _ _ _ (read_nat n) _ _).
    apply (iter_trace _ _ _ i). now rewrite send_read_nat.
  - intro h. destruct h as [n y e]. exists (send_nat n). now apply (iter_trace _ _ _ i).
Qed.
Theorem program_traces p : matches_traces (traces_of p) (TCS_traces_of (send_prog p)).
Proof.
  induction p as [ |x e|b|p i q j|p i q j|p i].
  - exact (singleton_trace TSkip).
  - exact (singleton_trace (TAsgn x e)).
  - exact (singleton_trace (TAsrt b)).
  - exact (seq_trace _ _ _ _ i j).
  - exact (union_trace _ _ _ _ i j).
  - exact (star_trace _ _ i).
Qed.
Theorem program_concrete p v w :
  Holds (TCS_denot_fun_nondet (send_prog p) (send_val v) (send_val w)) <->
  denot_fun_nondet p v w.
Proof.
  rewrite (imported_eq _ _ (TCS_traces_of_correspondence (send_prog p) (send_val v))),
    traces_of_correspondence, exists_trace.
  apply ex_iff_morphism. intro t. rewrite holds_and, holds_eq, (trace_concrete t v),
    <- some_value, (program_traces p t). reflexivity.
Qed.
Print Assumptions program_concrete.

Lemma send_PC t : TCS_PC (send_trace t) = send_b (PC t).
Proof. unfold TCS_PC,PC. rewrite trace_symbolic. reflexivity. Qed.
Lemma send_Sub t : TCS_Sub (send_trace t) = send_sub (Sub t).
Proof. unfold TCS_Sub,Sub. rewrite trace_symbolic. reflexivity. Qed.
Lemma eq_via {A B : Type} (f : A -> B) (g : B -> A) (h : forall x, g (f x) = x) x y :
  f x = f y <-> x = y.
Proof. split; [intro i; apply (f_equal g) in i; now rewrite !h in i|congruence]. Qed.
Theorem program_symbolic p z : Holds (TCS_denot__S (send_prog p) (send_branch z)) <-> denot__S p z.
Proof.
  destruct z as [s b]. change (Holds (Port.Exists _ (fun t => Lean.And (TCS_traces_of (send_prog p) t)
    (Lean.And (Lean.eq (send_sub s) (TCS_Sub t)) (Lean.eq (send_b b) (TCS_PC t))))) <-> denot__S p (s,b)).
  rewrite exists_trace. apply ex_iff_morphism. intro t.
  rewrite !holds_and, !holds_eq, (program_traces p t), send_Sub,send_PC,
    (eq_via _ _ read_send_sub), (eq_via _ _ read_send_b). reflexivity.
Qed.
Print Assumptions program_symbolic.

Lemma send_asgn s x e :
  TCS_update _ _ TCS_string_eqb (send_sub s) (send_string x)
    (TCS_Aapply (send_sub s) (send_a e)) =
  send_sub (update s x (Aapply s e)).
Proof. rewrite send_Aapply. exact (send_update send_a s x _). Qed.

Definition send_cfg (c : SConfig) :=
  Prod_mk_inst3 (Prod_inst3 TCS_NonDet_Prg TCS_sub) TCS_Bexpr
    (Prod_mk_inst3 _ _ (send_prog (Datatypes.fst (Datatypes.fst c))) (send_sub (Datatypes.snd (Datatypes.fst c))))
    (send_b (Datatypes.snd c)).
Definition read_cfg (c : TCS_SConfig) : SConfig :=
  match c with
  | Prod_mk_inst3 _ _ (Prod_mk_inst3 _ _ p s) a => (read_prog p,read_sub s,read_b a)
  end.
Lemma read_send_cfg c : read_cfg (send_cfg c) = c.
Proof. destruct c as [[p s] a]. unfold read_cfg,send_cfg. cbn [Datatypes.fst Datatypes.snd].
  now rewrite read_send_prog,read_send_sub,read_send_b. Qed.

Lemma read_asgn s x e :
  read_sub (TCS_update _ _ TCS_string_eqb s x (TCS_Aapply s e)) =
    update (read_sub s) (read_string x) (Aapply (read_sub s) (read_a e)).
Proof.
  rewrite <- (send_read_sub s), <- (send_read_string x), <- (send_read_a e), send_asgn.
  now rewrite !read_send_sub,read_send_string,read_send_a.
Qed.
Lemma read_Bapply s b :
  read_b (TCS_Bapply s b) = Bapply (read_sub s) (read_b b).
Proof.
  rewrite <- (send_read_sub s), <- (send_read_b b), send_Bapply.
  now rewrite !read_send_b,read_send_sub.
Qed.
Lemma send_step a b (h : Sstep a b) : TCS_Sstep (send_cfg a) (send_cfg b).
Proof.
  induction h; unfold send_cfg in *; cbn [Datatypes.fst Datatypes.snd send_prog send_b] in *;
    try rewrite <- send_asgn; try rewrite <- send_Bapply; constructor; assumption.
Qed.
Lemma read_step a b (h : TCS_Sstep a b) : BoxP (Sstep (read_cfg a) (read_cfg b)).
Proof.
  induction h; unfold read_cfg in *; cbn [read_prog read_b] in *; constructor;
    try rewrite read_asgn; try rewrite read_Bapply; constructor; apply unbox; assumption.
Qed.
Theorem Sstep_correspondence a b : Sstep a b <-> Holds (TCS_Sstep (send_cfg a) (send_cfg b)).
Proof.
  split; [intro h; constructor; now apply send_step | ].
  intros [e]. pose proof (read_step _ _ e) as k.
  rewrite !read_send_cfg in k. exact (unbox _ k).
Qed.

Lemma send_multi a b (h : multi_Sstep a b) : TCS_multi_Sstep (send_cfg a) (send_cfg b).
Proof.
  induction h.
  - constructor.
  - eapply TCS_clos_refl_trans_n1_tail; [apply send_step; eassumption | assumption].
Qed.

Lemma read_multi a b (h : TCS_multi_Sstep a b) :
    BoxP (multi_Sstep (read_cfg a) (read_cfg b)).
Proof.
  induction h.
  - constructor; constructor.
  - constructor. econstructor 2.
    + apply unbox. apply read_step. eassumption.
    + apply unbox; assumption.
Qed.

Theorem multi_correspondence a b :
  multi_Sstep a b <-> Holds (TCS_multi_Sstep (send_cfg a) (send_cfg b)).
Proof.
  split; [intro h; constructor; now apply send_multi | ].
  intros [e]. pose proof (read_multi _ _ e) as k.
  rewrite !read_send_cfg in k. exact (unbox _ k).
Qed.

Print Assumptions Sstep_correspondence.
Print Assumptions multi_correspondence.
Lemma condition_equal a b :
  Holds (Lean.eq (TCS_denot__B (send_b a)) (TCS_denot__B (send_b b))) <->
  denot__B a = denot__B b.
Proof.
  rewrite holds_eq. split.
  - intro e. apply Extensionality_Ensembles. split; intros v h;
      unfold In, denot__B in *.
    + apply send_condition. rewrite <- e. now apply send_condition.
    + apply send_condition. rewrite e. now apply send_condition.
  - intro e. extensionality x. rewrite <- (send_read_val x).
    apply imported_eq. apply propext. assert (k : Holds (TCS_denot__B (send_b a) (send_val (read_val x))) <->
      Holds (TCS_denot__B (send_b b) (send_val (read_val x)))).
    { rewrite !send_condition. change (denot__B a (read_val x) <-> denot__B b (read_val x)). now rewrite e. }
    destruct (proj2 (holds_iff _ _) k). assumption.
Qed.

Lemma exists_b (f : TCS_Bexpr -> SProp) :
  Holds (Port.Exists _ f) <-> exists b, Holds (f (send_b b)).
Proof.
  rewrite holds_exists. split.
  - intros [x i]. exists (read_b x). now rewrite send_read_b.
  - intros [x i]. now exists (send_b x).
Qed.
Theorem branch_membership p z :
  Holds (TCS_In' (TCS_denot__S (send_prog p)) (send_branch z)) <-> In' (denot__S p) z.
Proof.
  destruct z as [s b]. unfold TCS_In',In'. rewrite exists_b. apply ex_iff_morphism. intro a.
  rewrite holds_and. change (Holds (TCS_denot__S (send_prog p) (send_branch (s,a))) /\
    Holds (Lean.eq (TCS_denot__B (send_b b)) (TCS_denot__B (send_b a))) <->
    denot__S p (s,a) /\ denot__B b = denot__B a).
  now rewrite program_symbolic,condition_equal.
Qed.
Theorem operational a c :
  Holds (TCS_multi_Sstep' (send_cfg a) (send_cfg c)) <-> multi_Sstep' a c.
Proof.
  destruct a as [[p s] b], c as [[q r] d]. unfold TCS_multi_Sstep',multi_Sstep'.
  rewrite exists_b. apply ex_iff_morphism. intro e. rewrite holds_and.
  change (Holds (TCS_multi_Sstep (send_cfg (p,s,b)) (send_cfg (q,r,e))) /\
    Holds (Lean.eq (TCS_denot__B (send_b e)) (TCS_denot__B (send_b d))) <->
    multi_Sstep (p,s,b) (q,r,e) /\ denot__B e = denot__B d).
  now rewrite <- multi_correspondence,condition_equal.
Qed.
Print Assumptions operational.
Print Assumptions branch_membership.

Theorem send_encode p : TCS_encode (send_stmt p) = send_prog (encode p).
Proof. induction p; cbn [send_stmt send_prog encode]; try reflexivity; rewrite <- ?IHp1, <- ?IHp2, <- ?IHp; reflexivity. Qed.
From BigStepSymbEx Require TraceDL ProgramDL.
Fixpoint send_tdl (x : TraceDL.DLexpr) : TCS_TraceDL_DLexpr :=
  match x with
  | TraceDL.DLTrue => TCS_TraceDL_DLexpr_DLTrue
  | TraceDL.DLFalse => TCS_TraceDL_DLexpr_DLFalse
  | TraceDL.DLNot v0 => TCS_TraceDL_DLexpr_DLNot (send_tdl v0)
  | TraceDL.DLAnd v0 v1 => TCS_TraceDL_DLexpr_DLAnd (send_tdl v0) (send_tdl v1)
  | TraceDL.DLLeq v0 v1 => TCS_TraceDL_DLexpr_DLLeq (send_a v0) (send_a v1)
  | TraceDL.DLImpl v0 v1 => TCS_TraceDL_DLexpr_DLImpl (send_tdl v0) (send_tdl v1)
  | TraceDL.DLBox v0 v1 => TCS_TraceDL_DLexpr_DLBox (send_trace v0) (send_tdl v1)
  end.
Fixpoint read_tdl (x : TCS_TraceDL_DLexpr) : TraceDL.DLexpr :=
  match x with
  | TCS_TraceDL_DLexpr_DLTrue => TraceDL.DLTrue
  | TCS_TraceDL_DLexpr_DLFalse => TraceDL.DLFalse
  | TCS_TraceDL_DLexpr_DLNot v0 => TraceDL.DLNot (read_tdl v0)
  | TCS_TraceDL_DLexpr_DLAnd v0 v1 => TraceDL.DLAnd (read_tdl v0) (read_tdl v1)
  | TCS_TraceDL_DLexpr_DLLeq v0 v1 => TraceDL.DLLeq (read_a v0) (read_a v1)
  | TCS_TraceDL_DLexpr_DLImpl v0 v1 => TraceDL.DLImpl (read_tdl v0) (read_tdl v1)
  | TCS_TraceDL_DLexpr_DLBox v0 v1 => TraceDL.DLBox (read_trace v0) (read_tdl v1)
  end.
Lemma read_send_tdl (x : TraceDL.DLexpr) : read_tdl (send_tdl x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_a, read_send_trace. Qed.
Lemma send_read_tdl (x : TCS_TraceDL_DLexpr) : send_tdl (read_tdl x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_a, send_read_trace. Qed.

Lemma tdl_embed b : TCS_TraceDL_embed (send_b b) = send_tdl (TraceDL.embed b).
Proof. induction b; cbn [send_b TraceDL.embed send_tdl]; rewrite <- ?IHb, <- ?IHb1, <- ?IHb2; reflexivity. Qed.
Lemma tdl_apply s a : TCS_TraceDL_DLapply (send_sub s) (send_tdl a) = send_tdl (TraceDL.DLapply s a).
Proof.
  induction a as [ | |b i|b i c j|x y|b i c j|t b i];
  cbn [send_tdl TraceDL.DLapply]; rewrite <- ?i, <- ?j, <- ?send_Aapply; reflexivity.
Qed.

Fixpoint send_pdl (x : ProgramDL.DLexpr) : TCS_ProgramDL_DLexpr :=
  match x with
  | ProgramDL.DLTrue => TCS_ProgramDL_DLexpr_DLTrue
  | ProgramDL.DLFalse => TCS_ProgramDL_DLexpr_DLFalse
  | ProgramDL.DLNot v0 => TCS_ProgramDL_DLexpr_DLNot (send_pdl v0)
  | ProgramDL.DLAnd v0 v1 => TCS_ProgramDL_DLexpr_DLAnd (send_pdl v0) (send_pdl v1)
  | ProgramDL.DLLeq v0 v1 => TCS_ProgramDL_DLexpr_DLLeq (send_a v0) (send_a v1)
  | ProgramDL.DLImpl v0 v1 => TCS_ProgramDL_DLexpr_DLImpl (send_pdl v0) (send_pdl v1)
  | ProgramDL.DLBox v0 v1 => TCS_ProgramDL_DLexpr_DLBox (send_prog v0) (send_pdl v1)
  end.
Fixpoint read_pdl (x : TCS_ProgramDL_DLexpr) : ProgramDL.DLexpr :=
  match x with
  | TCS_ProgramDL_DLexpr_DLTrue => ProgramDL.DLTrue
  | TCS_ProgramDL_DLexpr_DLFalse => ProgramDL.DLFalse
  | TCS_ProgramDL_DLexpr_DLNot v0 => ProgramDL.DLNot (read_pdl v0)
  | TCS_ProgramDL_DLexpr_DLAnd v0 v1 => ProgramDL.DLAnd (read_pdl v0) (read_pdl v1)
  | TCS_ProgramDL_DLexpr_DLLeq v0 v1 => ProgramDL.DLLeq (read_a v0) (read_a v1)
  | TCS_ProgramDL_DLexpr_DLImpl v0 v1 => ProgramDL.DLImpl (read_pdl v0) (read_pdl v1)
  | TCS_ProgramDL_DLexpr_DLBox v0 v1 => ProgramDL.DLBox (read_prog v0) (read_pdl v1)
  end.
Lemma read_send_pdl (x : ProgramDL.DLexpr) : read_pdl (send_pdl x) = x.
Proof. induction x; cbn; f_equal; auto using read_send_a, read_send_prog. Qed.
Lemma send_read_pdl (x : TCS_ProgramDL_DLexpr) : send_pdl (read_pdl x) = x.
Proof. induction x; cbn; f_equal; auto using send_read_a, send_read_prog. Qed.

Lemma pdl_embed b : TCS_ProgramDL_embed (send_b b) = send_pdl (ProgramDL.embed b).
Proof. induction b; cbn [send_b ProgramDL.embed send_pdl]; rewrite <- ?IHb, <- ?IHb1, <- ?IHb2; reflexivity. Qed.
Lemma pdl_apply s a : TCS_ProgramDL_DLapply (send_sub s) (send_pdl a) = send_pdl (ProgramDL.DLapply s a).
Proof.
  induction a as [ | |b i|b i c j|x y|b i c j|t b i];
  cbn [send_pdl ProgramDL.DLapply]; rewrite <- ?i, <- ?j, <- ?send_Aapply; reflexivity.
Qed.

Lemma tdl_eval a v : TCS_TraceDL_DLeval (send_val v) (send_tdl a) = send_bool (TraceDL.DLeval v a).
Proof.
  revert v. induction a as [ | |b i|b i c j|x y|b i c j|t b i]; intro v; try reflexivity.
  - exact (Logic.eq_trans (f_equal Bool_not (i v)) (send_not _)).
  - exact (Logic.eq_trans (f_equal2 Bool_and (i v) (j v)) (send_and _ _)).
  - exact (Logic.eq_trans (f_equal2 Nat_ble (send_Aeval v x) (send_Aeval v y)) (send_le _ _)).
  - exact (Logic.eq_trans (f_equal2 Bool_or (f_equal Bool_not (i v)) (j v)) (send_impl _ _)).
  - change (match TCS_denot_fun (send_trace t) (send_val v) with
    | Option_none_inst1 _ => Bool_true
    | Option_some_inst1 _ w => TCS_TraceDL_DLeval w (send_tdl b)
    end = send_bool (TraceDL.DLeval v (TraceDL.DLBox t b))).
    rewrite (trace_concrete t v). cbn [TraceDL.DLeval].
    destruct (denot_fun t v); [apply i|reflexivity].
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
Lemma pdl_eval a v : Holds (TCS_ProgramDL_DLeval (send_pdl a) (send_val v)) <-> ProgramDL.DLeval a v.
Proof.
  revert v. induction a as [ | |b i|b i c j|x y|b i c j|p b i]; intro v; cbn [ProgramDL.DLeval].
  - split; [intro; constructor|intro; constructor; constructor].
  - exact holds_false.
  - change (Holds (TCS_ProgramDL_DLeval (send_pdl b) (send_val v) -> Port.False) <-> ~ ProgramDL.DLeval b v).
    rewrite holds_imp,holds_false,i. reflexivity.
  - change (Holds (Lean.And (TCS_ProgramDL_DLeval (send_pdl b) (send_val v)) (TCS_ProgramDL_DLeval (send_pdl c) (send_val v))) <-> (ProgramDL.DLeval b v /\ ProgramDL.DLeval c v)).
    now rewrite holds_and,i,j.
  - exact (send_condition (BLeq x y) v).
  - change (Holds (TCS_ProgramDL_DLeval (send_pdl b) (send_val v) -> TCS_ProgramDL_DLeval (send_pdl c) (send_val v)) <-> (ProgramDL.DLeval b v -> ProgramDL.DLeval c v)).
    now rewrite holds_imp,i,j.
  - change (Holds (forall w, TCS_denot_fun_nondet (send_prog p) (send_val v) w -> TCS_ProgramDL_DLeval (send_pdl b) w)
    <-> forall w, denot_fun_nondet p v w -> ProgramDL.DLeval b w).
    rewrite holds_forall. split.
    + intros h w. specialize (h (send_val w)). now rewrite holds_imp,program_concrete,i in h.
    + intros h w. rewrite <- (send_read_val w), holds_imp, program_concrete, i. apply h.
Qed.
Print Assumptions tdl_eval.
Print Assumptions pdl_eval.

Theorem soundness_statement p s a :
  (multi_Sstep (p,id_sub,BTrue) (PSkip,s,a) -> In' (denot__S p) (s,a)) <->
  Holds (TCS_multi_Sstep (send_cfg (p,id_sub,BTrue)) (send_cfg (PSkip,s,a)) ->
    TCS_In' (TCS_denot__S (send_prog p)) (send_branch (s,a))).
Proof. now rewrite holds_imp,<- multi_correspondence,branch_membership. Qed.
Theorem completeness_statement p s a :
  (denot__S p (s,a) -> multi_Sstep' (p,id_sub,BTrue) (PSkip,s,a)) <->
  Holds (TCS_denot__S (send_prog p) (send_branch (s,a)) ->
    TCS_multi_Sstep' (send_cfg (p,id_sub,BTrue)) (send_cfg (PSkip,s,a))).
Proof. now rewrite holds_imp,program_symbolic,operational. Qed.
Theorem SE_correct_statement p v s b :
  (denot__S p (s,b) -> Beval v b = true -> denot_fun_nondet p v (denot_sub s v)) <->
  Holds (TCS_denot__S (send_prog p) (send_branch (s,b)) -> TCS_denot__B (send_b b) (send_val v) ->
    TCS_denot_fun_nondet (send_prog p) (send_val v) (TCS_denot_sub (send_sub s) (send_val v))).
Proof. unfold TCS_denot_sub. rewrite send_Comp,!holds_imp,program_symbolic,send_condition,program_concrete. reflexivity. Qed.
Lemma exists_via {X Y : Type} (f : X -> Y) (g : Y -> X) (h : forall y, f (g y) = y) (P : Y -> SProp) :
  Holds (Port.Exists Y P) <-> exists x, Holds (P (f x)).
Proof.
  rewrite holds_exists. split; intros [x i]; [exists (g x); now rewrite h|now exists (f x)].
Qed.
Lemma iff_refl_impl (P Q R : Prop) : (Q <-> R) -> ((P -> Q) <-> (P -> R)).
Proof. intro h. now rewrite h. Qed.
Theorem SE_complete_statement p v w :
  (denot_fun_nondet p v w -> exists s b, denot__S p (s,b) /\ Beval v b = true /\ denot_sub s v = w) <->
  Holds (TCS_denot_fun_nondet (send_prog p) (send_val v) (send_val w) ->
    Port.Exists _ (fun s => Port.Exists _ (fun b =>
      Lean.And (TCS_denot__S (send_prog p) (Prod_mk_inst3 _ _ s b))
        (Lean.And (TCS_denot__B b (send_val v)) (Lean.eq (TCS_denot_sub s (send_val v)) (send_val w)))))).
Proof.
  rewrite holds_imp,program_concrete. apply iff_refl_impl.
  symmetry. rewrite (exists_via _ _ send_read_sub). apply ex_iff_morphism. intro s.
  rewrite exists_b. apply ex_iff_morphism. intro b.
  unfold TCS_denot_sub. rewrite !holds_and,send_Comp,send_condition,holds_eq,(eq_via _ _ read_send_val).
  rewrite <- (program_symbolic p (s,b)). reflexivity.
Qed.
Print Assumptions SE_complete_statement.
Print Assumptions SE_correct_statement.
Print Assumptions soundness_statement.
Print Assumptions completeness_statement.

Theorem trace_statement t v w :
  (denot_fun t v = Some w <-> Beval v (PC t) = true /\ denot_sub (Sub t) v = w) <->
  Holds (Iff (Lean.eq (TCS_denot_fun (send_trace t) (send_val v)) (Option_some_inst1 _ (send_val w)))
    (Lean.And (TCS_denot__B (TCS_PC (send_trace t)) (send_val v))
      (Lean.eq (TCS_denot_sub (TCS_Sub (send_trace t)) (send_val v)) (send_val w)))).
Proof.
  unfold TCS_denot_sub. rewrite holds_iff,holds_and,!holds_eq,(trace_concrete t v),<- some_value,
    send_PC,send_Sub,send_condition,send_Comp,(eq_via _ _ read_send_val). reflexivity.
Qed.
Theorem trace_none_statement t v :
  (denot_fun t v = None <-> Beval v (PC t) = false) <->
  Holds (Iff (Lean.eq (TCS_denot_fun (send_trace t) (send_val v)) (Option_none_inst1 _))
    (Lean.eq (TCS_Beval (send_val v) (TCS_PC (send_trace t))) Bool_false)).
Proof.
  rewrite holds_iff,!holds_eq,(trace_concrete t v),send_PC,send_Beval.
  destruct (denot_fun t v), (Beval v (PC t)); cbn; intuition discriminate.
Qed.

Lemma val_ext (f g : TCS_Ensemble TCS_Valuation) :
  Holds (Lean.eq f g) <-> forall x, Holds (f (send_val x)) <-> Holds (g (send_val x)).
Proof.
  rewrite holds_eq. split; [intros ->; tauto|intro i].
  extensionality x. rewrite <- (send_read_val x).
  apply imported_eq. apply propext. destruct (proj2 (holds_iff _ _) (i (read_val x))). assumption.
Qed.
Lemma val_extR (f g : Ensemble Valuation) :
  f = g <-> forall x, f x <-> g x.
Proof.
  split; [intros ->; tauto|intro i]. apply Extensionality_Ensembles.
  split; intros x h; apply i; assumption.
Qed.
Lemma empty_result p v :
  Holds (Lean.eq (TCS_denot_fun_nondet (send_prog p) (send_val v)) (TCS_Empty_set _)) <->
  denot_fun_nondet p v = Empty_set _.
Proof.
  rewrite val_ext,val_extR. unfold TCS_Empty_set.
  assert (e : forall w, Empty_set Valuation w <-> Logic.False) by (intro w; split; intro h; inversion h).
  now setoid_rewrite program_concrete; setoid_rewrite holds_false; setoid_rewrite e.
Qed.
Lemma single_result p v w :
  Holds (Lean.eq (TCS_denot_fun_nondet (send_prog p) (send_val v)) (TCS_Singleton _ (send_val w))) <->
  denot_fun_nondet p v = Singleton _ w.
Proof.
  rewrite val_ext,val_extR. unfold TCS_Singleton.
  assert (e : forall y, Singleton Valuation w y <-> y = w).
  { intro y. split; [intro h; inversion h; reflexivity|intros ->; constructor]. }
  setoid_rewrite program_concrete. setoid_rewrite holds_eq. setoid_rewrite (eq_via _ _ read_send_val).
  now setoid_rewrite e.
Qed.

Theorem deterministic_statement p :
  Holds (TCS_deterministic (send_prog p)) <-> deterministic p.
Proof.
  unfold TCS_deterministic,deterministic. rewrite holds_forall.
  assert (h : forall v, Holds (TCS_sub_singleton _ (TCS_denot_fun_nondet (send_prog p) (send_val v))) <->
    sub_singleton (denot_fun_nondet p v)).
  { intro v. unfold TCS_sub_singleton,sub_singleton. rewrite holds_or,empty_result,(exists_via _ _ send_read_val).
    now setoid_rewrite single_result. }
  split.
  - intros k v. apply h. apply k.
  - intros k v. rewrite <- (send_read_val v). apply h. apply k.
Qed.
Print Assumptions deterministic_statement.
Print Assumptions trace_statement.
Print Assumptions trace_none_statement.

Definition read_branch (z : TCS_Branch) : Branch :=
  match z with Prod_mk_inst3 _ _ s b => (read_sub s, read_b b) end.
Lemma send_read_branch z : send_branch (read_branch z) = z.
Proof.
  destruct z as [s b]. unfold send_branch,read_branch. cbn [Datatypes.fst Datatypes.snd].
  now rewrite send_read_sub,send_read_b.
Qed.
Lemma read_send_branch z : read_branch (send_branch z) = z.
Proof.
  destruct z as [s b]. unfold send_branch,read_branch. cbn [Datatypes.fst Datatypes.snd].
  now rewrite read_send_sub,read_send_b.
Qed.
Definition related (F : Ensemble Branch) (G : TCS_Ensemble TCS_Branch) :=
  forall z, Holds (G (send_branch z)) <-> F z.
Lemma forall_via {X Y : Type} (f : X -> Y) (g : Y -> X) (h : forall y, f (g y) = y) (P : Y -> SProp) :
  Holds (forall y, P y) <-> forall x, Holds (P (f x)).
Proof.
  rewrite holds_forall. split; [auto|intros k y; rewrite <- (h y); apply k].
Qed.
Lemma forall_iff_local {X : Type} (P Q : X -> Prop) (h : forall x, P x <-> Q x) :
  (forall x, P x) <-> forall x, Q x.
Proof. split; intros i x; apply h; apply i. Qed.
Lemma conjunction_transport F G (i : related F G) b v :
  Holds (TCS_ProgramDL_big_conjunction G (send_b b) (send_val v)) <-> ProgramDL.big_conjunction F b v.
Proof.
  unfold TCS_ProgramDL_big_conjunction,ProgramDL.big_conjunction. rewrite (forall_via _ _ send_read_branch).
  apply forall_iff_local. intros [s a]. rewrite holds_imp,(i (s,a)).
  apply iff_refl_impl.
  change (Holds (TCS_ProgramDL_DLeval (TCS_ProgramDL_DLexpr_DLImpl (TCS_ProgramDL_embed (send_b a))
    (TCS_ProgramDL_DLapply (send_sub s) (TCS_ProgramDL_embed (send_b b)))) (send_val v)) <->
    ProgramDL.DLeval (ProgramDL.DLImpl (ProgramDL.embed a) (ProgramDL.DLapply s (ProgramDL.embed b))) v).
  rewrite !pdl_embed,pdl_apply. exact (pdl_eval (ProgramDL.DLImpl _ _) v).
Qed.
Lemma and_iff_local (P Q R : Prop) : (Q <-> R) -> (P /\ Q <-> P /\ R).
Proof. intro h. now rewrite h. Qed.
Lemma disjunction_transport F G (i : related F G) b v :
  Holds (TCS_ProgramDL_big_disjunction G (send_b b) (send_val v)) <-> ProgramDL.big_disjunction F b v.
Proof.
  unfold TCS_ProgramDL_big_disjunction,ProgramDL.big_disjunction. rewrite (exists_via _ _ send_read_branch).
  apply ex_iff_morphism. intros [s a]. rewrite holds_and,(i (s,a)).
  apply and_iff_local.
  change (Holds (TCS_ProgramDL_DLeval (TCS_ProgramDL_DLexpr_DLAnd (TCS_ProgramDL_embed (send_b a))
    (TCS_ProgramDL_DLapply (send_sub s) (TCS_ProgramDL_embed (send_b b)))) (send_val v)) <->
    ProgramDL.DLeval (ProgramDL.DLAnd (ProgramDL.embed a) (ProgramDL.DLapply s (ProgramDL.embed b))) v).
  rewrite !pdl_embed,pdl_apply. exact (pdl_eval (ProgramDL.DLAnd _ _) v).
Qed.

Theorem box_program_statement p b :
  (ProgramDL.DLeval (ProgramDL.DLBox p (ProgramDL.embed b)) = ProgramDL.big_conjunction (denot__S p) b) <->
  Holds (Lean.eq (TCS_ProgramDL_DLeval (send_pdl (ProgramDL.DLBox p (ProgramDL.embed b))))
    (TCS_ProgramDL_big_conjunction (TCS_denot__S (send_prog p)) (send_b b))).
Proof.
  rewrite val_extR,val_ext. apply forall_iff_local. intro v.
  rewrite pdl_eval, (conjunction_transport _ _ (program_symbolic p)). reflexivity.
Qed.
Theorem box_trace_statement t b v :
  (TraceDL.DLeval v (TraceDL.DLBox t (TraceDL.embed b)) =
    TraceDL.DLeval v (TraceDL.DLImpl (TraceDL.embed (PC t)) (TraceDL.DLapply (Sub t) (TraceDL.embed b)))) <->
  Holds (Lean.eq (TCS_TraceDL_DLeval (send_val v) (send_tdl (TraceDL.DLBox t (TraceDL.embed b))))
    (TCS_TraceDL_DLeval (send_val v) (TCS_TraceDL_DLexpr_DLImpl (TCS_TraceDL_embed (TCS_PC (send_trace t)))
      (TCS_TraceDL_DLapply (TCS_Sub (send_trace t)) (TCS_TraceDL_embed (send_b b)))))).
Proof.
  rewrite holds_eq, send_PC,send_Sub,!tdl_embed,tdl_apply,tdl_eval.
  rewrite <- (eq_via _ _ read_send_bool (TraceDL.DLeval v _) (TraceDL.DLeval v _)).
  rewrite <- (tdl_eval (TraceDL.DLImpl _ _) v). reflexivity.
Qed.
Print Assumptions box_program_statement.
Print Assumptions box_trace_statement.

Theorem diamond_program_statement p b :
  (ProgramDL.DLeval (ProgramDL.DLdiamond p (ProgramDL.embed b)) = ProgramDL.big_disjunction (denot__S p) b) <->
  Holds (Lean.eq (TCS_ProgramDL_DLeval (send_pdl (ProgramDL.DLdiamond p (ProgramDL.embed b))))
    (TCS_ProgramDL_big_disjunction (TCS_denot__S (send_prog p)) (send_b b))).
Proof.
  rewrite val_extR,val_ext. apply forall_iff_local. intro v.
  rewrite pdl_eval, (disjunction_transport _ _ (program_symbolic p)). reflexivity.
Qed.
Theorem diamond_trace_statement t b v :
  (TraceDL.DLeval v (TraceDL.DLdiamond t (TraceDL.embed b)) =
    TraceDL.DLeval v (TraceDL.DLAnd (TraceDL.embed (PC t)) (TraceDL.DLapply (Sub t) (TraceDL.embed b)))) <->
  Holds (Lean.eq (TCS_TraceDL_DLeval (send_val v) (send_tdl (TraceDL.DLdiamond t (TraceDL.embed b))))
    (TCS_TraceDL_DLeval (send_val v) (TCS_TraceDL_DLexpr_DLAnd (TCS_TraceDL_embed (TCS_PC (send_trace t)))
      (TCS_TraceDL_DLapply (TCS_Sub (send_trace t)) (TCS_TraceDL_embed (send_b b)))))).
Proof.
  rewrite holds_eq, send_PC,send_Sub,!tdl_embed,tdl_apply,tdl_eval.
  rewrite <- (eq_via _ _ read_send_bool (TraceDL.DLeval v _) (TraceDL.DLeval v _)).
  rewrite <- (tdl_eval (TraceDL.DLAnd _ _) v). reflexivity.
Qed.
Print Assumptions diamond_program_statement.
Print Assumptions diamond_trace_statement.

Theorem checked_trace_correspondence (t : Trc) (v : Valuation) (w : Valuation) :
  ltac:(let P := type of (trace_correspondence t v w) in
        let Q := type of (TCS_trace_correspondence (send_trace t) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof. exact (trace_statement t v w). Qed.
Print Assumptions checked_trace_correspondence.

Theorem checked_trace_correspondence_none (t : Trc) (v : Valuation) :
  ltac:(let P := type of (trace_correspondence_none t v) in
        let Q := type of (TCS_trace_correspondence_none (send_trace t) (send_val v)) in exact (P <-> Holds Q)).
Proof. exact (trace_none_statement t v). Qed.
Print Assumptions checked_trace_correspondence_none.

Theorem checked_SE_complete (p : Prg) (v : Valuation) (w : Valuation) :
  ltac:(let P := type of (SE_complete p v w) in
        let Q := type of (TCS_SE_complete (send_prog p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof. exact (SE_complete_statement p v w). Qed.
Print Assumptions checked_SE_complete.

Theorem checked_SE_correct (p : Prg) (v : Valuation) (s : sub) (b : Bexpr) :
  ltac:(let P := type of (SE_correct p v s b) in
        let Q := type of (TCS_SE_correct (send_prog p) (send_val v) (send_sub s) (send_b b)) in exact (P <-> Holds Q)).
Proof. exact (SE_correct_statement p v s b). Qed.
Print Assumptions checked_SE_correct.

Theorem checked_soundness (p : Prg) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (soundness p s a) in
        let Q := type of (TCS_soundness (send_prog p) (send_sub s) (send_b a)) in exact (P <-> Holds Q)).
Proof. rewrite <- send_id. exact (soundness_statement p s a). Qed.
Print Assumptions checked_soundness.

Theorem checked_TraceDL_box_weakest_precond (t : Trc) (b : Bexpr) (v : Valuation) :
  ltac:(let P := type of (TraceDL.box_weakest_precond t b v) in
        let Q := type of (TCS_TraceDL_box_weakest_precond (send_trace t) (send_b b) (send_val v)) in exact (P <-> Holds Q)).
Proof. pose proof (box_trace_statement t b v) as k. rewrite tdl_embed in k |- *. exact k. Qed.
Print Assumptions checked_TraceDL_box_weakest_precond.

Theorem checked_ProgramDL_box_weakest_precond (p : Prg) (b : Bexpr) :
  ltac:(let P := type of (ProgramDL.box_weakest_precond p b) in
        let Q := type of (TCS_ProgramDL_box_weakest_precond (send_prog p) (send_b b)) in exact (P <-> Holds Q)).
Proof. rewrite pdl_embed. exact (box_program_statement p b). Qed.
Print Assumptions checked_ProgramDL_box_weakest_precond.

Theorem checked_TraceDL_diamond_weakest_precond (t : Trc) (b : Bexpr) (v : Valuation) :
  ltac:(let P := type of (TraceDL.diamond_weakest_precond t b v) in
        let Q := type of (TCS_TraceDL_diamond_weakest_precond (send_trace t) (send_b b) (send_val v)) in exact (P <-> Holds Q)).
Proof. pose proof (diamond_trace_statement t b v) as k. rewrite tdl_embed in k |- *. exact k. Qed.
Print Assumptions checked_TraceDL_diamond_weakest_precond.

Theorem checked_ProgramDL_diamond_weakest_precond (p : Prg) (b : Bexpr) :
  ltac:(let P := type of (ProgramDL.diamond_weakest_precond p b) in
        let Q := type of (TCS_ProgramDL_diamond_weakest_precond (send_prog p) (send_b b)) in exact (P <-> Holds Q)).
Proof. rewrite pdl_embed. exact (diamond_program_statement p b). Qed.
Print Assumptions checked_ProgramDL_diamond_weakest_precond.

Theorem checked_encoding (s : Stmt) :
  ltac:(let P := type of (encoding_deterministic s) in
        let Q := type of (TCS_encoding_deterministic (send_stmt s)) in exact (P <-> Holds Q)).
Proof. rewrite send_encode. symmetry. apply deterministic_statement. Qed.
Theorem checked_completeness (p : Prg) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (completeness p s a) in
        let T := type of TCS_completeness in
        lazymatch T with forall _ : TCS_BAnd_assoc, forall x y z, @?R x y z =>
          let Q := eval cbv beta in (R (send_prog p) (send_sub s) (send_b a)) in exact (P <-> Holds Q)
        end).
Proof. rewrite <- send_id. exact (completeness_statement p s a). Qed.

Definition relation_match (a : Valuation -> Ensemble Valuation) (b : TCS_Valuation -> TCS_Ensemble TCS_Valuation) :=
  forall x y, Holds (b (send_val x) (send_val y)) <-> a x y.
Lemma compose_match f g i j (h : relation_match f i) (k : relation_match g j) :
  relation_match (set_compose f g) (TCS_set_compose _ _ _ i j).
Proof.
  intros x y. unfold TCS_set_compose,set_compose. rewrite (exists_via _ _ send_read_val).
  apply ex_iff_morphism. intro v. now rewrite holds_and,(h x v),(k v y).
Qed.
Lemma fold_match f i (h : relation_match f i) n :
  relation_match (n_fold_set n f) (TCS_n_fold_set _ (send_nat n) i).
Proof.
  induction n.
  - intros x y. change (Holds (Lean.eq (send_val y) (send_val x)) <-> Singleton _ x y).
    rewrite holds_eq,(eq_via _ _ read_send_val). split; [intros ->; constructor|intro k; inversion k; reflexivity].
  - exact (compose_match _ _ _ _ h IHn).
Qed.
Lemma m_loop_match m b p :
  relation_match (m_loop m b p) (TCS_m_loop (send_nat m) (send_b b) (send_prog p)).
Proof.
  exact (compose_match _ _ _ _ (fold_match _ _ (program_concrete (PSeq (PAsrt b) p)) m)
    (program_concrete (PAsrt (BNot b)))).
Qed.
Lemma loop_single m b p v w :
  Holds (Lean.eq (TCS_m_loop (send_nat m) (send_b b) (send_prog p) (send_val v)) (TCS_Singleton _ (send_val w))) <->
  m_loop m b p v = Singleton _ w.
Proof.
  rewrite val_ext,val_extR. unfold TCS_Singleton.
  assert (e : forall y, Singleton Valuation w y <-> y = w).
  { intro y. split; [intro h; inversion h; reflexivity|intros ->; constructor]. }
  setoid_rewrite (m_loop_match m b p v). setoid_rewrite holds_eq. setoid_rewrite (eq_via _ _ read_send_val).
  now setoid_rewrite e.
Qed.
Lemma iff_refl_both (a b c : Prop) : (b <-> c) -> ((a <-> b) <-> (a <-> c)).
Proof. intro i. now rewrite i. Qed.
Theorem checked_traces_of (p : Prg) (v : Valuation) :
  ltac:(let P := type of (traces_of_correspondence p v) in
        let Q := type of (TCS_traces_of_correspondence (send_prog p) (send_val v)) in exact (P <-> Holds Q)).
Proof.
  rewrite val_extR,val_ext. apply forall_iff_local. intro w. rewrite program_concrete,exists_trace.
  apply iff_refl_both. symmetry. apply ex_iff_morphism. intro t.
  rewrite holds_and, holds_eq, (trace_concrete t v),<- some_value,(program_traces p t). reflexivity.
Qed.
Print Assumptions checked_traces_of.

Theorem checked_BAnd_assoc :
  ltac:(let P := type of BAnd_assoc in exact (P <-> Holds TCS_BAnd_assoc)).
Proof.
  symmetry. unfold TCS_BAnd_assoc.
  do 3 (rewrite (forall_via _ _ send_read_b); apply forall_iff_local; intro).
  rewrite holds_eq, <- (eq_via _ _ read_send_b (BAnd _ _) (BAnd _ _)). reflexivity.
Qed.
Theorem checked_Prg_assoc :
  ltac:(let P := type of Prg_assoc in exact (P <-> Holds TCS_NonDet_Prg_assoc)).
Proof.
  symmetry. unfold TCS_NonDet_Prg_assoc.
  do 3 (rewrite (forall_via _ _ send_read_prog); apply forall_iff_local; intro).
  rewrite holds_eq, <- (eq_via _ _ read_send_prog (PSeq _ _) (PSeq _ _)). reflexivity.
Qed.
Theorem checked_canonical_soundness (p q : Prg) (s t : sub) (a b : Bexpr) :
  ltac:(let P := type of (canonical_soundness p q s t a b) in
    let Q := type of (TCS_canonical_soundness (send_prog p) (send_prog q) (send_sub s) (send_sub t)
      (send_b a) (send_b b)) in exact (P <-> Holds Q)).
Proof.
  rewrite !holds_imp,<- send_id,send_compose,send_Bapply,
    (multi_correspondence (p,id_sub,BTrue) (q,s,a)),<- (program_symbolic q (t,b)),
    <- (branch_membership p (compose_subs s t,BAnd a (Bapply s b))). reflexivity.
Qed.
Theorem checked_semantic_trans (p q r : Prg) (s t u : sub) (a b c : Bexpr) :
  ltac:(let P := type of (SE_semantic_trans p q r s t u a b c) in
    let Q := type of (TCS_SE_semantic_trans (send_prog p) (send_prog q) (send_prog r)
      (send_sub s) (send_sub t) (send_sub u) (send_b a) (send_b b) (send_b c)) in exact (P <-> Holds Q)).
Proof.
  rewrite !holds_imp,<- (operational (p,s,a) (q,t,b)),(multi_correspondence (q,t,b) (r,u,c)),
    <- (operational (p,s,a) (r,u,c)). reflexivity.
Qed.
Print Assumptions checked_Prg_assoc.
Print Assumptions checked_BAnd_assoc.
Print Assumptions checked_canonical_soundness.
Print Assumptions checked_semantic_trans.
Print Assumptions checked_encoding.
Print Assumptions checked_completeness.

(* The published history characterization assumes a deterministic body. *)
Theorem history_match m b p v w (d : deterministic p) :
  ltac:(let T := type of (m_loop_charact m b p v w d) in
    lazymatch T with ?P <-> _ =>
      exact (P <-> Holds (TCS_history (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w)))
    end).
Proof.
  rewrite (m_loop_charact m b p v w d),<- loop_single.
  destruct (proj2 (deterministic_statement p) d) as [h]. symmetry.
  apply holds_iff. constructor. exact (TCS_m_loop_charact _ _ _ _ _ h).
Qed.
Theorem checked_m_loop_charact (m : nat) (b : Bexpr) (p : Prg) (v w : Valuation) :
  ltac:(let P := type of (m_loop_charact m b p v w) in
        let Q := type of (TCS_m_loop_charact (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp,deterministic_statement,holds_iff,loop_single.
  split; intros h d; specialize (h d); [rewrite <- (history_match m b p v w d)|rewrite <- (history_match m b p v w d) in h]; exact h.
Qed.
Print Assumptions checked_m_loop_charact.
Theorem checked_singleton_m_loop_charact (m : nat) (b : Bexpr) (p : Prg) (v w : Valuation) :
  ltac:(let P := type of (singleton_m_loop_charact m b p v w) in
        let Q := type of (TCS_singleton_m_loop_charact (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp,deterministic_statement,holds_imp,loop_single.
  split; intros h d; specialize (h d); [rewrite <- (history_match m b p v w d)|rewrite <- (history_match m b p v w d) in h]; exact h.
Qed.
Print Assumptions checked_singleton_m_loop_charact.
Theorem checked_singleton_m_loop_charact' (m : nat) (b : Bexpr) (p : Prg) (v w : Valuation) :
  ltac:(let P := type of (singleton_m_loop_charact' m b p v w) in
        let Q := type of (TCS_singleton_m_loop_charact' (send_nat m) (send_b b) (send_prog p) (send_val v) (send_val w)) in exact (P <-> Holds Q)).
Proof.
  rewrite holds_imp,deterministic_statement,holds_imp,loop_single.
  split; intros h d; specialize (h d); [rewrite <- (history_match m b p v w d)|rewrite <- (history_match m b p v w d) in h]; exact h.
Qed.
Print Assumptions checked_singleton_m_loop_charact'.

Lemma impl_match (P Q R S : Prop) : (P <-> Q) -> (R <-> S) -> ((P -> R) <-> (Q -> S)).
Proof. intros i j. now rewrite i,j. Qed.
Theorem checked_arbitrary_precond (F : Ensemble Branch) (G : TCS_Ensemble TCS_Branch)
    (i : related F G) (p : Prg) (b : Bexpr) :
  ltac:(let P := type of (ProgramDL.arbitrary_precond F p b) in
        let Q := type of (TCS_ProgramDL_arbitrary_precond G (send_prog p) (send_b b)) in exact (P <-> Holds Q)).
Proof.
  unfold Included,TCS_Included,In. rewrite holds_imp.
  apply impl_match.
  - symmetry. rewrite (forall_via _ _ send_read_branch). apply forall_iff_local. intro z.
    now rewrite holds_imp,(i z),program_symbolic.
  - symmetry. rewrite (forall_via _ _ send_read_val). apply forall_iff_local. intro v.
    rewrite holds_imp,(disjunction_transport _ _ i),pdl_embed.
    apply iff_refl_impl. exact (pdl_eval (ProgramDL.DLdiamond p (ProgramDL.embed b)) v).
Qed.
Print Assumptions checked_arbitrary_precond.

Lemma tdl_eq a b v :
  (TraceDL.DLeval v a = TraceDL.DLeval v b) <->
  Holds (Lean.eq (TCS_TraceDL_DLeval (send_val v) (send_tdl a)) (TCS_TraceDL_DLeval (send_val v) (send_tdl b))).
Proof. now rewrite holds_eq,!tdl_eval,(eq_via _ _ read_send_bool). Qed.
Theorem checked_box_skip (a : TraceDL.DLexpr) (v : Valuation) :
  ltac:(let P := type of (TraceDL.box_skip_charact a v) in
    let Q := type of (TCS_TraceDL_box_skip_charact (send_tdl a) (send_val v)) in exact (P <-> Holds Q)).
Proof. exact (tdl_eq (TraceDL.DLBox TSkip a) a v). Qed.
Theorem checked_box_seq (a : TraceDL.DLexpr) (t u : Trc) (v : Valuation) :
  ltac:(let P := type of (TraceDL.box_seq_charact a t u v) in
    let Q := type of (TCS_TraceDL_box_seq_charact (send_tdl a) (send_trace t) (send_trace u) (send_val v)) in exact (P <-> Holds Q)).
Proof. exact (tdl_eq (TraceDL.DLBox (TSeq t u) a) (TraceDL.DLBox t (TraceDL.DLBox u a)) v). Qed.
Theorem checked_box_asrt (a : TraceDL.DLexpr) (b : Bexpr) (v : Valuation) :
  ltac:(let P := type of (TraceDL.box_asrt_charact a b v) in
    let Q := type of (TCS_TraceDL_box_asrt_charact (send_tdl a) (send_b b) (send_val v)) in exact (P <-> Holds Q)).
Proof. rewrite tdl_embed. exact (tdl_eq (TraceDL.DLBox (TAsrt b) a) (TraceDL.DLImpl (TraceDL.embed b) a) v). Qed.
Theorem checked_box_asgn (b : Bexpr) (x : string) (e : Aexpr) (v : Valuation) :
  ltac:(let P := type of (TraceDL.box_asgn_charact b x e v) in
    let Q := type of (TCS_TraceDL_box_asgn_charact (send_b b) (send_string x) (send_a e) (send_val v)) in exact (P <-> Holds Q)).
Proof.
  assert (i : TCS_update _ _ TCS_string_eqb TCS_id_sub (send_string x) (send_a e) = send_sub (update id_sub x e)).
  { rewrite <- send_id. exact (send_update send_a id_sub x e). }
  rewrite tdl_embed,i,tdl_apply.
  exact (tdl_eq (TraceDL.DLBox (TAsgn x e) (TraceDL.embed b)) (TraceDL.DLapply (update id_sub x e) (TraceDL.embed b)) v).
Qed.

Lemma Sub_spec_iff t a :
  Holds (TCS_Sub_spec (send_trace t) (send_sub a)) <-> Sub_spec t a.
Proof.
  rewrite <- Sub_spec_correct.
  pose proof (proj1 (holds_iff _ _) (witness _ (TCS_Sub_spec_correct (send_trace t) (send_sub a)))) as h.
  rewrite <- h,holds_eq,send_Sub,(eq_via _ _ read_send_sub). reflexivity.
Qed.
Theorem checked_Sub_spec_correct (t : Trc) (a : sub) :
  ltac:(let P := type of (Sub_spec_correct t a) in
        let Q := type of (TCS_Sub_spec_correct (send_trace t) (send_sub a)) in exact (P <-> Holds Q)).
Proof. now rewrite holds_iff,holds_eq,send_Sub,(eq_via _ _ read_send_sub),Sub_spec_iff. Qed.

Lemma PC_spec_iff t a :
  Holds (TCS_PC_spec (send_trace t) (send_b a)) <-> PC_spec t a.
Proof.
  rewrite <- PC_spec_correct.
  pose proof (proj1 (holds_iff _ _) (witness _ (TCS_PC_spec_correct (send_trace t) (send_b a)))) as h.
  rewrite <- h,holds_eq,send_PC,(eq_via _ _ read_send_b). reflexivity.
Qed.
Theorem checked_PC_spec_correct (t : Trc) (a : Bexpr) :
  ltac:(let P := type of (PC_spec_correct t a) in
        let Q := type of (TCS_PC_spec_correct (send_trace t) (send_b a)) in exact (P <-> Holds Q)).
Proof. now rewrite holds_iff,holds_eq,send_PC,(eq_via _ _ read_send_b),PC_spec_iff. Qed.

Lemma post_transport t a b :
  Holds (TCS_TraceDL_post_condition (send_trace t) (send_tdl a) (send_tdl b)) <-> TraceDL.post_condition t a b.
Proof.
  unfold TCS_TraceDL_post_condition,TraceDL.post_condition.
  rewrite (forall_via _ _ send_read_val). apply forall_iff_local. intro v.
  rewrite holds_eq. pose proof (tdl_eval (TraceDL.DLImpl a (TraceDL.DLBox t b)) v) as e.
  cbn [send_tdl] in e. rewrite e.
  exact (eq_via _ _ read_send_bool _ true).
Qed.
Lemma strongest_transport t a b :
  Holds (TCS_TraceDL_strongest_post_condition (send_trace t) (send_tdl a) (send_tdl b)) <->
  TraceDL.strongest_post_condition t a b.
Proof.
  unfold TCS_TraceDL_strongest_post_condition,TraceDL.strongest_post_condition.
  rewrite (forall_via _ _ send_read_tdl). apply forall_iff_local. intro c.
  rewrite holds_imp,post_transport. apply iff_refl_impl.
  rewrite (forall_via _ _ send_read_val). apply forall_iff_local. intro v.
  rewrite holds_eq. pose proof (tdl_eval (TraceDL.DLImpl b c) v) as e.
  cbn [send_tdl] in e. rewrite e. exact (eq_via _ _ read_send_bool _ true).
Qed.
Print Assumptions strongest_transport.

Section MapComparisons.
Context {X A : Type} (e : HasEqb X) (d : TCS_HasEqb X).
Lemma generic_update (m : X -> A) x a :
  TCS_update X A d m x a = @update X A e m x a.
Proof.
  extensionality y. unfold TCS_update, update.
  pose proof (compare_eqb (fun x:X => x) (fun x:X => x) (fun x => Logic.eq_refl x)
    (@eqb X e) (@eqb_spec X e) d x y) as h. rewrite h. destruct (@eqb X e x y); reflexivity.
Qed.
Theorem checked_update_neq (m : X -> A) (x y : X) (a : A) :
  ltac:(let P := type of (@update_neq X A e m x y a) in
        let Q := type of (TCS_update_neq X A d m x y a) in exact (P <-> Holds Q)).
Proof.
  change ((x <> y -> @update X A e m x a y = m y) <->
          Holds ((Lean.eq x y -> Port.False) -> Lean.eq (TCS_update X A d m x a y) (m y))).
  rewrite !holds_imp,holds_false,!holds_eq,(generic_update m x a). reflexivity.
Qed.
End MapComparisons.
Print Assumptions checked_update_neq.

Theorem checked_if_T (b : Bexpr) (p q : Stmt) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (if_T b p q s a) in
        let Q := type of (TCS_if_T (send_b b) (send_stmt p) (send_stmt q) (send_sub s) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  pose proof (multi_correspondence (encode (If b p q),s,a) (encode p,s,BAnd a (Bapply s b))) as h.
  unfold send_cfg in h. cbn [Datatypes.fst Datatypes.snd] in h.
  rewrite <- !send_encode in h. cbn [send_stmt send_b] in h.
  rewrite <- send_Bapply in h. exact h.
Qed.
Print Assumptions checked_if_T.

Theorem checked_if_F (b : Bexpr) (p q : Stmt) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (if_F b p q s a) in
        let Q := type of (TCS_if_F (send_b b) (send_stmt p) (send_stmt q) (send_sub s) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  pose proof (multi_correspondence (encode (If b p q),s,a) (encode q,s,BAnd a (Bapply s (BNot b)))) as h.
  unfold send_cfg in h. cbn [Datatypes.fst Datatypes.snd] in h.
  rewrite <- !send_encode in h. cbn [send_stmt send_b] in h.
  rewrite <- send_Bapply in h. exact h.
Qed.
Print Assumptions checked_if_F.

Theorem checked_while_T (b : Bexpr) (p : Stmt) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (while_T b p s a) in
        let T := type of TCS_while_T in
        lazymatch T with forall _ : TCS_NonDet_Prg_assoc, forall x y z w, @?R x y z w =>
          let Q := eval cbv beta in (R (send_b b) (send_stmt p) (send_sub s) (send_b a)) in exact (P <-> Holds Q)
        end).
Proof.
  pose proof (multi_correspondence (encode (While b p),s,a) (encode (Seq p (While b p)),s,BAnd a (Bapply s b))) as h.
  unfold send_cfg in h. cbn [Datatypes.fst Datatypes.snd] in h.
  rewrite <- !send_encode in h. cbn [send_stmt send_b] in h.
  rewrite <- send_Bapply in h. exact h.
Qed.
Print Assumptions checked_while_T.

Theorem checked_while_F (b : Bexpr) (p : Stmt) (s : sub) (a : Bexpr) :
  ltac:(let P := type of (while_F b p s a) in
        let Q := type of (TCS_while_F (send_b b) (send_stmt p) (send_sub s) (send_b a)) in exact (P <-> Holds Q)).
Proof.
  pose proof (multi_correspondence (encode (While b p),s,a) (encode Skip,s,BAnd a (Bapply s (BNot b)))) as h.
  unfold send_cfg in h. cbn [Datatypes.fst Datatypes.snd] in h.
  rewrite <- !send_encode in h. cbn [send_stmt send_b] in h.
  rewrite <- send_Bapply in h. exact h.
Qed.
Print Assumptions checked_while_F.

Print Assumptions TCS_trace_correspondence.
Print Assumptions TCS_trace_correspondence_none.
Print Assumptions TCS_TraceDL_box_weakest_precond.
Print Assumptions TCS_TraceDL_diamond_weakest_precond.
Print Assumptions TCS_traces_of_correspondence.
Print Assumptions TCS_SE_complete.
Print Assumptions TCS_SE_correct.
Print Assumptions TCS_encoding_deterministic.
Print Assumptions TCS_canonical_SE_step.
Print Assumptions TCS_canonical_soundness.
Print Assumptions TCS_if_T.
Print Assumptions TCS_if_F.
Print Assumptions TCS_while_T.
Print Assumptions TCS_while_F.
Print Assumptions TCS_soundness.
Print Assumptions TCS_completeness.
Print Assumptions TCS_ProgramDL_box_weakest_precond.
Print Assumptions TCS_ProgramDL_diamond_weakest_precond.
Print Assumptions TCS_ProgramDL_arbitrary_precond.
Print Assumptions while_T.
Print Assumptions completeness.

Lemma empty_transport {X A : Type} (a : A) : TCS_empty_map X A a = @empty_map X A a.
Proof. reflexivity. Qed.
Lemma iterate_transport {X : Type} (f : X -> X) n x :
  TCS_n_fold X (send_nat n) f x = n_fold n f x.
Proof. induction n; [reflexivity|exact (f_equal f IHn)]. Qed.
Lemma lift_transport {X Y : Type} (f : X -> Y) x :
  TCS_option_lift X Y f x = send_option (fun y => y) (option_lift f x).
Proof. reflexivity. Qed.
Lemma compose_option_transport {X Y Z : Type} (f : X -> option Y) (g : Y -> option Z) x :
  TCS_option_compose X Y Z (fun y => send_option (fun z => z) (f y))
     (fun z => send_option (fun u => u) (g z)) x =
    send_option (fun z => z) (option_compose f g x).
Proof. unfold TCS_option_compose,option_compose. destruct (f x); reflexivity. Qed.

Lemma prog_iteration n p : TCS_n_fold_PSeq (send_nat n) (send_prog p) = send_prog (n_fold_PSeq n p).
Proof. induction n; [reflexivity|exact (f_equal (TCS_NonDet_Prg_PSeq (send_prog p)) IHn)]. Qed.
Lemma default_valuation : TCS_Vd = send_val Vd.
Proof. reflexivity. Qed.
Lemma inverse_transport {X : Type} (f : X -> X) (a : Ensemble X) (b : TCS_Ensemble X)
  (i : forall x, Holds (b x) <-> a x) x :
  Holds (TCS_inverse_image _ f b x) <-> inverse_image f a x.
Proof. exact (i (f x)). Qed.
Lemma family_transport {X I : Type} (a : I -> Ensemble X) (b : I -> TCS_Ensemble X)
  (i : forall n x, Holds (b n x) <-> a n x) x :
  Holds (TCS_Union_Fam _ _ b x) <-> Union_Fam a x.
Proof.
  rewrite (proj1 (holds_iff _ _) (witness _ (TCS_fam_iff _ _ _ _))),holds_exists.
  split.
  - intros [n h]. refine (@Fam_intro _ _ _ n _ _). now apply i.
  - intro h. destruct h as [n y e]. exists n. now apply i.
Qed.
Print Assumptions family_transport.
