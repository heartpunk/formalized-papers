module
public import TCS.Syntax
public import TCS.Utils
@[expose] public section
namespace TCS

open Trace Trc Bexpr

def denot_fun : Trc → Valuation → Option Valuation
  | TSkip,v => some v
  | TAsgn x e,v => some (update v x (Aeval v e))
  | TAsrt b,v => bif Beval v b then some v else none
  | TSeq p q,v => option_bind (denot_fun p v) (denot_fun q)

def trace_denot__S : Trc → sub × Bexpr
  | TSkip => (id_sub,BTrue)
  | TAsgn x e => (update id_sub x e,BTrue)
  | TAsrt b => (id_sub,b)
  | TSeq p q =>
    let (s,a) := trace_denot__S p
    let (t,b) := trace_denot__S q
    (compose_subs s t, BAnd a (Bapply s b))

def Sub (t : Trc) := (trace_denot__S t).1
def PC (t : Trc) := (trace_denot__S t).2

inductive Sub_spec : Trc → sub → Prop where
  | Sub_spec_empty : Sub_spec TSkip id_sub
  | Sub_spec_asrt (b) : Sub_spec (TAsrt b) id_sub
  | Sub_spec_asgn (x e) : Sub_spec (TAsgn x e) (update id_sub x e)
  | Sub_spec_seq (p q s t) : Sub_spec p s → Sub_spec q t → Sub_spec (TSeq p q) (compose_subs s t)

theorem Sub_spec_correct (t : Trc) (s : sub) : Sub t = s ↔ Sub_spec t s := by
  constructor
  · rintro rfl
    induction t with
    | TSeq p q i j => exact .Sub_spec_seq p q _ _ i j
    | _ => constructor
  · intro h
    induction h with
    | Sub_spec_seq p q s t _ _ i j => rw [← i,← j]; rfl
    | _ => rfl

theorem Sub_unit_l (t : Trc) : Sub (TSeq TSkip t) = Sub t := compose_subs_id _
theorem Sub_unit_r (t : Trc) : Sub (TSeq t TSkip) = Sub t := rfl

inductive PC_spec : Trc → Bexpr → Prop where
  | PC_spec_empty : PC_spec TSkip BTrue
  | PC_spec_asrt (b) : PC_spec (TAsrt b) b
  | PC_spec_asgn (x e) : PC_spec (TAsgn x e) BTrue
  | PC_spec_seq (p q a b) : PC_spec p a → PC_spec q b → PC_spec (TSeq p q) (BAnd a (Bapply (Sub p) b))

theorem PC_spec_correct (t : Trc) (b : Bexpr) : PC t = b ↔ PC_spec t b := by
  constructor
  · rintro rfl
    induction t with
    | TSeq p q i j => exact .PC_spec_seq p q _ _ i j
    | _ => constructor
  · intro h
    induction h with
    | PC_spec_seq p q a b _ _ i j => rw [← i,← j]; rfl
    | _ => rfl

theorem not_none_monotone (v : Valuation) (p q : Trc) (h : denot_fun (TSeq p q) v ≠ none) :
    denot_fun p v ≠ none := by intro e; apply h; rw [denot_fun,e]; rfl
theorem not_none_monotone' (v w : Valuation) (p q : Trc)
    (h : denot_fun (TSeq p q) v ≠ none) (e : denot_fun p v = some w) :
    denot_fun q w ≠ none := by rw [denot_fun,e] at h; exact h

theorem trace_sub_correct (t : Trc) (v : Valuation) (h : denot_fun t v ≠ none) :
    denot_fun t v = some (denot_sub (Sub t) v) := by
  induction t generalizing v with
  | TSkip => rfl
  | TAsgn x e => exact congrArg some (asgn_sound' v x e).symm
  | TAsrt b => cases e : Beval v b <;> simp [denot_fun,e,Sub,trace_denot__S,denot_id_sub] at h ⊢
  | TSeq p q i j =>
    have a := i v (not_none_monotone _ _ _ h)
    have c := j _ (not_none_monotone' _ _ _ _ h a)
    rw [denot_fun,a]
    change denot_fun q _ = some (denot_sub (compose_subs (Sub p) (Sub q)) v)
    rw [compose_sub_spec]; exact c

theorem trace_correspondence_aux (t : Trc) (v : Valuation) :
    denot_fun t v ≠ none ↔ Beval v (PC t) = true := by
  induction t generalizing v with
  | TSkip | TAsgn => simp [denot_fun,PC,trace_denot__S,Beval]
  | TAsrt b => cases e : Beval v b <;> simp [denot_fun,PC,trace_denot__S,e]
  | TSeq p q i j =>
    change _ ↔ Beval v (BAnd (PC p) (Bapply (Sub p) (PC q))) = true
    rw [Beval,Bool.and_eq_true,← comp_subB,← i,← j]
    constructor
    · intro h
      have k := not_none_monotone _ _ _ h
      exact ⟨k,not_none_monotone' _ _ _ _ h (trace_sub_correct _ _ k)⟩
    · rintro ⟨h,k⟩
      rw [denot_fun,trace_sub_correct _ _ h]; exact k

theorem trace_correspondence (t : Trc) (v w : Valuation) :
    denot_fun t v = some w ↔ Beval v (PC t) = true ∧ denot_sub (Sub t) v = w := by
  rw [← trace_correspondence_aux]
  constructor
  · intro h
    have k : denot_fun t v ≠ none := by rw [h]; simp
    exact ⟨k,Option.some.inj ((trace_sub_correct _ _ k).symm.trans h)⟩
  · rintro ⟨k,rfl⟩; exact trace_sub_correct _ _ k

theorem trace_correspondence_none (t : Trc) (v : Valuation) :
    denot_fun t v = none ↔ Beval v (PC t) = false := by
  simpa using not_congr (trace_correspondence_aux t v)

end TCS
