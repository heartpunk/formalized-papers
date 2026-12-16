module
public import TCS.Traces
@[expose] public section
namespace TCS

namespace TraceDL
open Bexpr Trace Trc

inductive DLexpr where
  | DLTrue
  | DLFalse
  | DLNot (b : DLexpr)
  | DLAnd (a b : DLexpr)
  | DLLeq (a b : Aexpr)
  | DLImpl (a b : DLexpr)
  | DLBox (t : Trc) (b : DLexpr)
open DLexpr

def DLdiamond (t : Trc) (b : DLexpr) := DLNot (DLBox t (DLNot b))

def DLapply (s : sub) : DLexpr → DLexpr
  | DLTrue => DLTrue
  | DLFalse => DLFalse
  | DLNot a => DLNot (DLapply s a)
  | DLAnd a b => DLAnd (DLapply s a) (DLapply s b)
  | DLImpl a b => DLImpl (DLapply s a) (DLapply s b)
  | DLLeq a b => DLLeq (Aapply s a) (Aapply s b)
  | DLBox t a => DLBox t (DLapply s a)

def embed : Bexpr → DLexpr
  | BTrue => DLTrue
  | BFalse => DLFalse
  | BNot a => DLNot (embed a)
  | BAnd a b => DLAnd (embed a) (embed b)
  | BImpl a b => DLImpl (embed a) (embed b)
  | BLeq a b => DLLeq a b

theorem DLapply_embed (b : Bexpr) (s : sub) : DLapply s (embed b) = embed (Bapply s b) := by
  induction b <;> simp_all [DLapply,embed,Bapply]

def DLeval (v : Valuation) : DLexpr → Bool
  | DLTrue => true
  | DLFalse => false
  | DLNot b => !(DLeval v b)
  | DLAnd a b => DLeval v a && DLeval v b
  | DLImpl a b => !(DLeval v a) || DLeval v b
  | DLLeq a b => Nat.ble (Aeval v a) (Aeval v b)
  | DLBox t b => match denot_fun t v with
    | none => true
    | some w => DLeval w b

theorem DLdiamond_charact (v : Valuation) (t : Trc) (b : DLexpr) :
    DLeval v (DLdiamond t b) = match denot_fun t v with
      | none => false
      | some w => DLeval w b := by
  cases h : denot_fun t v <;> simp [DLdiamond,DLeval,h]

theorem DLeval_diamond (v : Valuation) (t : Trc) (b : DLexpr) :
    DLeval v (DLdiamond t b) = true ↔ ∃ w, denot_fun t v = some w ∧ DLeval w b = true := by
  rw [DLdiamond_charact]; cases denot_fun t v <;> simp

theorem DLeval_embed (b : Bexpr) (v : Valuation) : DLeval v (embed b) = Beval v b := by
  induction b <;> simp_all [DLeval,embed,Beval]

theorem box_weakest_precond (t : Trc) (b : Bexpr) (v : Valuation) :
    DLeval v (DLBox t (embed b)) = DLeval v (DLImpl (embed (PC t)) (DLapply (Sub t) (embed b))) := by
  simp only [DLeval,DLapply_embed,DLeval_embed,← comp_subB]
  cases h : denot_fun t v with
  | none => simp [(trace_correspondence_none _ _).mp h]
  | some w =>
    obtain ⟨i,rfl⟩ := (trace_correspondence _ _ _).mp h
    simp [i,denot_sub]

theorem diamond_weakest_precond (t : Trc) (b : Bexpr) (v : Valuation) :
    DLeval v (DLdiamond t (embed b)) = DLeval v (DLAnd (embed (PC t)) (DLapply (Sub t) (embed b))) := by
  rw [DLdiamond_charact]
  simp only [DLeval,DLapply_embed,DLeval_embed,← comp_subB]
  cases h : denot_fun t v with
  | none => simp [(trace_correspondence_none _ _).mp h]
  | some w =>
    obtain ⟨i,rfl⟩ := (trace_correspondence _ _ _).mp h
    simp [i,denot_sub]

theorem box_skip_charact (a : DLexpr) (v : Valuation) : DLeval v (DLBox TSkip a) = DLeval v a := rfl
theorem box_asgn_charact (b : Bexpr) (x : string) (e : Aexpr) (v : Valuation) :
    DLeval v (DLBox (TAsgn x e) (embed b)) = DLeval v (DLapply (update id_sub x e) (embed b)) := by
  rw [box_weakest_precond,DLeval,DLeval_embed]; rfl
theorem box_asrt_charact (a : DLexpr) (b : Bexpr) (v : Valuation) :
    DLeval v (DLBox (TAsrt b) a) = DLeval v (DLImpl (embed b) a) := by
  cases h : Beval v b <;> simp [DLeval,denot_fun,DLeval_embed,h]
theorem box_seq_charact (a : DLexpr) (p q : Trc) (v : Valuation) :
    DLeval v (DLBox (TSeq p q) a) = DLeval v (DLBox p (DLBox q a)) := by
  simp only [DLeval,denot_fun]; cases denot_fun p v <;> rfl

def post_condition (t : Trc) (P Q : DLexpr) := ∀ v, DLeval v (DLImpl P (DLBox t Q)) = true
def strongest_post_condition (t : Trc) (P Q : DLexpr) :=
  ∀ R, post_condition t P R → ∀ v, DLeval v (DLImpl Q R) = true
end TraceDL
end TCS
