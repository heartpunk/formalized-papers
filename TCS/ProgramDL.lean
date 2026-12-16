module
public import TCS.Programs
@[expose] public section
namespace TCS

namespace ProgramDL
open Bexpr NonDet Prg

inductive DLexpr where
  | DLTrue
  | DLFalse
  | DLNot (b : DLexpr)
  | DLAnd (a b : DLexpr)
  | DLLeq (a b : Aexpr)
  | DLImpl (a b : DLexpr)
  | DLBox (t : Prg) (b : DLexpr)
open DLexpr

def DLdiamond (t : Prg) (b : DLexpr) := DLNot (DLBox t (DLNot b))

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

def DLeval : DLexpr → Valuation → Prop
  | DLTrue => fun _ => True
  | DLFalse => fun _ => False
  | DLNot b => fun v => ¬ DLeval b v
  | DLAnd a b => fun v => DLeval a v ∧ DLeval b v
  | DLImpl a b => fun v => DLeval a v → DLeval b v
  | DLLeq a b => fun v => Nat.ble (Aeval v a) (Aeval v b) = true
  | DLBox p b => fun v => ∀ w, denot_fun_nondet p v w → DLeval b w

theorem DLeval_diamond (v : Valuation) (p : Prg) (b : DLexpr) :
    DLeval (DLdiamond p b) v ↔ ∃ w, denot_fun_nondet p v w ∧ DLeval b w := by
  classical
  change (¬ ∀ w, denot_fun_nondet p v w → ¬ DLeval b w) ↔ _
  simp [Classical.not_forall,not_imp]

theorem DLeval_embed (b : Bexpr) (v : Valuation) : DLeval (embed b) v ↔ Beval v b = true := by
  induction b with
  | BImpl a b i j =>
    change (DLeval (embed a) v → DLeval (embed b) v) ↔ ((!Beval v a) || Beval v b) = true
    rw [i,j]
    cases Beval v a
    · exact ⟨fun _ => rfl, fun _ h => Bool.noConfusion h⟩
    · exact ⟨fun h => h rfl, fun h _ => h⟩
  | BLeq => exact Iff.rfl
  | BTrue => exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | BFalse => exact ⟨False.elim, fun h => Bool.noConfusion h⟩
  | BNot a i =>
    change (¬ DLeval (embed a) v) ↔ (!Beval v a) = true
    rw [i]; cases Beval v a
    · exact ⟨fun _ => rfl, fun _ h => Bool.noConfusion h⟩
    · exact ⟨fun h => (h rfl).elim, fun h => Bool.noConfusion h⟩
  | BAnd a b i j =>
    change (DLeval (embed a) v ∧ DLeval (embed b) v) ↔ (Beval v a && Beval v b) = true
    rw [i,j,Bool.and_eq_true]

def big_conjunction (F : Ensemble Branch) (b : Bexpr) : Ensemble Valuation :=
  fun v => ∀ c, F c → DLeval (DLImpl (embed c.2) (DLapply c.1 (embed b))) v

theorem box_weakest_precond (p : Prg) (b : Bexpr) :
    DLeval (DLBox p (embed b)) = big_conjunction (denot__S p) b := by
  funext v; apply propext
  change (∀ w, denot_fun_nondet p v w → DLeval (embed b) w) ↔ ∀ c, denot__S p c → DLeval (embed c.2) v → DLeval (DLapply c.1 (embed b)) v
  simp only [DLapply_embed,DLeval_embed,← comp_subB]
  constructor
  · rintro h ⟨s,a⟩ i k
    exact h _ (SE_correct p v s a i k)
  · intro h w k
    obtain ⟨s,a,i,j,rfl⟩ := SE_complete p v w k
    exact h (s,a) i j

def big_disjunction (F : Ensemble Branch) (b : Bexpr) : Ensemble Valuation :=
  fun v => ∃ c, F c ∧ DLeval (DLAnd (embed c.2) (DLapply c.1 (embed b))) v

theorem diamond_weakest_precond (p : Prg) (b : Bexpr) :
    DLeval (DLdiamond p (embed b)) = big_disjunction (denot__S p) b := by
  funext v; apply propext
  rw [DLeval_diamond]
  change _ ↔ ∃ c, denot__S p c ∧ DLeval (embed c.2) v ∧ DLeval (DLapply c.1 (embed b)) v
  simp only [DLapply_embed,DLeval_embed,← comp_subB]
  constructor
  · rintro ⟨w,k,h⟩
    obtain ⟨s,a,i,j,rfl⟩ := SE_complete p v w k
    exact ⟨(s,a),i,j,h⟩
  · rintro ⟨⟨s,a⟩,i,j,h⟩
    exact ⟨_,SE_correct p v s a i j,h⟩

theorem arbitrary_precond (W : Ensemble Branch) (p : Prg) (b : Bexpr)
    (h : Included W (denot__S p)) :
    Included (big_disjunction W b) (DLeval (DLdiamond p (embed b))) := by
  rw [diamond_weakest_precond]
  rintro v ⟨c,i,j⟩
  exact ⟨c,h c i,j⟩
end ProgramDL
end TCS
