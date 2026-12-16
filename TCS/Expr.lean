module
@[expose] public section
namespace TCS

abbrev string := List UInt8

inductive Aexpr where
  | AConst (n : Nat)
  | AVar (x : string)
  | APlus (a1 a2 : Aexpr)

inductive Bexpr where
  | BTrue
  | BFalse
  | BNot (b : Bexpr)
  | BAnd (b1 b2 : Bexpr)
  | BImpl (b1 b2 : Bexpr)
  | BLeq (a1 a2 : Aexpr)

instance : Coe string Aexpr := ⟨Aexpr.AVar⟩
instance : Coe Nat Aexpr := ⟨Aexpr.AConst⟩
-- The authors declare this as an axiom. Its uses take it as an explicit premise.
def BAnd_assoc : Prop := ∀ a b c, Bexpr.BAnd a (.BAnd b c) = .BAnd (.BAnd a b) c
end TCS
