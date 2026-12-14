module
@[expose] public section
namespace ICTAC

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
  | BLeq (a1 a2 : Aexpr)

instance : Coe string Aexpr := ⟨Aexpr.AVar⟩
instance : Coe Nat Aexpr := ⟨Aexpr.AConst⟩
end ICTAC
