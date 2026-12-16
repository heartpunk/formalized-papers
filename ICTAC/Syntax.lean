module
public import ICTAC.Expr
@[expose] public section
namespace ICTAC.While

inductive Stmt where
  | SSkip
  | SAsgn (x : string) (e : Aexpr)
  | SSeq (s1 s2 : Stmt)
  | SIf (b : Bexpr) (s1 s2 : Stmt)
  | SWhile (b : Bexpr) (s : Stmt)

open Stmt

theorem seq_discriminate1 (p q : Stmt) : p ≠ SSeq p q := by
  induction p generalizing q with
  | SSeq p q' i _ => exact fun h => i q' (SSeq.inj h).1
  | _ => intro h; contradiction

theorem seq_discriminate2 (p q : Stmt) : q ≠ SSeq p q := by
  induction q generalizing p with
  | SSeq p' q _ i => exact fun h => i p' (SSeq.inj h).2
  | _ => intro h; contradiction

def X : string := [120]
def Y : string := [121]
def Z : string := [122]

end ICTAC.While
