module
public import TCS.Expr
@[expose] public section
namespace TCS

namespace Trace
inductive Trc where
  | TSkip
  | TAsgn (x : string) (e : Aexpr)
  | TAsrt (b : Bexpr)
  | TSeq (t1 t2 : Trc)
end Trace

namespace NonDet
inductive Prg where
  | PSkip
  | PAsgn (x : string) (e : Aexpr)
  | PAsrt (b : Bexpr)
  | PSeq (p1 p2 : Prg)
  | PChoice (p1 p2 : Prg)
  | PStar (p : Prg)

def Prg_assoc : Prop := ∀ p q r, Prg.PSeq p (.PSeq q r) = .PSeq (.PSeq p q) r
end NonDet
open NonDet
inductive Stmt where
  | Skip
  | Asgn (x : string) (e : Aexpr)
  | Seq (s1 s2 : Stmt)
  | If (b : Bexpr) (s1 s2 : Stmt)
  | While (b : Bexpr) (s : Stmt)

def encode : Stmt → Prg
  | .Skip => .PSkip
  | .Asgn x e => .PAsgn x e
  | .Seq s t => .PSeq (encode s) (encode t)
  | .If b s t => .PChoice (.PSeq (.PAsrt b) (encode s)) (.PSeq (.PAsrt (.BNot b)) (encode t))
  | .While b s => .PSeq (.PStar (.PSeq (.PAsrt b) (encode s))) (.PAsrt (.BNot b))

end TCS
