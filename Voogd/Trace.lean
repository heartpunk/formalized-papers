module

/-! Shared first-order terms over a signature with arbitrary finite arities.
The signature retains distinct operation names even when interpretations agree.
ICTAC §§2–4. -/
@[expose] public section
namespace Voogd

structure Sig where
  X : Type
  D : Type
  Op : Nat → Type
  Rel : Nat → Type
  op : {n : Nat} → Op n → (Fin n → D) → D
  rel : {n : Nat} → Rel n → (Fin n → D) → Prop
  dec : DecidableEq X

instance (L : Sig) : DecidableEq L.X := L.dec

inductive Term (L : Sig) where
  | var : L.X → Term L
  | app {n} : L.Op n → (Fin n → Term L) → Term L

inductive Form (L : Sig) where
  | top
  | atom {n} : L.Rel n → (Fin n → Term L) → Form L
  | neg : Form L → Form L
  | conj : Form L → Form L → Form L

abbrev Store (L : Sig) := L.X → L.D
abbrev Sub (L : Sig) := L.X → Term L

variable {L : Sig}

def Term.eval (s : Store L) : Term L → L.D
  | .var x => s x
  | .app f args => L.op f (fun i => (args i).eval s)

def Term.sub (σ : Sub L) : Term L → Term L
  | .var x => σ x
  | .app f args => .app f (fun i => (args i).sub σ)

def Form.holds (s : Store L) : Form L → Prop
  | .top => True
  | .atom r args => L.rel r (fun i => (args i).eval s)
  | .neg b => ¬ b.holds s
  | .conj a b => a.holds s ∧ b.holds s

def Form.sub (σ : Sub L) : Form L → Form L
  | .top => .top
  | .atom r args => .atom r (fun i => (args i).sub σ)
  | .neg b => .neg (b.sub σ)
  | .conj a b => .conj (a.sub σ) (b.sub σ)

def act (σ : Sub L) (s : Store L) : Store L := fun x => (σ x).eval s

@[simp] theorem eval_sub (σ : Sub L) (s : Store L) (e : Term L) :
    (e.sub σ).eval s = e.eval (act σ s) := by
  induction e with
  | var => rfl
  | app f args ih => simp [Term.sub, Term.eval, ih]

@[simp] theorem holds_sub (σ : Sub L) (s : Store L) (b : Form L) :
    (b.sub σ).holds s ↔ b.holds (act σ s) := by
  induction b <;> simp_all [Form.sub, Form.holds]

def put {A : Type} (m : L.X → A) (x : L.X) (v : A) : L.X → A :=
  fun y => if y = x then v else m y

@[simp] theorem act_put (σ : Sub L) (x : L.X) (e : Term L) (s : Store L) :
    act (put σ x (e.sub σ)) s = put (act σ s) x (e.eval (act σ s)) := by
  funext y
  by_cases h : y = x <;> simp [put, h, act]

inductive Event (L : Sig) where
  | assign : L.X → Term L → Event L
  | test : Form L → Event L

abbrev Trace (L : Sig) := List (Event L)

def acc : Trace L → Sub L → Sub L
  | [], σ => σ
  | .assign x e :: t, σ => acc t (put σ x (e.sub σ))
  | .test _ :: t, σ => acc t σ

def pc : Trace L → Sub L → Form L
  | [], _ => .top
  | .assign x e :: t, σ => pc t (put σ x (e.sub σ))
  | .test b :: t, σ => .conj (b.sub σ) (pc t σ)

structure Piece (S : Type) where
  run : S → S
  pre : S → Prop

namespace Piece
variable {S : Type}

def one : Piece S := ⟨id, fun _ => True⟩
def seq (a b : Piece S) : Piece S :=
  ⟨fun s => b.run (a.run s), fun s => a.pre s ∧ b.pre (a.run s)⟩
def guard (g : S → Prop) : Piece S := ⟨id, g⟩

@[simp] theorem left (a : Piece S) : one.seq a = a := by
  simp [one, seq]
@[simp] theorem right (a : Piece S) : a.seq one = a := by
  simp [one, seq]
theorem assoc (a b c : Piece S) : (a.seq b).seq c = a.seq (b.seq c) := by
  simp [seq, and_assoc]
end Piece

def atom : Event L → Piece (Store L)
  | .assign x e => ⟨fun s => put s x (e.eval s), fun _ => True⟩
  | .test b => .guard (fun s => b.holds s)

def fold : Trace L → Piece (Store L)
  | [] => .one
  | a :: t => (atom a).seq (fold t)

theorem fold_append (t u : Trace L) : fold (t ++ u) = (fold t).seq (fold u) := by
  induction t <;> simp_all [fold, Piece.assoc]

def phi (t : Trace L) : Piece (Store L) :=
  ⟨act (acc t .var), fun s => (pc t .var).holds s⟩

theorem accumulate (t : Trace L) (σ : Sub L) (s : Store L) :
    act (acc t σ) s = (fold t).run (act σ s) ∧
    ((pc t σ).holds s ↔ (fold t).pre (act σ s)) := by
  induction t generalizing σ with
  | nil => simp [acc, pc, Form.holds, fold, Piece.one]
  | cons a t ih =>
    cases a <;> simp [acc, pc, Form.holds, fold, Piece.seq, atom, Piece.guard,
      (ih _).1, (ih _).2]

theorem phi_fold (t : Trace L) : phi t = fold t := by
  unfold phi
  have h : act (Term.var (L := L)) = id := rfl
  have he := accumulate t .var
  simp only [h, id_eq] at he
  rw [show act (acc t .var) = (fold t).run from funext fun s => (he s).1,
      show (fun s => (pc t .var).holds s) = (fold t).pre from funext fun s => propext (he s).2]

/-- ICTAC Lemmas 2 and 3, including the transformer on infeasible inputs. -/
theorem phi_append (t u : Trace L) : phi (t ++ u) = (phi t).seq (phi u) := by
  simp only [phi_fold, fold_append]

end Voogd
