module
public import Voogd.While

@[expose] public section
namespace Voogd
variable {L : Sig}

/-- The empty label is the structural step from skip ; q to q. -/
inductive Step : Stmt L → Trace L → Stmt L → Prop where
  | assign {x e} : Step (.assign x e) [.assign x e] .skip
  | yes {b p q} : Step (.ite b p q) [.test b] p
  | no {b p q} : Step (.ite b p q) [.test (.neg b)] q
  | more {b p} : Step (.loop b p) [.test b] (.seq p (.loop b p))
  | stop {b p} : Step (.loop b p) [.test (.neg b)] .skip
  | skip {q} : Step (.seq .skip q) [] q
  | seq {p q r t} : Step p t r → Step (.seq p q) t (.seq r q)

inductive Path {P : Type} (R : P → Trace L → P → Prop) : P → Trace L → P → Prop where
  | refl {p} : Path R p [] p
  | cons {p q r t u} : R p t q → Path R q u r → Path R p (t ++ u) r

variable {P : Type} {R : P → Trace L → P → Prop} {t u : Trace L}

theorem Path.trans {a b c} (h : Path R a t b) (k : Path R b u c) : Path R a (t ++ u) c := by
  induction h with
  | refl => exact k
  | cons he _ ih => rw [List.append_assoc]; exact .cons he (ih k)

variable {p q r : Stmt L}
theorem liftSeq (h : Path Step p t q) (r : Stmt L) : Path Step (.seq p r) t (.seq q r) := by
  induction h with
  | refl => exact .refl
  | cons he _ ih => exact .cons (.seq he) ih

theorem prepend (h : Step p t q) (k : Canon q u) : Canon p (t ++ u) := by
  induction h generalizing u with
  | assign => cases k; exact .assign
  | yes => exact .yes k
  | no => exact .no k
  | more => exact .more k
  | stop => cases k; exact .stop
  | skip => exact .seq .skip k
  | seq _ ih =>
    cases k with
    | seq h₁ h₂ =>
      simp only [traces, List.append_eq, ← List.append_assoc]
      exact .seq (ih h₁) h₂

theorem canonical : Canon p t ↔ Path Step p t .skip := by
  constructor
  · intro h
    induction h with
    | skip => exact .refl
    | assign => exact .cons Step.assign .refl
    | seq _ _ i j => exact (liftSeq i _).trans (.cons .skip j)
    | yes _ i => exact .cons .yes i
    | no _ i => exact .cons .no i
    | stop => exact .cons Step.stop .refl
    | more _ i => exact .cons .more i
  · suffices ∀ q, Path Step p t q → q = .skip → Canon p t from fun h => this _ h rfl
    intro q h
    induction h with
    | refl => rintro rfl; exact .skip
    | cons he _ ih => intro e; exact prepend he (ih e)

structure Config (L : Sig) where
  sub : Sub L
  cond : Form L

def initial : Config L := ⟨.var, .top⟩

def advance (c : Config L) : Event L → Config L
  | .assign x e => ⟨put c.sub x (e.sub c.sub), c.cond⟩
  | .test b => ⟨c.sub, .conj c.cond (b.sub c.sub)⟩

def execute (c : Config L) (t : Trace L) := t.foldl advance c

/-- Direct reductions carry only the current substitution and condition. -/
inductive Direct (R : P → Trace L → P → Prop) :
    P → Config L → P → Config L → Prop where
  | refl {p c} : Direct R p c p c
  | cons {p q r c d t} : R p t q → Direct R q (execute c t) r d → Direct R p c r d

variable {c d : Config L}

theorem via_trace {a b : P} :
    Direct R a c b d ↔ ∃ t, Path R a t b ∧ execute c t = d := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .refl, rfl⟩
    | cons e _ ih =>
      obtain ⟨t, h, rfl⟩ := ih
      exact ⟨_, .cons e h, by simp [execute]⟩
  · rintro ⟨t, h, rfl⟩
    induction h generalizing c with
    | refl => exact .refl
    | cons e _ ih => simp only [execute, List.foldl_append]; exact .cons e ih

theorem accumulated (t : Trace L) (c : Config L) :
    (execute c t).sub = acc t c.sub ∧
    ∀ s, (execute c t).cond.holds s ↔ c.cond.holds s ∧ (pc t c.sub).holds s := by
  induction t generalizing c with
  | nil => simp [execute, acc, pc, Form.holds]
  | cons a t ih =>
    change (execute (advance c a) t).sub = _ ∧ ∀ s, (execute (advance c a) t).cond.holds s ↔ _
    rw [(ih _).1]
    cases a <;> simp [acc, pc, (ih _).2, advance, Form.holds, and_assoc]

def meaning (c : Config L) : Piece (Store L) := ⟨act c.sub, fun s => c.cond.holds s⟩

theorem execute_phi (t : Trace L) : meaning (execute initial t) = phi t := by
  have eq : (fun s => (execute initial t).cond.holds s) = fun s => (pc t .var).holds s := by
    funext s
    rw [(accumulated t initial).2]
    simp [initial, Form.holds]
  unfold meaning
  rw [eq, (accumulated t initial).1]
  rfl

theorem direct_exact {s v : Store L} : Exec p s v ↔
    ∃ c, Direct Step p initial .skip c ∧ c.cond.holds s ∧ act c.sub s = v := by
  rw [concrete]
  constructor
  · rintro ⟨a, h, hs, hv⟩
    obtain ⟨t, ht, rfl⟩ := image.mp h
    rw [← execute_phi] at hs hv
    exact ⟨_, via_trace.mpr ⟨t, canonical.mp ht, rfl⟩, hs, hv⟩
  · rintro ⟨c, h, hs, hv⟩
    obtain ⟨t, ht, rfl⟩ := via_trace.mp h
    exact ⟨_, image.mpr ⟨t, canonical.mpr ht, (execute_phi t).symm⟩, hs, hv⟩

end Voogd
