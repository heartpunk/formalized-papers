module
public import Voogd.Trace

@[expose] public section
namespace Voogd

inductive Stmt (L : Sig) where
  | skip
  | assign : L.X → Term L → Stmt L
  | seq : Stmt L → Stmt L → Stmt L
  | ite : Form L → Stmt L → Stmt L → Stmt L
  | loop : Form L → Stmt L → Stmt L

variable {L : Sig}

structure Algebra (L : Sig) (A : Type) where
  unit : A
  single : Event L → A
  mul : A → A → A

/-- Least solution of the WHILE equations. Each loop derivation unrolls finitely. -/
inductive Den {A : Type} (M : Algebra L A) : Stmt L → A → Prop where
  | skip : Den M .skip M.unit
  | assign {x e} : Den M (.assign x e) (M.single (.assign x e))
  | seq {p q a b} : Den M p a → Den M q b → Den M (.seq p q) (M.mul a b)
  | yes {p q g a} : Den M p a → Den M (.ite g p q) (M.mul (M.single (.test g)) a)
  | no {p q g a} : Den M q a → Den M (.ite g p q) (M.mul (M.single (.test (.neg g))) a)
  | stop {g p} : Den M (.loop g p) (M.single (.test (.neg g)))
  | more {g p a} : Den M (.seq p (.loop g p)) a →
      Den M (.loop g p) (M.mul (M.single (.test g)) a)

def traces (L : Sig) : Algebra L (Trace L) := ⟨[], fun e => [e], List.append⟩
def pieces (L : Sig) : Algebra L (Piece (Store L)) := ⟨.one, atom, .seq⟩
abbrev Canon := @Den L _ (traces L)
abbrev Big := @Den L _ (pieces L)

inductive Exec : Stmt L → Store L → Store L → Prop where
  | skip {s} : Exec .skip s s
  | assign {s x e} : Exec (.assign x e) s (put s x (e.eval s))
  | seq {s u v p q} : Exec p s u → Exec q u v → Exec (.seq p q) s v
  | yes {s v p q} {g : Form L} : g.holds s → Exec p s v → Exec (.ite g p q) s v
  | no {s v p q} {g : Form L} : ¬g.holds s → Exec q s v → Exec (.ite g p q) s v
  | stop {s p} {g : Form L} : ¬g.holds s → Exec (.loop g p) s s
  | more {s v p} {g : Form L} : g.holds s → Exec (.seq p (.loop g p)) s v →
      Exec (.loop g p) s v

variable {p : Stmt L} {s v : Store L} {t : Trace L} {a : Piece (Store L)}

theorem image : Big p a ↔ ∃ t, Canon p t ∧ phi t = a := by
  simp only [phi_fold]
  constructor
  · intro h
    induction h with
    | skip => exact ⟨[], .skip, rfl⟩
    | assign => exact ⟨[_], .assign, by simp [fold, pieces]⟩
    | seq _ _ i j =>
      obtain ⟨t, ht, rfl⟩ := i
      obtain ⟨u, hu, rfl⟩ := j
      exact ⟨t ++ u, .seq ht hu, fold_append t u⟩
    | yes _ i =>
      obtain ⟨t, ht, rfl⟩ := i
      exact ⟨_ :: t, .yes ht, rfl⟩
    | no _ i =>
      obtain ⟨t, ht, rfl⟩ := i
      exact ⟨_ :: t, .no ht, rfl⟩
    | stop => exact ⟨[_], .stop, by simp [fold, pieces]⟩
    | more _ i =>
      obtain ⟨t, ht, rfl⟩ := i
      exact ⟨_ :: t, .more ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    induction ht with
    | skip => exact .skip
    | assign => simp [traces, fold]; exact .assign
    | seq _ _ i j => simp [traces, fold_append]; exact .seq i j
    | yes _ i => exact .yes i
    | no _ i => exact .no i
    | stop => simp [traces, fold]; exact .stop
    | more _ i => exact .more i

theorem concrete : Exec p s v ↔ ∃ a, Big p a ∧ a.pre s ∧ a.run s = v := by
  constructor
  · intro h
    induction h with
    | skip => exact ⟨_, .skip, trivial, rfl⟩
    | assign => exact ⟨_, .assign, trivial, rfl⟩
    | seq _ _ i j =>
      obtain ⟨a, ha, h, rfl⟩ := i
      obtain ⟨b, hb, k, rfl⟩ := j
      exact ⟨_, .seq ha hb, ⟨h, k⟩, rfl⟩
    | yes h _ i =>
      obtain ⟨a, ha, k, rfl⟩ := i
      exact ⟨_, .yes ha, ⟨h, k⟩, rfl⟩
    | no h _ i =>
      obtain ⟨a, ha, k, rfl⟩ := i
      exact ⟨_, .no ha, ⟨h, k⟩, rfl⟩
    | stop h => exact ⟨_, .stop, h, rfl⟩
    | more h _ i =>
      obtain ⟨a, ha, k, rfl⟩ := i
      exact ⟨_, .more ha, ⟨h, k⟩, rfl⟩
  · rintro ⟨a, ha, h, rfl⟩
    induction ha generalizing s with
    | skip => exact .skip
    | assign => exact .assign
    | seq _ _ i j => exact .seq (i h.1) (j h.2)
    | yes _ i => exact .yes h.1 (i h.2)
    | no _ i => exact .no h.1 (i h.2)
    | stop => exact .stop h
    | more _ i => exact .more h.1 (i h.2)

theorem trace_unique {u : Trace L} (h : Canon p t) (k : Canon p u)
    (ht : (fold t).pre s) (hu : (fold u).pre s) : t = u := by
  induction h generalizing s u with
  | skip => cases k; rfl
  | assign => cases k; rfl
  | seq _ _ i j =>
    cases k with
    | seq h₁ h₂ =>
      simp only [traces, List.append_eq, fold_append, Piece.seq] at ht hu
      obtain rfl := i h₁ ht.1 hu.1
      obtain rfl := j h₂ ht.2 hu.2
      rfl
  | yes _ i =>
    cases k with
    | yes h => rw [i h ht.2 hu.2]
    | no => exact False.elim (hu.1 ht.1)
  | no _ i =>
    cases k with
    | no h => rw [i h ht.2 hu.2]
    | yes => exact False.elim (ht.1 hu.1)
  | stop =>
    cases k with
    | stop => rfl
    | more => exact False.elim (ht.1 hu.1)
  | more _ i =>
    cases k with
    | more h => rw [i h ht.2 hu.2]
    | stop => exact False.elim (hu.1 ht.1)

theorem disjoint {b : Piece (Store L)} (ha : Big p a) (hb : Big p b)
    (h : a.pre s) (k : b.pre s) : a = b := by
  obtain ⟨t, ht, rfl⟩ := image.mp ha
  obtain ⟨u, hu, rfl⟩ := image.mp hb
  rw [phi_fold] at h k
  rw [trace_unique ht hu h k]

theorem deterministic {w : Store L} (h : Exec p s v) (k : Exec p s w) : v = w := by
  obtain ⟨a, ha, hs, rfl⟩ := concrete.mp h
  obtain ⟨b, hb, ht, rfl⟩ := concrete.mp k
  rw [disjoint ha hb hs ht]

/-- ICTAC Theorem 2. Each inhabited piece has exactly one canonical preimage. -/
theorem bijection (h : ∃ s, a.pre s) :
    Big p a ↔ ∃ t, Canon p t ∧ phi t = a ∧ ∀ u, Canon p u → phi u = a → u = t := by
  constructor
  · intro ha
    obtain ⟨t, ht, rfl⟩ := image.mp ha
    obtain ⟨s, hs⟩ := h
    refine ⟨t, ht, rfl, ?_⟩
    intro u hu e
    apply trace_unique (s := s) hu ht
    · rwa [← phi_fold, e]
    · rwa [← phi_fold]
  · rintro ⟨t, ht, e, _⟩
    exact image.mpr ⟨t, ht, e⟩

end Voogd
