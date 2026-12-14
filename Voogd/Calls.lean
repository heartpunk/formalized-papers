module
public import Voogd.Trace

/-! ICTAC §5. A frame consists of globals G and the current parameter tuple U.
Callee frames are scoped, so inactive fresh names are unobservable. Arguments
are evaluated simultaneously in the caller. A call event records the binding
and a nested body trace, which is missing from the printed §5.3 rule. -/
@[expose] public section
namespace Voogd.Calls

inductive Cmd (G U N : Type) where
  | action : (G × U → G × U) → Cmd G U N
  | seq : Cmd G U N → Cmd G U N → Cmd G U N
  | branch : (G × U → Prop) → Cmd G U N → Cmd G U N → Cmd G U N
  | loop : (G × U → Prop) → Cmd G U N → Cmd G U N
  | call : N → (G × U → U) → Cmd G U N

variable {G U N : Type}
abbrev Decl (G U N : Type) := N → Cmd G U N

inductive Token (G U N : Type) where
  | action : (G × U → G × U) → Token G U N
  | test : (G × U → Prop) → Token G U N
  | call : N → (G × U → U) → List (Token G U N) → Token G U N

def enter (args : G × U → U) (s : G × U) : G × U := (s.1, args s)
def scopeCall (args : G × U → U) (a : Piece (G × U)) : Piece (G × U) :=
  ⟨fun s => ((a.run (enter args s)).1, s.2), fun s => a.pre (enter args s)⟩

inductive Run (D : Decl G U N) : Nat → Cmd G U N → G × U → G × U → Prop where
  | action {k f s} : Run D k (.action f) s (f s)
  | seq {k p q s v w} : Run D k p s v → Run D k q v w → Run D k (.seq p q) s w
  | yes {k p q s v} {b : G × U → Prop} : b s → Run D k p s v → Run D k (.branch b p q) s v
  | no {k p q s v} {b : G × U → Prop} : ¬b s → Run D k q s v → Run D k (.branch b p q) s v
  | stop {k p s} {b : G × U → Prop} : ¬b s → Run D k (.loop b p) s s
  | more {k p s v} {b : G × U → Prop} : b s → Run D k (.seq p (.loop b p)) s v →
      Run D k (.loop b p) s v
  | call {k n args s v} : Run D k (D n) (enter args s) v →
      Run D (k+1) (.call n args) s (v.1, s.2)

/-- Figure 4 decorated with traces. A zero-clock call has empty domain. -/
inductive Der (D : Decl G U N) :
    Nat → Cmd G U N → List (Token G U N) → Piece (G × U) → Prop where
  | action {k f} : Der D k (.action f) [.action f] ⟨f, fun _ => True⟩
  | seq {k p q t u a b} : Der D k p t a → Der D k q u b → Der D k (.seq p q) (t ++ u) (a.seq b)
  | yes {k p q g t a} : Der D k p t a → Der D k (.branch g p q) (.test g :: t) ((Piece.guard g).seq a)
  | no {k p q g t a} : Der D k q t a → Der D k (.branch g p q)
      (.test (fun s => ¬g s) :: t) ((Piece.guard fun s => ¬g s).seq a)
  | stop {k p g} : Der D k (.loop g p) [.test (fun s => ¬g s)] (.guard fun s => ¬g s)
  | more {k p g t a} : Der D k (.seq p (.loop g p)) t a →
      Der D k (.loop g p) (.test g :: t) ((Piece.guard g).seq a)
  | zero {n args} : Der D 0 (.call n args) [] (.guard fun _ => False)
  | call {k n args t a} : Der D k (D n) t a →
      Der D (k+1) (.call n args) [.call n args t] (scopeCall args a)

variable {D : Decl G U N} {k j : Nat} {p : Cmd G U N} {s v : G × U}
  {t u : List (Token G U N)} {a b : Piece (G × U)}

theorem clock (h : Run D k p s v) (le : k ≤ j) : Run D j p s v := by
  induction h generalizing j with
  | action => exact .action
  | seq _ _ i l => exact .seq (i le) (l le)
  | yes h _ i => exact .yes h (i le)
  | no h _ i => exact .no h (i le)
  | stop h => exact .stop h
  | more h _ i => exact .more h (i le)
  | call _ i =>
    cases j with
    | zero => contradiction
    | succ j => exact .call (i (Nat.le_of_succ_le_succ le))

theorem exact_run : Run D k p s v ↔ ∃ t a, Der D k p t a ∧ a.pre s ∧ a.run s = v := by
  constructor
  · intro h
    induction h with
    | action => exact ⟨_, _, .action, trivial, rfl⟩
    | seq _ _ i l =>
      obtain ⟨_, _, ha, h, rfl⟩ := i
      obtain ⟨_, _, hb, g, rfl⟩ := l
      exact ⟨_, _, .seq ha hb, ⟨h, g⟩, rfl⟩
    | yes h _ i =>
      obtain ⟨_, _, ha, g, rfl⟩ := i
      exact ⟨_, _, .yes ha, ⟨h, g⟩, rfl⟩
    | no h _ i =>
      obtain ⟨_, _, ha, g, rfl⟩ := i
      exact ⟨_, _, .no ha, ⟨h, g⟩, rfl⟩
    | stop h => exact ⟨_, _, .stop, h, rfl⟩
    | more h _ i =>
      obtain ⟨_, _, ha, g, rfl⟩ := i
      exact ⟨_, _, .more ha, ⟨h, g⟩, rfl⟩
    | call _ i =>
      obtain ⟨_, _, ha, g, rfl⟩ := i
      exact ⟨_, _, .call ha, g, rfl⟩
  · rintro ⟨_, _, ha, h, rfl⟩
    induction ha generalizing s with
    | action => exact .action
    | seq _ _ i l => exact .seq (i h.1) (l h.2)
    | yes _ i => exact .yes h.1 (i h.2)
    | no _ i => exact .no h.1 (i h.2)
    | stop => exact .stop h
    | more _ i => exact .more h.1 (i h.2)
    | zero => exact False.elim h
    | call _ i => exact .call (i h)

theorem unique (h : Der D k p t a) (g : Der D j p u b) (hs : a.pre s) (gs : b.pre s) :
    t = u ∧ a = b := by
  induction h generalizing j u b s with
  | action => cases g; exact ⟨rfl, rfl⟩
  | seq _ _ i l =>
    cases g with
    | seq x y =>
      obtain ⟨rfl, rfl⟩ := i x hs.1 gs.1
      obtain ⟨rfl, rfl⟩ := l y hs.2 gs.2
      exact ⟨rfl, rfl⟩
  | yes _ i =>
    cases g with
    | yes x => obtain ⟨rfl, rfl⟩ := i x hs.2 gs.2; exact ⟨rfl, rfl⟩
    | no => exact False.elim (gs.1 hs.1)
  | no _ i =>
    cases g with
    | no x => obtain ⟨rfl, rfl⟩ := i x hs.2 gs.2; exact ⟨rfl, rfl⟩
    | yes => exact False.elim (hs.1 gs.1)
  | stop =>
    cases g with
    | stop => exact ⟨rfl, rfl⟩
    | more => exact False.elim (hs gs.1)
  | more _ i =>
    cases g with
    | more x => obtain ⟨rfl, rfl⟩ := i x hs.2 gs.2; exact ⟨rfl, rfl⟩
    | stop => exact False.elim (gs hs.1)
  | zero => exact False.elim hs
  | call _ i =>
    cases g with
    | zero => exact False.elim gs
    | call x => obtain ⟨rfl, rfl⟩ := i x hs gs; exact ⟨rfl, rfl⟩

theorem stable {w} (h : Run D k p s v) (g : Run D j p s w) : v = w := by
  obtain ⟨_, _, ha, hs, rfl⟩ := exact_run.mp h
  obtain ⟨_, _, hb, gs, rfl⟩ := exact_run.mp g
  rw [(unique ha hb hs gs).2]

def interpret : List (Token G U N) → Piece (G × U)
  | [] => .one
  | .action f :: us => (Piece.mk f (fun _ => True)).seq (interpret us)
  | .test g :: us => (Piece.guard g).seq (interpret us)
  | .call _ args ts :: us => (scopeCall args (interpret ts)).seq (interpret us)

theorem interpret_append (xs ys : List (Token G U N)) :
    interpret (xs ++ ys) = (interpret xs).seq (interpret ys) := by
  induction xs with
  | nil => simp [interpret]
  | cons e _ ih => cases e <;> simp [interpret, ih, Piece.assoc]

theorem read_trace (h : Der D k p t a) (hs : a.pre s) : interpret t = a := by
  induction h generalizing s with
  | action => simp [interpret]
  | seq _ _ i l => rw [interpret_append, i hs.1, l hs.2]
  | yes _ i | no _ i | more _ i => rw [interpret, i hs.2]
  | stop => simp [interpret]
  | zero => exact False.elim hs
  | call _ i => simp [interpret, i hs]

/-- Union over finite clocks, restricted to feasible derivations. -/
theorem unbounded : (∃ k, Run D k p s v) ↔
    ∃ t, (∃ k a, Der D k p t a ∧ a.pre s) ∧ (interpret t).run s = v := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨t, a, ha, hs, rfl⟩ := exact_run.mp h
    exact ⟨t, ⟨k, a, ha, hs⟩, by rw [read_trace ha hs]⟩
  · rintro ⟨t, ⟨k, a, ha, hs⟩, rfl⟩
    exact ⟨k, exact_run.mpr ⟨t, a, ha, hs, by rw [read_trace ha hs]⟩⟩

end Voogd.Calls
