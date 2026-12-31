module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rewriting
public import Papers.schematic_program_proofs_with_abstract_execution.Slide

public section

namespace Papers.schematic_program_proofs_with_abstract_execution.FrameRead

/-! A test of the quantifier order in Definition 12. The bijection is chosen
after the initial state. It can match the true and false outputs of two frames
even when a read outside the frame decides which of two cells becomes true.
The prose on p. 18 requiring dependence on the right-hand side is stronger. -/

/-- Three ordinary variable locations and no heap cells. -/
abbrev Cell := Address (Option Bool) Empty Empty

/-- The variable omitted from the right-hand side. -/
@[expose] def x : Cell := .pv none

/-- First location of the two-cell frame. -/
@[expose] def y : Cell := .pv (some false)

/-- Second location of the two-cell frame. -/
@[expose] def z : Cell := .pv (some true)

private theorem cells (l : Cell) : l = x ∨ l = y ∨ l = z :=
  match l with
  | .pv none => .inl rfl
  | .pv (some false) => .inr (.inl rfl)
  | .pv (some true) => .inr (.inr rfl)
  | .field o _ => nomatch o

/-- Distinguish the three two-element masks from the five other masks. -/
@[expose] def two (r : Region Cell) : Bool :=
  if r x then r y != r z else r y && r z

/-- With exactly two cells, color x true if present. If absent, the old
value of x determines which of y and z is colored true. -/
@[expose] def color (r : Region Cell) (b : Bool) (l : Cell) : Bool :=
  if r x then decide (l = x) else if l = y then b else !b

/-- Select the cell of a given color in a mask of size two. -/
@[expose] def pick (r : Region Cell) (b c : Bool) : Cell :=
  if r x then (if c then x else if r y then y else z)
  else if c = b then y else z

private theorem codes (r : Region Cell) (b : Bool) (h : two r = true) :
    (∀ c, r (pick r b c) = true ∧ color r b (pick r b c) = c) ∧
    ∀ l, r l = true → pick r b (color r b l) = l := by
  cases hx : r x <;> cases hy : r y <;> cases hz : r z <;>
    simp [two, hx, hy, hz] at h
  all_goals
    constructor
    · rintro (_ | _) <;> cases b <;> simp [color, pick, hx, hy, hz] <;> decide
    · intro l
      rcases cells l with rfl | rfl | rfl <;> cases b <;>
        simp [color, pick, hx, hy, hz] <;> decide

private theorem sizeTwo {r : Region Cell} (a b : Cell) (ne : a ≠ b)
    (ha : r a = true) (hb : r b = true) (all : ∀ l, r l = true → l = a ∨ l = b) :
    two r = true := by
  have eq : r = fun l => decide (l = a ∨ l = b) := by
    funext l
    cases e : r l with
    | true => exact (decide_eq_true (all l e)).symm
    | false =>
      apply Eq.symm
      apply decide_eq_false
      rintro (rfl | rfl) <;> exact Bool.false_ne_true (e.symm.trans (by assumption))
  rw [eq]
  rcases cells a with rfl | rfl | rfl <;> rcases cells b with rfl | rfl | rfl <;>
    first | exact False.elim (ne rfl) | decide

private theorem carry {r q : Region Cell} (p : Pairing r q) (h : two r = true) :
    two q = true := by
  obtain ⟨hc, hi⟩ := codes r false h
  let t : Bool → {l // r l = true} := fun c => ⟨pick r false c, (hc c).1⟩
  refine sizeTwo (p.to (t false)).val (p.to (t true)).val ?_
    (p.to _).property (p.to _).property ?_
  · intro eq
    have et : t false = t true :=
      (p.left _).symm.trans ((congrArg p.back (Subtype.ext eq)).trans (p.left _))
    exact Bool.false_ne_true ((hc false).2.symm.trans
      ((congrArg (fun l => color r false l.val) et).trans (hc true).2))
  · intro l hl
    let u : {l // q l = true} := ⟨l, hl⟩
    have e : t (color r false (p.back u).val) = p.back u :=
      Subtype.ext (hi _ (p.back u).property)
    have v := congrArg Subtype.val ((p.right u).symm.trans (congrArg p.to e.symm))
    cases hh : color r false (p.back u).val <;> rw [hh] at v
    · exact .inl v
    · exact .inr v

/-- The value written to a framed cell. Smaller and larger masks write false. -/
@[expose] def paint (r : Region Cell) (s : Store Cell Bool) (l : Cell) : Bool :=
  two r && color r (s x) l

private theorem matchColors {r q : Region Cell} (p : Pairing r q) (s : Store Cell Bool) :
    ∃ f : Pairing r q, ∀ l, paint r s l.val = paint q s (f.to l).val := by
  cases h : two r with
  | false =>
    have g : two q = false := by
      cases e : two q with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true
          (h.symm.trans (carry ⟨p.back, p.to, p.right, p.left⟩ e)))
    exact ⟨p, fun l => by simp [paint, h, g]⟩
  | true =>
    have g := carry p h
    obtain ⟨ra, rb⟩ := codes r (s x) h
    obtain ⟨qa, qb⟩ := codes q (s x) g
    let f : {l // r l = true} → {l // q l = true} :=
      fun l => ⟨pick q (s x) (color r (s x) l.val), (qa _).1⟩
    let k : {l // q l = true} → {l // r l = true} :=
      fun l => ⟨pick r (s x) (color q (s x) l.val), (ra _).1⟩
    refine ⟨⟨f, k, ?_, ?_⟩, ?_⟩
    · intro l
      apply Subtype.ext
      dsimp [f, k]
      rw [(qa _).2, rb _ l.property]
    · intro l
      apply Subtype.ext
      dsimp [f, k]
      rw [(ra _).2, qb _ l.property]
    · intro l
      simp only [paint, h, g, Bool.true_and, f]
      exact (qa _).2.symm

private theorem unchanged {r : Region Cell} (s : Store Cell Bool) (v : Bool)
    (l : Cell) (hl : r l = true) :
    paint r (applyPatch (write l v) s) l = paint r s l := by
  by_cases e : x = l
  · subst l
    simp [paint, color, hl]
  · simp [paint, applyPatch, write, e]

/-- One assignable set and one argument, ignored for every interpretation of that argument. -/
@[expose] def rotate {A : Type} : Family 1 1 Cell Bool A :=
  fun fr _ s => anon s (fr 0).region (paint (fr 0).region s)

theorem legal {A : Type} : Interprets (rotate (A := A)) := by
  constructor
  · intro fr a s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false => exact .inr (by simp [rotate, anon, h])
  · rintro fr gr a s i _ ⟨p⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨f, eq⟩ := matchColors p s
    refine ⟨⟨f, ?_⟩, fun _ _ => ⟨f, ?_⟩⟩ <;> intro l <;>
      simp only [rotate, anon, l.property, (f.to l).property, ite_true]
    · exact (eq l).trans (unchanged _ _ _ (f.to l).property).symm
    · exact eq l

/-- The two disjoint frames of Example 4. -/
@[expose] def leftFrame : Region Cell := fun l => decide (l ≠ x)

/-- The second frame writes x alone. -/
@[expose] def rightFrame : Region Cell := fun l => decide (l = x)

/-- Neither argument contains an input cell. -/
@[expose] def footprint : Region Cell := fun _ => false

/-- The one argument is the value of the empty location set. -/
abbrev Input := Store {l // footprint l = true} Bool

/-- Empty initial store contents. -/
@[expose] def initial : Store Cell Bool := fun _ => false

/-- Q writes true on its one left-hand set. -/
@[expose] def setTrue : Family 1 1 Cell Bool Input := fill (fun _ => true)

open Side

/-- The dynamic left-hand name denotes the two cells. The name occurring
under value on the right denotes the empty set. -/
@[expose] def world : World (Option Bool) Empty Empty Bool
  | true => leftFrame
  | false => footprint

/-- The target update has no free program variable or heap access. The
only value subterm is the single footprint argument. -/
@[expose] def singleReads (arg : Bool) : Reads (Option Bool) Bool :=
  ⟨fun _ => False, false, fun r => r = arg⟩

/-- The argument name of the concrete target. -/
@[expose] def argName : Bool := false

/-- The syntactic summary for the argument used below. -/
@[expose] def targetReads : Reads (Option Bool) Bool := singleReads argName

/-- The only path assumption is disjointness from the named argument set. -/
def path (w : World (Option Bool) Empty Empty Bool) : Prop :=
  Apart (eval w (.variableLoc none)) (w argName)

theorem pathHolds : path world := fun _ _ => rfl

/-- Valuation of the first abstract update in the normal branch on page 31. -/
@[expose] def first (s : Store Cell Bool) : Store Cell Bool :=
  evaluate rotate (fun _ => ⟨eval world (.dynamic true), false⟩)
    (fun _ => value (world argName)) s

/-- Valuation of the second abstract update in that branch. -/
@[expose] def second (s : Store Cell Bool) : Store Cell Bool :=
  evaluate setTrue (fun _ => ⟨rightFrame, false⟩) (fun _ => value footprint) s

/-- Observe just y even though x is also a location. -/
@[expose] def relevant : Region Cell := fun l => decide (l = y)

/-- With the disjointness hypotheses of p. 31, the two third components
can differ under Definition 12. Both updates have arity one and no marked slot. -/
theorem updateSwapFails :
    Interprets (rotate (A := Input)) ∧ Interprets setTrue ∧
    Apart leftFrame rightFrame ∧ Apart leftFrame footprint ∧
    Apart rightFrame footprint ∧
    value relevant (second (first initial)) ≠ value relevant (first (second initial)) := by
  refine ⟨legal, fillLegal _, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro l hl
    exact decide_eq_false (of_decide_eq_true hl)
  · intro eq
    exact Bool.false_ne_true (congrFun eq ⟨y, rfl⟩)

/-- Two predicate interpretations separate the resulting third components,
so no choice of result sequences makes the instantiated goal true. -/
theorem normalGoalFails :
    ¬ Slide.obligation
      (some (Slide.result relevant ((none : Option Unit), second (first initial))))
      (some (Slide.result relevant ((none : Option Unit), first (second initial))))
      (fun a b => a.2 = b.2) := by
  let pos : {l // relevant l = true} := ⟨y, rfl⟩
  intro h
  obtain ⟨a, b, ha, hb, eq⟩ := h (fun a => !(a.2 pos)) (fun b => b.2 pos)
    (by rintro ⟨_, e, bad⟩; cases e; exact bad rfl)
    (by rintro ⟨_, e, bad⟩; cases e; exact bad rfl)
  rw [eq, hb] at ha
  exact Bool.false_ne_true ha

/-- Witness why the premise used by Slide.commute needs more than Definition 12. -/
theorem missingDependence :
    ¬ Slide.Effects (fun s => ((none : Option Unit), first s)) leftFrame footprint := by
  intro h
  have e := (h.2 initial (second initial) (fun _ h => (Bool.false_ne_true h).elim)).2
  exact Bool.false_ne_true (e y rfl)

theorem sideCondition :
    Irrelevant path [.variableLoc none] targetReads := by
  intro loc hl
  have e := List.mem_singleton.mp hl
  subst loc
  refine .inr ⟨?_, ?_, ?_⟩
  · intro r hr w hw l hl
    change r = argName at hr
    subst r
    exact hw l hl
  · intro _ _ h
    exact h
  · intro o
    exact nomatch o

/-- Figure 5 allows a target in Upd. The elementary write is invisible to the
syntactic read summary of P. Applying P after the write still changes y.
This witness concerns the value written to a framed location, independently
of the value retained in x by sequential composition. -/
theorem dropTwoFails :
    let before := Rewrite.around initial skip (write x true) skip
    let after := Rewrite.around initial skip skip skip
    Interprets (rotate (A := Input)) ∧
    Irrelevant path [.variableLoc none] targetReads ∧
    Rewrite.observe world targetReads before = Rewrite.observe world targetReads after ∧
    first before y = true ∧ first after y = false ∧ first before y ≠ first after y := by
  exact ⟨legal, sideCondition,
    Rewrite.dropTwo pathHolds none sideCondition
      initial skip skip true,
    rfl, rfl, Ne.symm Bool.false_ne_true⟩

/-- A patch for the unmarked update P, remembering exactly the changed cells. -/
@[expose] def action (s : Store Cell Bool) : Patch Cell Bool :=
  Rewrite.explicit footprint s (first s)

theorem actionExact (s : Store Cell Bool) :
    applyPatch (action s) s = first s ∧ Within (action s) leftFrame := by
  have h := Rewrite.expose rotate (legal (A := Input))
    (fun _ => ⟨leftFrame, false⟩) (fun _ => value footprint s) s leftFrame footprint
    (by rintro l ⟨_, hl⟩; exact hl) (by intro l h; cases h)
  exact ⟨h.1, h.2.1⟩

/-- Equation on p. 6 with the elementary write retained in both outer
parallel updates. Only the application to the target update is rewritten.
The observed cell is y, which the retained elementary write never writes. -/
theorem parallelDropFails :
    let w := write x true
    let lhs := applyPatch (par w (action (applyPatch w initial))) initial
    let rhs := applyPatch (par w (action (applyPatch skip initial))) initial
    Interprets (rotate (A := Input)) ∧ path world ∧
      Irrelevant path [.variableLoc none] targetReads ∧
      lhs = first (applyPatch w initial) ∧
      lhs x = rhs x ∧ lhs y = true ∧ rhs y = false ∧ lhs ≠ rhs := by
  refine ⟨legal, pathHolds, sideCondition, ?_, rfl, rfl, rfl,
    fun eq => Bool.false_ne_true (congrFun eq.symm y)⟩
  exact (seqToPar _ _ _).trans (actionExact _).1

end Papers.schematic_program_proofs_with_abstract_execution.FrameRead
