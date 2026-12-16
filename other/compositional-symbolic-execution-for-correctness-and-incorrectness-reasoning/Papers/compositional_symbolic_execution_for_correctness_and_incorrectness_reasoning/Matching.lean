module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Production

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- The approximation direction controls how consume treats a pure assertion. -/
inductive Mode where
  | ox
  | ux

/-- Figure 7. An incompatible UX branch is cut. -/
inductive ConsPure : Mode → PC → PC → PC → Prop where
  | ox {p q : PC} (entails : ∀ e, p e → q e) : ConsPure .ox p q p
  | ux {p q : PC} (hs : sat (fun e => p e ∧ q e)) :
      ConsPure .ux p q (fun e => p e ∧ q e)

/-- The OX abort case of consPure. -/
@[expose] def fails (p q : PC) : Prop := ∃ e, p e ∧ ¬q e

/-- Success strengthens the path and discharges the test in either mode. -/
theorem ConsPure.pass {m : Mode} {p q u : PC} {e : Env} (cp : ConsPure m p q u)
    (h : u e) : p e ∧ q e := by
  cases cp with
  | ox ent => exact ⟨h, ent _ h⟩
  | ux => exact h

/-- The output of a successful pure check remains satisfiable. -/
theorem ConsPure.sat {m : Mode} {p q u : PC} (cp : ConsPure m p q u) (h : sat p) :
    sat u := by
  cases cp with
  | ox => exact h
  | ux hs => exact hs

/-- OX coverage when the abort rule cannot fire. -/
theorem entails_of_no_failure {p q : PC} (h : ¬fails p q) :
    ∀ e, p e → q e := by
  intro e hp
  exact Classical.byContradiction (fun hn => h ⟨e, hp, hn⟩)

/-- The in-parameters used to select a matching resource. -/
inductive Key where
  | pure
  | cell (n : Nat)
  | pred (p : String) (ins : List Val)

/-- Ins, before matching outs. -/
@[expose] def Piece.key : Piece → Key
  | .pure => .pure
  | .cell n _ => .cell n
  | .pred p i _ => .pred p i

/-- The distinguished output symbols Oᵢ of the planning algorithm. -/
@[expose] def Piece.outs : Piece → List Val
  | .pure | .cell _ .freed => []
  | .cell _ (.live v) => [v]
  | .pred _ _ o => o

/-- A matching-plan instruction uses its known ins and learns a list of outs. -/
structure Instr where
  /-- Next simple assertion to consume. -/
  target : Simple
  /-- Evaluate the input key from known variables. -/
  ins : Logic → Option Key
  /-- Fresh logical names paired with expressions for their values. -/
  outputs : List (Nat × (Logic → List Val → Option Val))

/-- Names learned at this instruction. -/
@[expose] def Instr.names (i : Instr) : List Nat := i.outputs.map Prod.fst

/-- Each output is evaluated in the incoming substitution extended by the Oᵢ. -/
@[expose] def Instr.learn (i : Instr) (θ : Sub) (x : Chunk) : Sub :=
  ⟨θ.dom ++ i.names, fun e n =>
    if n ∈ θ.dom then θ.val e n
    else do
      let v ← x e
      let exp ← i.outputs.lookup n
      exp (θ.val e) v.outs⟩

/-- The static conditions on planner output in §6.1, independent of operational success. -/
@[expose] def planned : List Nat → List Instr → Prop
  | _, [] => True
  | xs, i :: l =>
    (∀ y ∈ i.names, y ∈ i.target.vars ∧ y ∉ xs) ∧ i.names.Nodup ∧
    (∀ y ∈ i.target.vars, y ∈ xs ++ i.names) ∧ planned (xs ++ i.names) l

/-- Pure assertions use a virtual unit. Cell and predicate matching enumerate actual
occurrences, even if different occurrences have identical ins. -/
inductive Pick (r : Res) : Chunk → Res → Res → Prop where
  | unit : Pick r (fun _ => some .pure) [] r
  | spatial {x f} (p : r.Perm (x :: f)) : Pick r x [x] f

variable {d : Preds} {e : Env} {r a b : Res} {i : Instr} {x : Chunk}
  {θ θ' : Sub} {s t : Sym} {m : Mode}

/-- The chosen piece can be moved to the head of the spatial resource. -/
theorem Pick.split (h : Pick r x a b) : r.Perm (a ++ b) := by
  cases h with
  | unit => exact List.Perm.refl _
  | spatial p => exact p

/-- The virtual unit denotes emp, and any other pick denotes the chosen chunk. -/
theorem Pick.mean (h : Pick r x a b) : models d e a = meaning d (x e) := by
  cases h with
  | unit => rfl
  | spatial => exact models_one _ _ _

/-- The first guard checks that the input expressions have the right types. -/
@[expose] def ready (i : Instr) (θ : Sub) : PC :=
  fun e => ∃ k, i.ins (θ.val e) = some k

/-- Branch on equality with the ins of one possible match. -/
@[expose] def branch (i : Instr) (θ : Sub) (p : PC) (x : Chunk) : PC :=
  fun e => p e ∧ ∃ v, x e = some v ∧ i.ins (θ.val e) = some v.key

/-- After learning, compare the requested contents with the matched contents. -/
@[expose] noncomputable def checkOut (i : Instr) (θ : Sub) (x : Chunk) : PC :=
  fun e => i.target.eval ((i.learn θ x).val e) = x e

/-- Figures 7 and 8. This covers pure constraints, both cell kinds, and predicates
with several ins and outs. -/
inductive Step (m : Mode) (i : Instr) (θ : Sub) (s : Sym) : Sub → Sym → Prop where
  | matched {p u x a b}
      (first : ConsPure m s.pc (ready i θ) p)
      (pick : Pick s.res x a b)
      (hs : sat (branch i θ p x))
      (last : ConsPure m (branch i θ p x) (checkOut i θ x) u) :
      Step m i θ s (i.learn θ x) ⟨s.sto, b, u⟩

/-- Failure in OX mode, including an absent cell or predicate. The no-match test
uses the negation of existence of a matching key. -/
inductive Fault (i : Instr) (θ : Sub) (s : Sym) : Prop where
  | input (h : fails s.pc (ready i θ)) : Fault i θ s
  | missing (ok : ∀ z, s.pc z → ready i θ z)
      (h : ∃ z, s.pc z ∧ ¬∃ x a b, Pick s.res x a b ∧ branch i θ s.pc x z) :
      Fault i θ s
  | output {x : Chunk} {a b : Res} (ok : ∀ z, s.pc z → ready i θ z)
      (pick : Pick s.res x a b) (h : fails (branch i θ s.pc x) (checkOut i θ x)) :
      Fault i θ s

/-- A single OX step has a branch at any input valuation unless it aborts. -/
theorem step_coverage (h : ¬ Fault i θ s) (hp : s.pc e) :
    ∃ θ' t, Step .ox i θ s θ' t ∧ t.pc e := by
  have ok := entails_of_no_failure (fun f => h (.input f))
  have ex : ∃ x a b, Pick s.res x a b ∧ branch i θ s.pc x e :=
    Classical.byContradiction fun hn => h (.missing ok ⟨e, hp, hn⟩)
  obtain ⟨x, a, b, hm, hb⟩ := ex
  have out := entails_of_no_failure (fun f => h (.output ok hm f))
  exact ⟨_, _, .matched (.ox ok) hm ⟨e, hb⟩ (.ox out), hb⟩

/-- Property 3 and the resource identity behind properties 4 and 6, for one step. -/
theorem step_sound {l : List Instr} (pl : planned θ.dom (i :: l))
    (hs : s.wf) (hw : θ.wf s.pc) (run : Step m i θ s θ' t) :
    t.sto = s.sto ∧ t.wf ∧ θ'.wf t.pc ∧ (∀ z, t.pc z → s.pc z) ∧
    θ.le θ' ∧ θ'.covers i.target.vars ∧ planned θ'.dom l ∧
    ∃ a, s.res.Perm (a ++ t.res) ∧
      ∀ z, t.pc z → models d z a = interp d (θ'.val z) i.target := by
  cases run with
  | @matched p u x a b first pick hs' last =>
    have inc : ∀ z, u z → s.pc z :=
      fun z h => (first.pass (last.pass h).1.1).1
    have matchVal : ∀ z, u z → ∃ v, i.target.eval ((i.learn θ x).val z) = some v := by
      intro z h
      obtain ⟨v, hv, _⟩ := (last.pass h).1.2
      exact ⟨v, (last.pass h).2.trans hv⟩
    refine ⟨rfl, ⟨last.sat hs', ?_⟩, ?_, inc, ?_, pl.2.2.1, pl.2.2.2, a, pick.split, ?_⟩
    · intro z h
      obtain ⟨w, wf⟩ := hs.2 z (inc z h)
      exact ⟨w, (wfc_split pick.split wf).2⟩
    · intro z h y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨v, hv⟩ := hw z (inc z h) y hy
        exact ⟨v, by simp [Instr.learn, hy, hv]⟩
      · obtain ⟨v, hv⟩ := matchVal z h
        exact Term.defined hv y (pl.1 y hy).1
    · intro y hy
      exact ⟨List.mem_append_left _ hy, fun z => by simp [Instr.learn, hy]⟩
    · intro z h
      rw [pick.mean, interp]
      exact congrArg (meaning d) (last.pass h).2.symm

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
