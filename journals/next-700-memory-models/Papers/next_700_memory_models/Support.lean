module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Restore

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {s : Store Expr} {t u : Sym Symbolic} {D : Model Heap Symbolic}
  {Γ : Context} {o p : Oracle} {c : Cmd} {m : Mode} {k : Outcome}

/-- Names represented by the path constraints. -/
@[expose] def names (pc : Path) := pc.flatMap (fun a => a.args.flatMap Expr.vars)

private theorem more {pc : Path} (wf : StateWF D t)
    (keep : ∀ x ∈ names t.pc, x ∈ names pc) {l : Store Expr}
    (added : ∀ x ∈ l.flatMap (fun b => b.2.vars), x ∈ names pc) :
    StateWF D {t with store := l ++ t.store, pc := pc} := by
  intro x hx
  simp only [support, List.flatMap_append, List.mem_append] at hx
  rcases hx with ((a | (b | d)) | g) | h
  · exact keep x (wf x (by simp [support, a]))
  · exact added x b
  · exact keep x (wf x (by simp [support, d]))
  · exact keep x (wf x (by simp [support, g]))
  · exact h

private theorem prefix_wf (wf : StateWF D t) (p : Path) :
    StateWF D {t with pc := p ++ t.pc} :=
  more (l := []) wf (by simp [names]; grind) (by simp)

private theorem bind {e : Expr} {x : String} {pc : Path} (wf : StateWF D t)
    (kept : ∀ y ∈ names t.pc, y ∈ names pc)
    (new : ∀ y ∈ e.vars, y ∈ names pc) :
    StateWF D {t with store := (x,e)::t.store, pc := pc} :=
  more (l := [(x,e)]) wf kept (by simpa using new)

private theorem sub_name (e : Expr) {x} (h : x ∈ (e.sub s).vars) :
    x ∈ s.flatMap (fun b => b.2.vars) := by
  induction e with
  | lit | fail => cases h
  | var y =>
    simp only [Expr.sub] at h
    induction s with
    | nil => cases h
    | cons b bs ih =>
      by_cases eq : y = b.1
      · subst y
        simp only [List.lookup, beq_self_eq_true, Option.getD_some] at h
        exact List.mem_append_left _ h
      · simp only [List.lookup, beq_eq_false_iff_ne.mpr eq] at h
        exact List.mem_append_right _ (ih h)
  | unary _ _ ih => exact ih h
  | binary _ _ _ ih jh => exact (List.mem_append.mp h).elim ih jh

private theorem same_mem {h n i k b g es} (r : SymAction h n i k b g es) : b = h := by
  cases r with
  | base a => cases a <;> rfl
  | typeFault | freed => rfl

private theorem failure_vars {h n i k b g es} (r : SymAction h n i k b g es)
    (bad : k ≠ .ok) {x} (mem : x ∈ (pack es).vars) : x ∈ i.flatMap Expr.vars := by
  cases r with
  | base a =>
    cases a with
    | hit => exact (bad rfl).elim
    | miss => simpa [pack, Expr.vars] using mem
  | typeFault => simp [pack, Expr.vars] at mem
  | freed => simpa [pack, Expr.vars] using mem

/-- Preservation of the path-support invariant of SymbolicState.v:181–185.
This is syntactic and also holds for infeasible paths. -/
theorem wf_steps (run : Steps .artifact model Γ m o t c k p u)
    (frag : Direct c) (wf : StateWF model t) : StateWF model u := by
  induction run with
  | skip => exact wf
  | @assign _ t x e =>
    apply bind wf
    · simp [names]; grind
    · intro y hy
      have mem := sub_name e (s := t.store) hy
      have old := wf y (by simp [support, mem])
      exact List.mem_append_right _ old
  | assignErr | branchErr | branchType | evalErr =>
    apply bind wf
    · simp [names, check]; grind
    · simp [Expr.vars]
  | seq _ _ ih jh => exact jh frag.2 (ih frag.1 wf)
  | seqFail _ _ ih => exact ih frag.1 wf
  | @branch _ _ _ v _ _ _ _ _ _ ih =>
    apply ih (by cases v; exact frag.2; exact frag.1)
    exact prefix_wf wf [_]
  | act step len =>
    obtain ⟨e, rfl⟩ := single_output step
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len.symm
    cases same_mem step
    apply bind wf
    · simp [names]; grind
    · intro y hy
      simp [names, defined, hy]
  | length step _ =>
    cases same_mem step
    apply bind wf
    · simp [names]; grind
    · simp [Expr.vars]
  | nonOk step bad =>
    cases same_mem step
    apply bind wf
    · simp [names]; grind
    · intro y hy
      have v := failure_vars step bad hy
      simp [names, defined, v]
  | call | callAbort | callArity | callEval | callFail | fold | foldFail | foldMissing |
      unfold | unfoldFail | foldMode | unfoldMode => exact False.elim frag

/-- Theorem 5.2 conclusion including preservation and full agreement. -/
theorem ox_wf {γ θ s a q b} (run : Run .artifact model γ s a c k q b) (frag : Direct c)
    (cov : Init t c) (wf : StateWF model t) (h : Models model θ s a t)
    (Γ : Context) (m : Mode) (o : Oracle) :
    ∃ p u η, Agree (support model t) θ η ∧ Steps .artifact model Γ m o t c k p u ∧
      StateWF model u ∧ Models model η q b u := by
  obtain ⟨_, _, step, post⟩ := ox Γ m o run frag cov h
  exact ⟨_, _, θ, fun _ _ => rfl, step, wf_steps step frag wf, post⟩

end Papers.next_700_memory_models.Supported
