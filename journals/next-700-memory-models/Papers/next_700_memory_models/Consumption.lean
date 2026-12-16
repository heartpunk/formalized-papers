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

public import Papers.next_700_memory_models.Read

public section

namespace Papers.next_700_memory_models

/-- A tree of newly learned symbolic out-parameters. The tree follows the assertion
syntax, so distinct output binders do not overwrite each other. -/
inductive Answer where
  | empty
  | values (vs : List Expr)
  | pair (left right : Answer)

/-- Matching plan after applying the initial substitution. `want` instantiates the
output pattern using the expressions just learned. The second conjunct can refer to
the output substitution of the first. Existentials have a proposed witness. -/
inductive Plan where
  | emp
  | pure (p : Condition)
  | res (name : String) (ins : List Expr) (want : List Expr → List Expr)
  | pred (name : String) (ins : List Expr) (want : List Expr → List Expr)
  | star (first : Plan) (next : Answer → Plan)
  | existsVal (w : Val) (body : Val → Plan)

/-- Apply the output substitution to the assertion. Ill-shaped answers never arise
on successful consumption. -/
@[expose] def Plan.inst : Plan → Answer → Asrt
  | .emp, _ => .emp
  | .pure p, _ => .pure p
  | .res r i f, .values u => .res ⟨r, i, f u⟩
  | .pred r i f, .values u => .pred ⟨r, i, f u⟩
  | .star p q, .pair l r => .star (p.inst l) ((q l).inst r)
  | .existsVal _ a, z => .existsVal (fun v => (a v).inst z)
  | _, _ => .pure ⟨[], fun _ => False⟩

variable {M H : Type}

/-- In OX and exact modes the check must follow from the current state. UX may
discard the unmatched branch. All three retain the guard in the path condition. -/
@[expose] def CanCheck (D : Model M H) (m : Mode) (t : Sym H) (p : Condition) : Prop :=
  m ≠ .ux → Implies D t [p]

/-- Append one conjunct to a symbolic state. -/
@[expose] def check (t : Sym H) (p : Condition) : Sym H := {t with pc := p :: t.pc}

/-- §5.4. Consumption and its abort paths. A Boolean result means ok or abort.
Existential consumption is OX only, as in footnote 6. -/
inductive Consume (D : Model M H) (m : Mode) :
    Plan → Oracle → Sym H → Bool → Oracle → Sym H → Answer → Prop where
  | emp {o t} : Consume D m .emp o t true o t .empty
  | pure {o t p} : CanCheck D m t p →
      Consume D m (.pure p) o t true o (check t p) .empty
  | pureFail {o t p} : ¬ CanCheck D m t p →
      Consume D m (.pure p) o t false o t .empty
  | res {r i f o t o' u v} :
      ConsumeOne D m o r i t true o' u v → CanCheck D m v (matchesArgs (f u) u) →
      Consume D m (.res r i f) o t true o' (check v (matchesArgs (f u) u)) (.values u)
  | resFail {r i f o t o' u v} : ConsumeOne D m o r i t false o' u v →
      Consume D m (.res r i f) o t false o' v .empty
  | resMismatch {r i f o t o' u v} :
      ConsumeOne D m o r i t true o' u v → ¬ CanCheck D m v (matchesArgs (f u) u) →
      Consume D m (.res r i f) o t false o' v .empty
  | pred {r i f o t a rest} : PickPred D m o t r i a rest →
      CanCheck D m (dropPred t i a rest) (matchesArgs (f a.outs) a.outs) →
      Consume D m (.pred r i f) o t true (shift o)
        (check (dropPred t i a rest) (matchesArgs (f a.outs) a.outs)) (.values a.outs)
  | predFail {r i f o t} : (¬ ∃ a rest, PickPred D m o t r i a rest) →
      Consume D m (.pred r i f) o t false (shift o) t .empty
  | predMismatch {r i f o t a rest} : PickPred D m o t r i a rest →
      ¬ CanCheck D m (dropPred t i a rest) (matchesArgs (f a.outs) a.outs) →
      Consume D m (.pred r i f) o t false (shift o) (dropPred t i a rest) .empty
  | star {p q o t o₁ v l ok o₂ u r} : Consume D m p o t true o₁ v l →
      Consume D m (q l) o₁ v ok o₂ u r →
      Consume D m (.star p q) o t ok o₂ u (.pair l r)
  | starFail {p q o t o' u z} : Consume D m p o t false o' u z →
      Consume D m (.star p q) o t false o' u .empty
  | existsVal {w a o t ok o' u z} : m = .ox → Consume D m (a w) o t ok o' u z →
      Consume D m (.existsVal w a) o t ok o' u z
  | unsupported {w a o t} : m ≠ .ox →
      Consume D m (.existsVal w a) o t false o t .empty

variable {D : Model M H} {m : Mode} {o o' : Oracle} {t u : Sym H} {θ : Env} {s : Store Val}
  {p : Plan} {z : Answer} {w x y : M}

/-- Exclude satisfiable aborts, including those after a partial consumption. -/
@[expose] def SafeConsume (D : Model M H) (m : Mode) (p : Plan)
    (o : Oracle) (t : Sym H) : Prop :=
  ∀ o' u z, Consume D m p o t false o' u z → ¬ SAT D u

/-- A modeled state supplies SAT evidence for the OX side condition. -/
theorem Models.sat (h : Models D θ s w t) : SAT D t := ⟨θ, s, w, h⟩

/-- A guarded state has exactly the models of its input satisfying the guard. -/
theorem models_check {g : Condition} :
    Models D θ s w (check t g) ↔ g.holds θ ∧ Models D θ s w t := by
  simp only [Models, check, satPC_cons]
  exact ⟨fun ⟨hs, ⟨hg, hp⟩, hx⟩ => ⟨hg, hs, hp, hx⟩,
    fun ⟨hg, hs, hp, hx⟩ => ⟨hs, ⟨hg, hp⟩, hx⟩⟩

/-- Equal evaluated outputs are interchangeable for either kind of chunk. -/
theorem match_atom {r : String} {i a b : List Expr}
    {R : String → List Val → List Val → M → Prop} (h : (matchesArgs a b).holds θ) :
    Atom.sat ⟨r, i, a⟩ R θ x ↔ Atom.sat ⟨r, i, b⟩ R θ x := by
  obtain ⟨v, ha, hb⟩ := matches_iff.mp h
  simp only [Atom.sat, ha, hb]

/-- Lemma 5.1, OX consumption. The formula tested on the extracted heap uses the
actual output substitution learned by this derivation. -/
theorem consume_ox (ox : ConsumeResOX D) (hm : m ≠ .ux)
    (safe : SafeConsume D m p o t) (h : Models D θ s w t) :
    ∃ o' u z x y, Consume D m p o t true o' u z ∧ D.join x y w ∧
      Holds D θ (p.inst z) x ∧ Models D θ s y u := by
  induction p generalizing o t w with
  | emp => exact ⟨_, _, _, _, _, .emp, D.unit w, rfl, h⟩
  | pure g =>
    have good : CanCheck D m t g := Classical.byContradiction fun bad =>
      safe _ _ _ (.pureFail bad) h.sat
    have hp := satPC_one.mp (good hm _ _ _ h)
    exact ⟨_, _, _, _, _, .pure good, D.unit w, ⟨hp, rfl⟩, models_check.mpr ⟨hp, h⟩⟩
  | res r i f =>
    obtain ⟨o', v, u, x, y, run, j, hx, hy⟩ := consume_one_ox ox hm
      (fun _ _ _ k => safe _ _ _ (.resFail k)) h
    have good : CanCheck D m u (matchesArgs (f v) v) := Classical.byContradiction fun bad =>
      safe _ _ _ (.resMismatch run bad) hy.sat
    have hp := satPC_one.mp (good hm _ _ _ hy)
    exact ⟨_, _, _, x, y, .res run good, j, (match_atom hp).mpr hx, models_check.mpr ⟨hp, hy⟩⟩
  | pred r i f =>
    have ex : ∃ a rest, PickPred D m o t r i a rest := Classical.byContradiction fun bad =>
      safe _ _ _ (.predFail bad) h.sat
    obtain ⟨a, rest, pick⟩ := ex
    obtain ⟨x, y, j, hx, hy⟩ := pick_ox hm pick h
    have good : CanCheck D m (dropPred t i a rest) (matchesArgs (f a.outs) a.outs) :=
      Classical.byContradiction fun bad => safe _ _ _ (.predMismatch pick bad) hy.sat
    have hp := satPC_one.mp (good hm _ _ _ hy)
    exact ⟨_, _, _, x, y, .pred pick good, j, (match_atom hp).mpr hx, models_check.mpr ⟨hp, hy⟩⟩
  | star _ _ ih₁ ih₂ =>
    obtain ⟨o₁, v, l, a, bc, k, ja, ha, hv⟩ :=
      ih₁ (fun _ _ _ bad => safe _ _ _ (.starFail bad)) h
    obtain ⟨o₂, u, r, b, c, n, jb, hb, hu⟩ :=
      ih₂ l (fun _ _ _ bad => safe _ _ _ (.star k bad)) hv
    obtain ⟨ab, jab, jw⟩ := D.unassoc jb ja
    exact ⟨_, _, _, ab, c, .star k n, jw, ⟨a, b, jab, ha, hb⟩, hu⟩
  | existsVal v _ ih =>
    have mo : m = .ox := Classical.byContradiction fun bad =>
      safe _ _ _ (.unsupported bad) h.sat
    obtain ⟨o', u, z, x, y, run, j, hx, hy⟩ :=
      ih v (fun _ _ _ bad => safe _ _ _ (.existsVal mo bad)) h
    exact ⟨_, _, _, x, y, .existsVal mo run, j, ⟨v, hx⟩, hy⟩

/-- Lemma 5.1, UX consumption. No no-abort hypothesis is needed in this direction. -/
theorem consume_ux (ux : ConsumeResUX D) (hm : m ≠ .ox)
    (run : Consume D m p o t true o' u z)
    (a : Holds D θ (p.inst z) x) (h : Models D θ s y u) (j : D.join x y w) :
    Models D θ s w t := by
  induction p generalizing o t o' u z x y w with
  | emp =>
    cases run
    change x = D.emp at a
    subst x
    have eq := D.unique j (D.unit y)
    subst w
    exact h
  | pure =>
    cases run
    obtain ⟨_, rfl⟩ := a
    have eq := D.unique j (D.unit y)
    subst w
    exact (models_check.mp h).2
  | res =>
    cases run with
    | res read _ =>
      obtain ⟨hp, hu⟩ := models_check.mp h
      exact consume_one_ux ux read ((match_atom hp).mp a) hu j
  | pred =>
    cases run with
    | pred pick _ =>
      obtain ⟨hp, hu⟩ := models_check.mp h
      exact pick_ux pick ((match_atom hp).mp a) hu j
  | star _ _ ih₁ ih₂ =>
    cases run with
    | star k n =>
      obtain ⟨l, r, jlr, hl, hr⟩ := a
      obtain ⟨ry, jy, jw⟩ := D.assoc jlr j
      exact ih₁ k hl (ih₂ _ n hr h jy) jw
  | existsVal =>
    cases run with
    | existsVal mo _ => exact (hm mo).elim

end Papers.next_700_memory_models
