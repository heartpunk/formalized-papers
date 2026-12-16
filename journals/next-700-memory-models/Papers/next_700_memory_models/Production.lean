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

public import Papers.next_700_memory_models.Model

public section

namespace Papers.next_700_memory_models

variable {M H : Type}

/-- §§4–5.4. Assertions after substitution. Program variables have already been replaced
by their store expressions when present. Binders use their family of instances. -/
inductive Asrt where
  | emp
  | pure (p : Condition)
  | top
  | imp (a b : Asrt)
  | disj (a b : Asrt)
  | existsVal (a : Val → Asrt)
  | star (a b : Asrt)
  | res (r : Atom)
  | pred (p : Atom)

/-- Assertion satisfaction, specialized to a logical interpretation.
Pure expressions require empty memory, unlike the spatial truth assertion. -/
@[expose] def Holds (D : Model M H) (θ : Env) : Asrt → M → Prop
  | .emp, μ => μ = D.emp
  | .pure p, μ => p.holds θ ∧ μ = D.emp
  | .top, _ => True
  | .imp a b, μ => Holds D θ a μ → Holds D θ b μ
  | .disj a b, μ => Holds D θ a μ ∨ Holds D θ b μ
  | .existsVal a, μ => ∃ v, Holds D θ (a v) μ
  | .star a b, μ => ∃ x y, D.join x y μ ∧ Holds D θ a x ∧ Holds D θ b y
  | .res r, μ => r.sat D.resource θ μ
  | .pred p, μ => p.sat D.pred θ μ

/-- IProp. 4, OX soundness of production at the resource level. -/
@[expose] def ProduceResOX (D : Model M H) : Prop :=
  ∀ {θ a b w h n i u vi vu}, D.models θ b h → vals θ i = some vi →
    vals θ u = some vu → D.resource n vi vu a → D.join a b w →
    ∃ h' p, D.produceRes n i u h h' p ∧ D.models θ w h' ∧ SatPC θ p

/-- IProp. 4, UX soundness of production at the resource level. -/
@[expose] def ProduceResUX (D : Model M H) : Prop :=
  ∀ {n i u h h' p θ vi vu w}, D.produceRes n i u h h' p →
    vals θ i = some vi → vals θ u = some vu → SatPC θ p → D.models θ w h' →
    ∃ a b, D.join a b w ∧ D.resource n vi vu a ∧ D.models θ b h

/-- Footnote 6. The fragment for which production is defined. -/
inductive Producible : Asrt → Prop where
  | emp : Producible .emp
  | pure {p} : Producible (.pure p)
  | res {a} : Producible (.res a)
  | pred {a} : Producible (.pred a)
  | star {a b} : Producible a → Producible b → Producible (.star a b)
  | disj {a b} : Producible a → Producible b → Producible (.disj a b)
  | existsVal {a} : (∀ v, Producible (a v)) → Producible (.existsVal a)

/-- All actual parameters must evaluate, even after a later update removes a chunk. -/
@[expose] def Atom.dom (r : Atom) : Path := [defined r.ins, defined r.outs]

/-- Satisfaction of the parameter guards. -/
theorem atom_dom_iff {r : Atom} {θ : Env} : SatPC θ r.dom ↔
    (∃ i, vals θ r.ins = some i) ∧ (∃ u, vals θ r.outs = some u) := by
  simp [SatPC, Atom.dom, or_imp, forall_and, defined_iff]

/-- Production. Existentials branch over ground witnesses, so no new free variable is
needed here. This realizes the existential semantics without fixing a witness in advance. -/
inductive Produce (D : Model M H) : Asrt → Sym H → Sym H → Prop where
  | emp {t} : Produce D .emp t t
  | pure {p t} : Produce D (.pure p) t {t with pc := p :: t.pc}
  | res {a : Atom} {t : Sym H} {h p} :
      D.produceRes a.name a.ins a.outs t.mem h p →
      Produce D (.res a) t {t with mem := h, pc := p ++ a.dom ++ t.pc}
  | pred {a t} : Produce D (.pred a) t {t with preds := a :: t.preds}
  | star {a b t v u} : Produce D a t v → Produce D b v u → Produce D (.star a b) t u
  | left {a b t u} : Produce D a t u → Produce D (.disj a b) t u
  | right {a b t u} : Produce D b t u → Produce D (.disj a b) t u
  | existsVal {a : Val → Asrt} {v t u} :
      Produce D (a v) t u → Produce D (.existsVal a) t u

variable {D : Model M H} {θ : Env} {s : Store Val} {t u : Sym H} {a : Asrt} {x f w : M}

/-- Adding a single guard is conjunction. -/
theorem satPC_cons {p : Condition} {q : Path} :
    SatPC θ (p :: q) ↔ p.holds θ ∧ SatPC θ q := by
  simp [SatPC, or_imp, forall_and]

/-- Lemma 5.1, OX production. The original interpretation itself witnesses the required
agreement on the free variables of the frame. -/
theorem produce_ox (ox : ProduceResOX D) (ha : Producible a)
    (h : Holds D θ a x) (m : Models D θ s f t) (j : D.join x f w) :
    ∃ u, Produce D a t u ∧ Models D θ s w u := by
  induction ha generalizing x f w t with
  | emp =>
    change x = D.emp at h
    subst x
    have eq := D.unique j (D.unit f)
    subst w
    exact ⟨_, .emp, m⟩
  | pure =>
    obtain ⟨hp, rfl⟩ := h
    have eq := D.unique j (D.unit f)
    subst w
    exact ⟨_, .pure, m.1, satPC_cons.mpr ⟨hp, m.2.1⟩, m.2.2⟩
  | res =>
    obtain ⟨hs, hc, b, c, k, hb, hpred⟩ := m
    obtain ⟨i, u, hi, hu, hr⟩ := h
    obtain ⟨xb, jb, jw⟩ := D.unassoc k j
    obtain ⟨h', p, hp, hx, ht⟩ := ox hb hi hu hr jb
    exact ⟨_, .res hp, hs, satPC_append.mpr
      ⟨satPC_append.mpr ⟨ht, atom_dom_iff.mpr ⟨⟨i, hi⟩, ⟨u, hu⟩⟩⟩, hc⟩, xb, c, jw, hx, hpred⟩
  | pred =>
    obtain ⟨hs, hc, b, c, k, hb, hpred⟩ := m
    obtain ⟨xc, jc, jw⟩ := D.swap k j
    exact ⟨_, .pred, hs, hc, b, xc, jw, hb, x, c, jc, h, hpred⟩
  | star _ _ ih₁ ih₂ =>
    obtain ⟨l, r, k, hl, hr⟩ := h
    obtain ⟨lf, jl, jw⟩ := D.assoc (D.comm k) j
    obtain ⟨v, p, hv⟩ := ih₁ hl m jl
    obtain ⟨u, q, hu⟩ := ih₂ hr hv jw
    exact ⟨u, .star p q, hu⟩
  | disj _ _ ih₁ ih₂ =>
    rcases h with hl | hr
    · obtain ⟨u, p, hu⟩ := ih₁ hl m j
      exact ⟨u, .left p, hu⟩
    · obtain ⟨u, p, hu⟩ := ih₂ hr m j
      exact ⟨u, .right p, hu⟩
  | existsVal _ ih =>
    obtain ⟨v, hv⟩ := h
    obtain ⟨u, p, hu⟩ := ih v hv m j
    exact ⟨u, .existsVal p, hu⟩

/-- Lemma 5.1, UX production. Every resulting heap splits back into an assertion model
and a model of the original state. -/
theorem produce_ux (ux : ProduceResUX D) (run : Produce D a t u) (m : Models D θ s w u) :
    ∃ x f, D.join x f w ∧ Holds D θ a x ∧ Models D θ s f t := by
  induction run generalizing w with
  | emp => exact ⟨_, _, D.unit w, rfl, m⟩
  | pure =>
    obtain ⟨hp, hc⟩ := satPC_cons.mp m.2.1
    exact ⟨_, _, D.unit w, ⟨hp, rfl⟩, m.1, hc, m.2.2⟩
  | res hp =>
    obtain ⟨hs, hpc, y, c, j, hy, hc⟩ := m
    obtain ⟨h₁, h₂⟩ := satPC_append.mp hpc
    obtain ⟨ht, hd⟩ := satPC_append.mp h₁
    obtain ⟨⟨i, hi⟩, ⟨o, ho⟩⟩ := atom_dom_iff.mp hd
    obtain ⟨x, b, k, hr, hb⟩ := ux hp hi ho ht hy
    obtain ⟨f, jf, jw⟩ := D.assoc k j
    exact ⟨x, f, jw, ⟨i, o, hi, ho, hr⟩, hs, h₂, b, c, jf, hb, hc⟩
  | pred =>
    obtain ⟨hs, hpc, b, y, j, hb, x, c, k, hx, hc⟩ := m
    obtain ⟨f, jf, jw⟩ := D.swap k j
    exact ⟨x, f, jw, hx, hs, hpc, b, c, jf, hb, hc⟩
  | star _ _ ih₁ ih₂ =>
    obtain ⟨r, v, k, hr, hv⟩ := ih₂ m
    obtain ⟨l, f, j, hl, hf⟩ := ih₁ hv
    obtain ⟨rl, jrl, jw⟩ := D.unassoc j k
    exact ⟨rl, f, jw, ⟨l, r, D.comm jrl, hl, hr⟩, hf⟩
  | left _ ih =>
    obtain ⟨x, f, j, h, m⟩ := ih m
    exact ⟨x, f, j, Or.inl h, m⟩
  | right _ ih =>
    obtain ⟨x, f, j, h, m⟩ := ih m
    exact ⟨x, f, j, Or.inr h, m⟩
  | existsVal _ ih =>
    obtain ⟨x, f, j, h, m⟩ := ih m
    exact ⟨x, f, j, ⟨_, h⟩, m⟩

end Papers.next_700_memory_models
