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

public import Papers.next_700_memory_models.Production

public section

namespace Papers.next_700_memory_models

variable {M H : Type}

/-- IProp. 4. A successful read only needs to split the input when its required condition
holds. The universal abort side condition ranges over all results of the resource operation. -/
@[expose] def ConsumeResOX (D : Model M H) : Prop :=
  ∀ {m o r i h θ x vs}, m ≠ Mode.ux →
    (∀ ok (q : Read H), D.consumeRes m o r i h ok q →
      (SatPC θ q.required → ∃ y, SatPC θ q.added ∧ D.models θ y q.mem) → ok = true) →
    D.models θ x h → vals θ i = some vs →
    ∃ q us, D.consumeRes m o r i h true q ∧ (SatPC θ q.required →
      ∃ a b, vals θ q.out = some us ∧ D.resource r vs us a ∧ D.models θ b q.mem ∧
        D.join a b x ∧ SatPC θ q.added)

/-- IProp. 4. UX consumption reconstructs the required guard as well as the input heap. -/
@[expose] def ConsumeResUX (D : Model M H) : Prop :=
  ∀ {m o r i h q θ vs us a b w}, D.consumeRes m o r i h true q →
    vals θ i = some vs → vals θ q.out = some us → SatPC θ q.added →
    D.models θ b q.mem → D.resource r vs us a → D.join a b w →
    SatPC θ q.required ∧ D.models θ w h

/-- Evaluate a vector packaged as an expression. -/
theorem pack_eval (θ : Env) (es : List Expr) :
    (pack es).eval θ = (vals θ es).map Val.vec := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [pack, Expr.eval, ih]
    unfold vals
    rw [List.mapM_cons]
    cases e.eval θ <;> cases es.mapM (Expr.eval θ) <;> rfl

/-- Parameter equality also checks definedness of both vectors. -/
@[expose] def matchesArgs (xs ys : List Expr) : Condition :=
  ⟨[pack xs, pack ys], fun vs => ∃ v, vs = [some (.vec v), some (.vec v)]⟩

/-- The matching condition ensures both vectors return exactly the same values. -/
theorem matches_iff {θ : Env} {xs ys : List Expr} :
    (matchesArgs xs ys).holds θ ↔
    ∃ v, vals θ xs = some v ∧ vals θ ys = some v := by
  simp only [Condition.holds, matchesArgs, List.map_cons, List.map_nil, pack_eval]
  cases vals θ xs <;> cases vals θ ys <;> simp

/-- Single conjunct in a path. -/
theorem satPC_one {θ : Env} {p : Condition} : SatPC θ [p] ↔ p.holds θ := by
  simp [SatPC]

/-- A resource read before matching the returned out-parameters. -/
@[expose] def residual (t : Sym H) (q : Read H) : Sym H :=
  { t with mem := q.mem, pc := q.added ++ t.pc }

/-- Fig. 2. An abort reports the pre-consumption state. In the successful case
the implication is checked against the full state, then the second guard is retained. -/
inductive ConsumeOne (D : Model M H) (m : Mode) (o : Oracle) (r : String)
    (i : List Expr) (t : Sym H) : Bool → Oracle → List Expr → Sym H → Prop where
  | invalid : ¬ Implies D t [defined i] → m ≠ .ux → ConsumeOne D m o r i t false o [] t
  | abort {q} : D.consumeRes m o r i t.mem false q →
      ConsumeOne D m o r i t false q.next q.out t
  | guard {q} : D.consumeRes m o r i t.mem true q → ¬ Implies D t q.required →
      ConsumeOne D m o r i t false q.next q.out t
  | success {q} : D.consumeRes m o r i t.mem true q → Implies D t q.required →
      ConsumeOne D m o r i t true q.next q.out (residual t q)

variable {D : Model M H} {m : Mode} {o o' : Oracle} {r : String} {i u : List Expr}
  {θ : Env} {s : Store Val} {t f : Sym H} {x y w : M}

/-- Lift the resource OX property to states, framing the predicate heap. -/
theorem consume_one_ox (ox : ConsumeResOX D) (hm : m ≠ .ux)
    (safe : ∀ o' u f, ConsumeOne D m o r i t false o' u f → ¬ SAT D f)
    (h : Models D θ s w t) :
    ∃ o' u f x y, ConsumeOne D m o r i t true o' u f ∧ D.join x y w ∧
      Atom.sat ⟨r, i, u⟩ D.resource θ x ∧ Models D θ s y f := by
  have sat : SAT D t := ⟨θ, s, w, h⟩
  have good : Implies D t [defined i] := Classical.byContradiction fun bad =>
    safe _ _ _ (.invalid bad hm) sat
  obtain ⟨vi, hi⟩ := defined_iff.mp (satPC_one.mp (good _ _ _ h))
  have ok : ∀ ok q, D.consumeRes m o r i t.mem ok q →
      (SatPC θ q.required → ∃ y, SatPC θ q.added ∧ D.models θ y q.mem) → ok = true := by
    rintro (_ | _) q hq _
    · exact (safe _ _ _ (.abort hq) sat).elim
    · rfl
  obtain ⟨a, b, j, ha, hb⟩ := h.2.2
  obtain ⟨q, u, hq, hx⟩ := ox hm ok ha hi
  have guard : Implies D t q.required := Classical.byContradiction fun bad =>
    safe _ _ _ (.guard hq bad) sat
  obtain ⟨x, z, hu, hr, hz, jx, hp⟩ := hx (guard _ _ _ h)
  obtain ⟨y, jy, jw⟩ := D.assoc jx j
  exact ⟨_, _, _, x, y, .success hq guard, jw, ⟨vi, u, hi, hu, hr⟩,
    h.1, satPC_append.mpr ⟨hp, h.2.1⟩, z, b, jy, hz, hb⟩

/-- Lift the resource UX property. The frame is recovered from the smaller state. -/
theorem consume_one_ux (ux : ConsumeResUX D) (run : ConsumeOne D m o r i t true o' u f)
    (a : Atom.sat ⟨r, i, u⟩ D.resource θ x)
    (h : Models D θ s y f) (j : D.join x y w) : Models D θ s w t := by
  cases run with
  | success hq _ =>
    obtain ⟨vi, vu, hi, hu, hr⟩ := a
    obtain ⟨b, c, k, hb, hc⟩ := h.2.2
    obtain ⟨p, q⟩ := satPC_append.mp h.2.1
    obtain ⟨xb, jb, jw⟩ := D.unassoc k j
    exact ⟨h.1, q, xb, c, jw, (ux hq hi hu p hb hr jb).2, hc⟩

/-- Select a predicate by oracle, retaining a matching condition for backward reasoning. -/
@[expose] def PickPred (D : Model M H) (m : Mode) (o : Oracle) (t : Sym H)
    (r : String) (i : List Expr) (a : Atom) (rest : List Atom) : Prop :=
  t.preds[o 0 % t.preds.length]? = some a ∧ t.preds.Perm (a :: rest) ∧
    a.name = r ∧ (m ≠ .ux → Implies D t [matchesArgs i a.ins])

/-- Consume a predicate chunk in the multiset. -/
@[expose] def dropPred (t : Sym H) (i : List Expr) (a : Atom) (rest : List Atom) : Sym H :=
  { t with preds := rest, pc := matchesArgs i a.ins :: t.pc }

variable {a : Atom} {rest : List Atom}

/-- The predicate part of the OX split. -/
theorem pick_ox (hm : m ≠ .ux) (pick : PickPred D m o t r i a rest)
    (h : Models D θ s w t) :
    ∃ x y, D.join x y w ∧ Atom.sat ⟨r, i, a.outs⟩ D.pred θ x ∧
      Models D θ s y (dropPred t i a rest) := by
  obtain ⟨_, perm, rfl, good⟩ := pick
  have pc := satPC_one.mp (good hm _ _ _ h)
  obtain ⟨v, hi, hv⟩ := matches_iff.mp pc
  obtain ⟨b, c, k, hb, hc⟩ := h.2.2
  obtain ⟨x, z, j, ⟨v', u, hv', hu, hr⟩, hz⟩ := bag_perm perm hc
  have eq := Option.some.inj (hv.symm.trans hv')
  subst v'
  obtain ⟨y, jy, jw⟩ := D.swap j k
  exact ⟨x, y, jw, ⟨v, u, hi, hu, hr⟩,
    h.1, satPC_cons.mpr ⟨pc, h.2.1⟩, b, z, jy, hb, hz⟩

/-- The predicate part of the UX reconstruction. -/
theorem pick_ux (pick : PickPred D m o t r i a rest)
    (pa : Atom.sat ⟨r, i, a.outs⟩ D.pred θ x)
    (h : Models D θ s y (dropPred t i a rest)) (j : D.join x y w) :
    Models D θ s w t := by
  obtain ⟨_, perm, rfl, _⟩ := pick
  obtain ⟨p, q⟩ := satPC_cons.mp h.2.1
  obtain ⟨v, hi, hv⟩ := matches_iff.mp p
  obtain ⟨v', u, hv', hu, hr⟩ := pa
  have eq := Option.some.inj (hi.symm.trans hv')
  subst v'
  obtain ⟨b, z, k, hb, hz⟩ := h.2.2
  obtain ⟨c, jc, jw⟩ := D.swap k j
  exact ⟨h.1, q, b, c, jw, hb, bag_perm perm.symm ⟨x, z, jc, ⟨v, u, hv, hu, hr⟩, hz⟩⟩

end Papers.next_700_memory_models
