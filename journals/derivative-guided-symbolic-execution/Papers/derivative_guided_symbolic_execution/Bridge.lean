module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Harness

public section

namespace Papers.derivative_guided_symbolic_execution


namespace Linked.Harness

open Program

/-- On the two concrete alphabets used here, event encoding preserves and reflects
the represented traces. Off-image engine events are not tested by this relation. -/
@[expose] def Matches (r : R) (t : RE World Event) : Prop :=
  ∀ s w, t.lang (assign s) (w.map encode) ↔ r.lang s w

namespace Matches

variable {r u : R} {t v : RE World Event}

/-- Both cuts can be pulled back along a length-preserving map. -/
theorem cat (a : Matches r t) (b : Matches u v) : Matches (r.cat u) (t.cat v) := by
  intro s w
  constructor
  · rintro ⟨x, y, eq, hx, hy⟩
    obtain ⟨p, q, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
    exact ⟨p, q, rfl, (a _ _).mp hx, (b _ _).mp hy⟩
  · rintro ⟨p, q, rfl, hp, hq⟩
    exact ⟨_, _, List.map_append, (a _ _).mpr hp, (b _ _).mpr hq⟩

/-- Admit tests both constraints at exactly the same word. -/
theorem meet (a : Matches r t) (b : Matches u v) : Matches (r.meet u) (t.meet v) :=
  fun s w => and_congr (a s w) (b s w)

/-- Disjunction keeps the alternatives separate. -/
theorem alt (a : Matches r t) (b : Matches u v) : Matches (r.alt u) (t.alt v) :=
  fun s w => or_congr (a s w) (b s w)

/-- A literal consumes one encoded event. -/
theorem lit {p : Lit Inputs Call} {q : Lit World Event}
    (h : ∀ s e, q (assign s) (encode e) ↔ p s e) : Matches (.lit p) (.lit q) := by
  intro s w
  cases w with
  | nil => simp [RE.lang]
  | cons e w => cases w <;> simp [RE.lang, h]

/-- Transport each finite factor, preserving the original segmentation. -/
theorem star (a : Matches r t) : Matches r.star t.star := by
  intro s w
  rw [RE.lang, RE.lang]
  constructor
  · intro h
    generalize eq : w.map encode = u at h
    induction h generalizing w with
    | nil => simp at eq; subst w; exact .nil
    | cons hx _ ih =>
      obtain ⟨p, q, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
      exact .cons ((a s p).mp hx) (ih q rfl)
  · intro h
    induction h with
    | nil => exact .nil
    | cons hx _ ih => rw [List.map_append]; exact .cons ((a _ _).mpr hx) ih

/-- No restrictions on prehistory before the last write. -/
theorem any : Matches RE.anyEvent.star RE.anyEvent.star :=
  star (lit (fun _ _ => Iff.rfl))

end Matches

/-- Distinguish pair arguments by both projections. -/
theorem write_eq (f g : Nat) (a b c d : Const) :
    write f a b = write g c d ↔ f = g ∧ a = c ∧ b = d := by
  constructor
  · intro eq
    have h := congrArg Event.arg eq
    have fields := Const.tuple.inj h
    obtain ⟨_, same⟩ := fields
    exact ⟨congrArg Event.fn eq, congrFun (eq_of_heq same) ⟨0, by decide⟩,
      congrFun (eq_of_heq same) ⟨1, by decide⟩⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- No two distinct paper calls become the same program event. -/
theorem faithful {a b : Call} : encode a = encode b ↔ a = b := by
  cases a <;> cases b <;>
    first | solve | simp [encode, write_eq] | simp [encode, write]

/-- Transport a singleton effect. -/
theorem emit {f : Inputs → Call} {g : World → Event}
    (h : ∀ s, g (assign s) = encode (f s)) :
    Matches (event f) (.lit fun σ e => e = g σ) := by
  apply Matches.lit
  intro s e
  change encode e = g (assign s) ↔ e = f s
  rw [h, faithful]

/-- Transport Nxt.get admission. -/
theorem link {k v : World → Const} {a b : Inputs → Nat}
    (hk : ∀ s, k (assign s) = .other 0 (a s)) (hv : ∀ s, v (assign s) = .other 0 (b s)) :
    Matches (linked a b) (last 0 k v) := by
  refine (Matches.any.cat (emit (g := fun σ => write 0 (k σ) (v σ)) ?_)).cat
    (Matches.star (Matches.lit ?_))
  · intro s
    rw [hk, hv]
    rfl
  · intro s e
    cases e <;> simp [encode, write, keyOf, hk]

/-- Transport Val.get admission. -/
theorem store {k v : World → Const} {a b : Inputs → Nat}
    (hk : ∀ s, k (assign s) = .other 0 (a s)) (hv : ∀ s, v (assign s) = .other 1 (b s)) :
    Matches (stored a b) (last 1 k v) := by
  refine (Matches.any.cat (emit (g := fun σ => write 1 (k σ) (v σ)) ?_)).cat
    (Matches.star (Matches.lit ?_))
  · intro s
    rw [hk, hv]
    rfl
  · intro s e
    cases e <;> simp [encode, write, keyOf, hk]

/-- Compare the computed language against every encoded word at every assignment
of the eight example symbols, independently of the path condition. -/
theorem history_iff : Matches history result := by
  have startEq : Matches pre (RE.eps.cat (last 0 (sym 0 0) (sym 0 1))) := by
    intro s w
    have h : Matches pre (last 0 (sym 0 0) (sym 0 1)) :=
      link (fun _ => rfl) (fun _ => rfl)
    rw [← h s w]
    change SeqLang (fun l => l = []) _ _ ↔ _
    constructor
    · rintro ⟨_, _, eq, rfl, hb⟩
      rw [eq]
      exact hb
    · exact fun hw => ⟨[], _, rfl, rfl, hw⟩
  unfold history result after
  apply Matches.cat
  · apply Matches.cat
    · apply Matches.meet
      · apply Matches.cat
        · apply Matches.meet
          · apply Matches.cat
            · apply Matches.meet
              · apply Matches.cat
                · exact startEq.meet (store (fun _ => rfl) (fun _ => rfl))
                · apply Matches.lit; intro s e; exact @faithful e (.read s.n₀ s.u₀)
              · exact link (fun _ => rfl) (fun _ => rfl)
            · apply Matches.lit; intro s e; exact @faithful e (.next s.n₀ s.n₁)
          · exact store (fun _ => rfl) (fun _ => rfl)
        · apply Matches.lit; intro s e; exact @faithful e (.read s.n₁ s.u₁)
      · exact link (fun _ => rfl) (fun _ => rfl)
    · apply Matches.lit; intro s e; exact @faithful e (.next s.n₁ s.n₂)
  · apply Matches.lit; intro s e; exact @faithful e (.put s.n₀ s.n₂)

end Linked.Harness

end Papers.derivative_guided_symbolic_execution
