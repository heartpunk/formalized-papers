module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontGhost
public import Papers.arxiv_2611_28916.ExampleList

public section

namespace Papers.arxiv_2611_28916.Examples.Concatr

open Front

variable {A : Type}

/-- The three logical arguments of Figure 2e. -/
abbrev Params (A : Type) := List A × A × List A

/-- Pure entailments use the singleton empty heap. -/
@[expose] def pureHeap : Resources Unit :=
  ⟨fun _ _ _ => True, fun _ => True, fun _ => ⟨(), trivial, trivial⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- Exact list equality in the output of the forward lemma. -/
@[expose] def claim (A : Type) : Statement (Params A) Unit :=
  ⟨fun _ => True, fun _ _ => True, fun ⟨xs,a,ys⟩ _ =>
    Lists.concat xs (a :: ys) = Lists.concat (Lists.concat xs [a]) ys, .forward⟩

/-- Length of the first argument. -/
@[expose] def measure : Measure (Params A) := fun w => some w.1.length

/-- Keep the element and second list when recurring on the tail. -/
@[expose] def smaller (w : Params A) : Params A := (w.1.tail, w.2)

/-- Figure 2e, checking the list constructor before applying the marked entry. -/
@[expose] def proof (A : Type) : Ghost (Params A) Unit :=
  .branch (fun w _ => some w.1.isEmpty) .skip (.use ⟨claim A, true⟩ smaller)

private theorem done {p : Path (Params A) Unit} (h : Entails p (claim A).rhs) :
    Discharged pureHeap (exactGuard _ _) p (claim A).rhs :=
  ⟨fun w s hs => ⟨s, (), trivial, h w s hs⟩, fun _ _ _ _ => trivial⟩

theorem checked (A : Type) :
    VerifiedLemma pureHeap (exactGuard _ _) (insertLemma (fun _ => False) (claim A) true)
      measure (claim A) (proof A) := by
  refine ⟨rfl, ?_⟩
  intro k u run keep
  cases run with
  | badTest =>
    obtain ⟨_, _, _, eq⟩ := keep
    contradiction
  | branch v run =>
    cases v with
    | true =>
      cases run with
      | skip =>
        refine ⟨rfl, done ?_⟩
        rintro ⟨xs,a,ys⟩ _ ⟨_, eq⟩
        cases xs
        · rfl
        · simp at eq
    | false =>
      cases run with
      | badUse bad =>
        apply False.elim
        apply bad
        refine ⟨Or.inr rfl, show Direction.forward ≠ Direction.backward by decide,
          fun _ _ _ => trivial,
          fun _ _ _ => ⟨(), (), trivial, trivial⟩, ?_⟩
        rintro _ ⟨xs,a,ys⟩ _ ⟨_, _, ⟨_, eq⟩, _⟩
        cases xs with
        | nil => simp at eq
        | cons x xs => exact ⟨xs.length, xs.length+1, rfl, rfl, Nat.lt_succ_self _⟩
      | use _ =>
        refine ⟨rfl, done ?_⟩
        rintro ⟨xs,a,ys⟩ _ ⟨_, _, _, ih, _, _, ⟨_, eq⟩, _⟩
        cases xs with
        | nil => simp at eq
        | cons x xs =>
          exact congrArg (List.cons x)
            (show Lists.concat xs (a :: ys) = Lists.concat (Lists.concat xs [a]) ys from ih)

/-- Obtain the identity from the verifier rather than the direct list proof. -/
theorem concatr (xs : List A) (a : A) (ys : List A) :
    Lists.concat xs (a :: ys) = Lists.concat (Lists.concat xs [a]) ys := by
  have h := verify_lemma (fun _ h => False.elim h) (checked A)
  exact (h ⟨claim A, false⟩ (Or.inr rfl)).2 (xs,a,ys) trivial |>.1
    (show Direction.forward ≠ Direction.backward by decide) () trivial

end Papers.arxiv_2611_28916.Examples.Concatr
