module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Machine

public section

namespace Papers.katamaran

/-- The spatial counterpart of §6.1. Keep the caller's entire frame on return. -/
theorem spatial_return {L : Language} {R M G : Type} {P : Program L R M} {solve : Solver}
    (ok : Pointwise.Spec solve) (all : Verified P solve) {I : Model L R M}
    (ext : ForeignValid P I) (f : L.name) (i : (L.spec f).scope)
    {s t : G} {g g' : R × M} {v : L.result f} {n : Nat} (frame : List L.chunk)
    (pre : Holds i (L.spec f).req) (own : I.owns g ((L.spec f).input i ++ frame))
    (run : Steps P n (.run (.call f (.lit ((L.spec f).pattern.eval i))) s g .halt)
      (.done v t g' .halt)) :
    ∃ z, Holds (i, v, z) (L.spec f).ens ∧ I.owns g' ((L.spec f).output i v z ++ frame) := by
  let q : Cont L.chunk G (L.result f) :=
    fun y _ h => ∃ z, Holds (i, y, z) (L.spec f).ens ∧ h = (L.spec f).output i y z
  have tr : Triple L (Holds i (L.spec f).req) (.call f (.lit ((L.spec f).pattern.eval i)))
      s ((L.spec f).input i) q := by
    refine Triple.call i [] (fun _ => rfl) id ?_ ?_
    · intro _
      simp [produce]
    · exact fun _ z hz => ⟨z, hz, List.append_nil _⟩
  obtain ⟨_, _, _, _, _, _, ⟨z, hz, rfl⟩, ho, tail⟩ :=
    triple_steps ok all ext _ _ _ tr pre own run
  cases tail with
  | refl => exact ⟨z, hz, ho⟩
  | more st _ => exact False.elim st.next

namespace MachineRun

variable {L : Language} {R M : Type} {program : Program L R M}

/-- A finite run for the fixed program, hiding only its length. -/
abbrev Runs {U V : Type} (x y : State L R M U V) :=
  ∃ n, Steps program n x y

theorem before {U V : Type} {x y z : State L R M U V}
    (st : Step program x y) (tail : Runs (program := program) y z) :
    Runs (program := program) x z := by
  obtain ⟨_, steps⟩ := tail
  exact ⟨_, .more st steps⟩

end MachineRun

end Papers.katamaran
