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

public import Papers.katamaran.Append
public import Papers.katamaran.Assignment
public import Papers.katamaran.BooleanSolver
public import Papers.katamaran.Store
public import Papers.katamaran.ListModel
public import Papers.katamaran.Foreign
public import Papers.katamaran.Traversals
public import Papers.katamaran.ListRuns
public import Papers.katamaran.Spatial
public import Papers.katamaran.LinkedLists
public import Papers.katamaran.MinimalCaps
public import Papers.katamaran.Postprocess
public import Papers.katamaran.Reflection
public import Papers.katamaran.SolverBridge
public import Papers.katamaran.Staged
public import Papers.katamaran.SumMaxLen
public import Papers.katamaran.Surface

public section

namespace Papers.katamaran

/-!
An entry point for using Lemmas 5.1 and 6.1 after instrumentation and pruning.
There are no imports from any other paper.
-/

variable {L : Language} {R M G : Type} {solve : Solver} {P : Program L R M}

/-- End-to-end implication from postprocessed conditions using the two solver
obligations from the v3 artifact. -/
theorem postprocessed_adequacy (ok : Artifact.Spec solve)
    (all : ∀ f e, P.body f = some e → (VC solve (L.spec f) e).instrument.prune.sat ())
    {I : Model L R M} (ext : ForeignValid P I)
    (f : L.name) (pure : PureSpec (L.spec f)) (i : (L.spec f).scope)
    (s t : G) (γ γ' : R) (μ μ' : M) (v : L.result f)
    (pre : Holds i (L.spec f).req)
    (run : ∃ n, Steps P n
      (.run (.call f (.lit ((L.spec f).pattern.eval i))) s (γ, μ) .halt)
      (.done v t (γ', μ') .halt)) :
    ∃ z, Holds (i, v, z) (L.spec f).ens := by
  have verified : Verified P solve :=
    fun g e hb => (Tree.postprocess_sat _ _).mp (all g e hb)
  exact adequacy_pure ((Artifact.spec_iff _).mp ok) verified ext f pure i
    s t γ γ' μ μ' v pre run

end Papers.katamaran
