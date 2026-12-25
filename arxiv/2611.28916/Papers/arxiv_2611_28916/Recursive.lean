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

public import Papers.arxiv_2611_28916.Framed
public import Papers.arxiv_2611_28916.Concatr

public section

namespace Papers.arxiv_2611_28916.Examples.Framed

open Enc Front Front.Linear Front.Data Limits

variable {D : Decl}

/-- Arguments of prepend preserve the whole caller frame. -/
@[expose] def prepArgs (w : Args D) (s : State D) : Args D :=
  { w with x := get s.1 "h" }

/-- The tail is a sublist in the very same read-only frame. -/
@[expose] def revArgs (w : Args D) (s : State D) : Args D :=
  ⟨w.frame, get s.1 "t", w.xs.tail, get s.1 "y", get s.1 "h" :: w.ys⟩

/-- Figure 2a recursive call, initializing all locals at each entry. -/
@[expose] def recurse (D : Decl) : Site (Args D) (State D) :=
  site (rev D) ["x", "y"] ["h", "t", "r"] (fun s => [get s "t", get s "y"])
    revArgs "r" (fun s => get s "r")

/-- Figure 2a executable commands. The concatr ghost step occurs in the proof. -/
@[expose] def reverse (D : Decl) : Cmd (Args D) (State D) :=
  reverseBody (prep D) prepArgs (fun s => get s "r")
    (.prim (atom (assign "r" (.var "y")))) (.call (recurse D)) ["r"]

private theorem read_at {s : State D} {e : PExp D} {i v x}
    (addr : e.eval s.1 = some (natV i)) (cell : s.2.get i = some v) :
    lookup x e s = .ok (put s x v) := by
  simp [lookup, location, addr, natV, cell]

/-- Body verification uses the prepend contract and the recursive contract at the
actual call sites. It works for any first list, accumulator and extra caller resources. -/
theorem reverse_verified :
    Verified (engine D) (exactGuard _ _) (rev D) (reverse D) (fun s => s.1.lookup "r") := by
  apply wp_verified _ (fun _ _ _ _ => no_leak)
  rintro ⟨f, x, xs, y, ys⟩ ⟨s, m⟩ ⟨rfl, hx, hy⟩
  change Reads f x xs at hx
  cases hx with
  | nil =>
    let st : State D := (entry ["x", "y"] ["h","t","r"] [nullV, y], m)
    let w : Args D := ⟨f, nullV, [], y, ys⟩
    change wp (engine D) w (.prim (atom (assign "r" (.var "y")))) st
      (fun b => (b.1.lookup "r").isSome = true ∧ (rev D).post .ok w b)
    exact wp_atom (t := put st "r" y) rfl ⟨rfl, rfl, y, rfl, hy⟩
  | @node p a t tail hd tl reads =>
    let st : State D := (entry ["x", "y"] ["h","t","r"] [natV p, y], m)
    let sh := put st "h" a
    let st' := put sh "t" t
    have ha := hy.frame _ _ hd
    have ht := hy.frame _ _ tl
    let w : Args D := ⟨f, natV p, a :: tail, y, ys⟩
    let q := fun b : State D => (b.1.lookup "r").isSome = true ∧ (rev D).post .ok w b
    let siteP := site (prep D) ["a", "x"] ["r"]
      (fun z => [get z "h", get z "y"]) prepArgs "y" (fun z => get z "r")
    change wp (engine D) w (.prim (atom (lookup "h" (.var "x")))) st
      (fun s1 => wp (engine D) w (.prim (atom (lookup "t" (.un succV (.var "x"))))) s1
        (fun s2 => wp (engine D) w (.call siteP) s2
          (fun s3 => wp (engine D) w (.call (recurse D)) s3 q)))
    apply wp_atom (t := sh) (read_at (i := p) rfl ha)
    apply wp_atom (t := st') (read_at (i := p+1) rfl ht)
    refine ⟨Or.inl rfl, rfl, ⟨rfl, hy⟩, ?_⟩
    rintro _ b ⟨rfl, v, hv, cells⟩
    refine ⟨rfl, Or.inr rfl, rfl, ⟨rfl, reads, ?_⟩, ?_⟩
    · change On f (get b.1 "r") (a :: ys) b.2
      rw [get, hv]
      exact cells
    · rintro _ z ⟨rfl, r, hr, result⟩
      refine ⟨rfl, ?_⟩
      change q (put (_, z.2) "r" (get z.1 "r"))
      rw [get, hr]
      refine ⟨rfl, rfl, r, rfl, ?_⟩
      change On f r (Lists.concat (Lists.dagger (a :: tail)) ys) z.2
      rw [Lists.dagger, ← Concatr.concatr]
      exact result

/-- Implementation context used for the two concrete commands. -/
@[expose] def program (D : Decl) : Impl (Args D) (State D) :=
  fun x => if x = "prepend" then some (prepend D) else
    if x = "reverse'" then some (reverse D) else none

/-- Both recursive-verification uses have concrete bodies and discharged preconditions. -/
theorem valid (D : Decl) : Front.Valid (program D) (engine D).specs := by
  have pv := recursive_verification (γ := program D) (Γ := fun _ => False)
    (e := prepEngine D) (f := prep D) (fun _ h => h.elim) rfl rfl
    (fun _ h => False.elim h) prep_verified
  exact recursive_verification (γ := program D) (Γ := fun a => a = prep D)
    (e := engine D) (f := rev D) (fun a h => pv a (.inr h)) rfl rfl
    (fun _ h => False.elim h) reverse_verified

/-- Construct a concrete successful execution for every admissible pair of lists.
Choose the allocator's finite upper bound, then recurse on the actual next pointer. -/
theorem runs {f m : Mem D} {x y xs ys} (r : Reads f x xs) (acc : On f y ys m) :
    ∃ b, Run (program D) none (entry ["x","y"] ["h","t","r"] [x,y], m)
      (reverse D) .ok b := by
  induction r generalizing y ys m with
  | nil =>
    let s : State D := (entry ["x","y"] ["h","t","r"] [nullV,y], m)
    refine ⟨put s "r" y, .branch ?_⟩
    exact .branch (.prim ⟨rfl, rfl⟩)
  | @node p a t xs hd tl _ ih =>
    obtain ⟨z, bound⟩ := m.finite
    have fr : Linear.Fresh m z 2 := fun i hi _ => bound i hi
    let s : State D := (entry ["x","y"] ["h","t","r"] [natV p,y], m)
    let sh := put s "h" a
    let st := put sh "t" t
    let b : State D := (("r", natV z) :: entry ["a","x"] ["r"] [a,y], push m z a y)
    have prepRun : Run (program D) none (entry ["a","x"] ["r"] [a,y], m)
        (prepend D) .ok b := by
      refine .seq (q := (b.1, m.alloc z 2)) (.prim ⟨z, ⟨rfl, rfl⟩, ?_⟩)
        (.seq (q := (b.1, (m.alloc z 2).set z (some a))) (.prim ?_) (.prim ?_))
      · intro size _ i hi _
        exact bound i hi
      · change (mutate (.var "r") (.var "a") (b.1, m.alloc z 2)).Is .ok _
        rw [write_at (i := z) (v := a) (old := nullV) rfl rfl (by simp [Mem.alloc, nullV])]
        exact ⟨rfl, rfl⟩
      · change (mutate (.un succV (.var "r")) (.var "x")
          (b.1, (m.alloc z 2).set z (some a))).Is .ok _
        rw [write_at (i := z+1) (v := y) (old := nullV) rfl rfl
          (by simp [Mem.set, Mem.alloc, nullV])]
        exact ⟨rfl, rfl⟩
    obtain ⟨c, next⟩ := ih (On.node (a := a) acc fr)
    let out := put (st.1, b.2) "y" (natV z)
    refine ⟨put (out.1, c.2) "r" (get c.1 "r"), ?_⟩
    let ps := site (prep D) ["a","x"] ["r"] (fun u => [get u "h", get u "y"])
      prepArgs "y" (fun u => get u "r")
    have left : Run (program D) none st (.call ps) .ok out :=
      Run.call (s := st) (f := ps) (q := b) .plain (c := prepend D) rfl prepRun
    have right := Run.call (γ := program D) (s := out) (f := recurse D) (q := c)
      .plain (c := reverse D) rfl (k := .ok) next
    have first : Run (program D) none s (.prim (atom (lookup "h" (.var "x")))) .ok sh := by
      apply Run.prim
      change (lookup "h" (.var "x") s).Is .ok sh
      rw [read_at (i := p) rfl (acc.frame _ _ hd)]
      exact ⟨rfl, rfl⟩
    have second : Run (program D) none sh
        (.prim (atom (lookup "t" (.un succV (.var "x"))))) .ok st := by
      apply Run.prim
      change (lookup "t" (.un succV (.var "x")) sh).Is .ok st
      rw [read_at (i := p+1) rfl (acc.frame _ _ tl)]
      exact ⟨rfl, rfl⟩
    apply Run.branch
    apply Run.branch
    exact .seq first (.seq second (.seq left right))

/-- Returning behavior is inhabited and every concrete run preserves the frame
and returns the specified list, including the empty accumulator case. -/
theorem reversal {f m : Mem D} {x y xs ys} (r : Reads f x xs) (acc : On f y ys m) :
    let s := (entry ["x","y"] ["h","t","r"] [x,y], m)
    (∃ b, Run (program D) none s (reverse D) .ok b) ∧
    ∀ k b, Run (program D) none s (reverse D) k b →
      k = .ok ∧ ∃ v, b.1.lookup "r" = some v ∧
        On f v (Lists.concat (Lists.dagger xs) ys) b.2 := by
  refine ⟨runs r acc, ?_⟩
  obtain ⟨c, found, sl⟩ := valid D (rev D) (Or.inr rfl)
  change some (reverse D) = some c at found
  cases found
  exact fun k b run => (sl ⟨f,x,xs,y,ys⟩ _ k b ⟨rfl,r,acc⟩ run).2

end Papers.arxiv_2611_28916.Examples.Framed
