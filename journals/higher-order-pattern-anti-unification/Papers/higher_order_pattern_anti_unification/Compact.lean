module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, first phase (Lemma 2).
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent implementation in de Bruijn coordinates. -/
public import Papers.higher_order_pattern_anti_unification.ExecutablePhases

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- A pending disagreement in its shared, innermost-first binder context.
The two terms are references into the original inputs. -/
structure Hole where
  /-- Context at the disagreement. -/
  ctx : Context
  /-- Unmodified left subterm. -/
  left : Term
  /-- Unmodified right subterm. -/
  right : Term
  deriving Repr

/-- The first phase directly builds a generalized term with holes.
At Dec, all children see the same context. Abs adds one shared cell. -/
inductive Frame where
  | hole (q : Hole)
  | atom (h : Term)
  | lam (a : Ty) (body : Frame)
  | app (f x : Frame)
  deriving Repr

/-- Collect the pending equations in preorder with no list append. -/
@[expose] def Frame.pending : Frame → List Hole → List Hole
  | .hole q, acc => q :: acc
  | .atom _, acc => acc
  | .lam _ p, acc => p.pending acc
  | .app f x, acc => f.pending (x.pending acc)

/-- Consume one solved call per hole in preorder. -/
@[expose] def Frame.plug : Frame → List Term → Option (Term × List Term)
  | .hole _, [] => none
  | .hole _, x :: xs => some (x, xs)
  | .atom h, xs => some (h, xs)
  | .lam a p, xs => do
    let (t, ys) ← p.plug xs
    return (.lam a t, ys)
  | .app f x, xs => do
    let (t, ys) ← f.plug xs
    let (u, zs) ← x.plug ys
    return (.app t u, zs)

/-- View of a long-normal term, with the spine in argument order. -/
inductive Front where
  | abs (a : Ty) (body : Term)
  | spine (head : Term) (args : List Term)

/-- One input visit per application or terminal. The accumulator avoids
the repeated single-element appends of Term.spineArgs. -/
@[expose] def inspect : Term → List Term → Front × Nat
  | .app f x, xs =>
    let r := inspect f (x :: xs)
    (r.1, r.2 + 1)
  | .lam a t, _ => (.abs a t, 1)
  | h, xs => (.spine h xs, 1)

/-- The only rigid heads in bound coordinates are constants and indices. -/
@[expose] def common : Term → Term → Bool
  | .const a, .const b => decide (a = b)
  | .bound i, .bound j => decide (i = j)
  | _, _ => false

/-- Consume the spines in lockstep. An unequal arity cannot arise at
equal rigid heads of same-typed long-normal terms. -/
@[expose] def branches (recChild : Term → Term → Frame × Nat) :
    Frame → List Term → List Term → Frame × Nat
  | f, x :: xs, y :: ys =>
    let child := recChild x y
    let r := branches recChild (.app f child.1) xs ys
    (r.1, child.2 + 1 + r.2)
  | f, _, _ => (f, 1)

/-- One control visit plus recursive work. No binder-vector traversal,
fresh variable allocation, substitution, or opening of subtrees. -/
@[expose] def dispatch (recChild : Context → Term → Term → Frame × Nat)
    (Γ : Context) (t s : Term) : Front → Front → Frame × Nat
  | .abs a x, .abs _ y =>
    let r := recChild (a :: Γ) x y
    (.lam a r.1, r.2 + 1)
  | .spine h xs, .spine k ys =>
    if common h k then
      let r := branches (recChild Γ) (.atom h) xs ys
      (r.1, r.2 + 1)
    else (.hole ⟨Γ,t,s⟩, 1)
  | _, _ => (.hole ⟨Γ,t,s⟩, 1)

/-- Traverse with a depth budget computed once from the left input.
The exhausted case is unreachable in the correctness proof. -/
@[expose] def visit : Nat → Context → Term → Term → Frame × Nat
  | 0, Γ, t, s => (.hole ⟨Γ,t,s⟩, 1)
  | n+1, Γ, t, s =>
    let l := inspect t []
    let r := inspect s []
    let out := dispatch (visit n) Γ t s l.1 r.1
    (out.1, l.2 + r.2 + out.2)

/-- Compute the paper's input size and count constructor visits in the
same pass. The two differ because applications do not add to nodeSize. -/
@[expose] def measure : Term → Nat × Nat
  | .lam _ t =>
    let r := measure t
    (1 + r.1, 1 + r.2)
  | .app t s =>
    let l := measure t
    let r := measure s
    (l.1 + r.1, 1 + l.2 + r.2)
  | _ => (1, 1)

/-- First phase on unmodified inputs. Count size, spine, control and
argument-list visits, under the paper's constant symbol comparison model. -/
@[expose] def compile (t s : Term) : Frame × Nat :=
  let m := measure t
  let r := visit m.1 [] t s
  (r.1, m.2 + r.2)

theorem measure_spec (t : Term) : measure t = (t.nodeSize, t.nodeSize + t.appCount) := by
  induction t with
  | lam a t ih => simp [measure, ih, Term.nodeSize, Term.appCount, Nat.add_assoc]
  | app f x ih jh =>
    simp only [measure, ih, jh, Term.nodeSize, Term.appCount, Prod.mk.injEq]
    exact ⟨True.intro, by omega⟩
  | _ => rfl

/-- A solution refers to an actual leaf of the final store, including
its specific typed embedding in the current context. -/
@[expose] def Solves (final : State) (q : Hole) (p : Term) : Prop :=
  boundClash q.left q.right ∧ ∃ b, BoundTree final q.ctx (.base b) q.left q.right p

/-- The skeleton itself is executable. The witness specifies exactly
the still-unresolved calls, in the order consumed by plug. -/
@[expose] def Represents (final : State) (f : Frame) (p : Term) : Prop :=
  ∃ pairs : List (Hole × Term), (∀ z ∈ pairs, Solves final z.1 z.2) ∧
    (∀ tail, f.pending tail = pairs.map Prod.fst ++ tail) ∧
    ∀ tail, f.plug (pairs.map Prod.snd ++ tail) = some (p,tail)

theorem Represents.atom (final : State) (h : Term) : Represents final (.atom h) h :=
  ⟨[], by simp, fun _ => rfl, fun _ => rfl⟩

theorem Represents.hole (final : State) (q : Hole) (p : Term) (h : Solves final q p) :
    Represents final (.hole q) p :=
  ⟨[(q,p)], by simpa using h, fun _ => rfl, fun _ => rfl⟩

theorem Represents.lam {final : State} {f : Frame} {p : Term}
    (h : Represents final f p) (a : Ty) : Represents final (.lam a f) (.lam a p) := by
  obtain ⟨qs, sol, pending, plug⟩ := h
  refine ⟨qs, sol, pending, fun tail => ?_⟩
  rw [Frame.plug, plug]
  rfl

theorem Represents.app {final : State} {f x : Frame} {p q : Term}
    (h : Represents final f p) (k : Represents final x q) :
    Represents final (.app f x) (.app p q) := by
  obtain ⟨us, a, pf, rf⟩ := h
  obtain ⟨vs, b, px, rx⟩ := k
  refine ⟨us ++ vs, ?_, fun tail => ?_, fun tail => ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (a z) (b z)
  · rw [Frame.pending, pf, px, List.map_append, List.append_assoc]
  · rw [List.map_append, List.append_assoc, Frame.plug, rf]
    simp [rx]


theorem inspect_apps (f : Term) (xs acc : List Term) :
    inspect (f.apps xs) acc =
      ((inspect f (xs ++ acc)).1, (inspect f (xs ++ acc)).2 + xs.length) := by
  induction xs generalizing f with
  | nil => simp [Term.apps]
  | cons x xs ih =>
    change inspect ((Term.app f x).apps xs) acc = _
    rw [ih]
    simp only [inspect, List.cons_append, List.length_cons, Prod.mk.injEq]
    exact ⟨True.intro, by omega⟩

theorem inspect_atom {Γ : Context} {h : Term} {a : Ty} (ha : HeadAtom Γ h a)
    (xs : List Term) :
    inspect (h.apps xs) [] = (.spine h xs, 1 + xs.length) := by
  rw [inspect_apps, List.append_nil]
  cases ha <;> rfl

theorem atom_size {Γ : Context} {h : Term} {a : Ty} (ha : HeadAtom Γ h a) :
    h.extendedSize = 1 := by cases ha <;> rfl

theorem common_rigid {Γ : Context} {h : Term} {a : Ty} (ha : HeadAtom Γ h a)
    (hr : Rigid h) : common h h = true := by
  cases ha <;> cases hr <;> simp [common]

theorem common_clash {t s : Term} (h : boundClash t s) :
    common t.head s.head = false := by
  rcases h with h | ⟨v, hx, hy⟩
  · cases ht : t.head <;> cases hs : s.head <;> simp [common]
    all_goals exact fun e => h (by rw [ht, hs, e])
  · rw [hx, hy]
    rfl

/-- The paper's size of pending equations excluding context links. -/
@[expose] def Hole.size (q : Hole) := q.left.nodeSize + q.right.nodeSize

/-- Total payload held by the unresolved holes. -/
@[expose] def Frame.residual : Frame → Nat
  | .hole q => q.size
  | .atom _ => 0
  | .lam _ p => p.residual
  | .app f x => f.residual + x.residual

theorem Frame.pending_size (f : Frame) (acc : List Hole) :
    ((f.pending acc).map Hole.size).sum = f.residual + (acc.map Hole.size).sum := by
  induction f generalizing acc with
  | hole q => rfl
  | atom h => simp [pending, residual]
  | lam _ _ ih => exact ih acc
  | app f x ih jh => rw [pending, ih, jh, residual, Nat.add_assoc]

/-- Correctness and traversal cost for an arbitrary subtree. -/
def Good (final : State) (Γ : Context) (t s p : Term) : Prop :=
  ∀ n, t.nodeSize ≤ n →
    Represents final (visit n Γ t s).1 p ∧
    (visit n Γ t s).2 ≤ 2 * (t.extendedSize + s.extendedSize) ∧
    (visit n Γ t s).1.residual ≤ t.nodeSize + s.nodeSize

/-- Thread the realized head and a common depth budget through the
two argument vectors. -/
def GoodArgs (final : State) (Γ : Context) (ts ss ps : List Term) : Prop :=
  ∀ n, (ts.map Term.nodeSize).sum ≤ n →
    ∀ f h, Represents final f h →
    Represents final (branches (visit n Γ) f ts ss).1 (h.apps ps) ∧
    (branches (visit n Γ) f ts ss).2 ≤
      1 + ts.length + 2 * ((ts.map Term.extendedSize).sum + (ss.map Term.extendedSize).sum) ∧
    ts.length = ss.length ∧
    (branches (visit n Γ) f ts ss).1.residual ≤
      f.residual + (ts.map Term.nodeSize).sum + (ss.map Term.nodeSize).sum

theorem good_hole {final : State} {Γ : Context} {t s p : Term} {b : String}
    (tree : BoundTree final Γ (.base b) t s p) (hw : final.wellFormed)
    (clash : boundClash t s) : Good final Γ t s p := by
  obtain ⟨tl, sl, _⟩ := tree.normal hw
  obtain ⟨h, xs, rfl, ha, _⟩ := tl.base_inv.spine
  obtain ⟨k, ys, rfl, ka, _⟩ := sl.base_inv.spine
  have eq := common_clash clash
  rw [Term.head_apps, Term.head_apps, ha.head_eq, ka.head_eq] at eq
  intro n size
  cases n with
  | zero => exact False.elim ((Nat.not_lt_of_ge size) (Term.nodeSize_pos _))
  | succ n =>
    simp only [visit, inspect_atom ha, inspect_atom ka, dispatch, eq,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨Represents.hole _ _ _ ⟨clash,b,tree⟩, ?_, Nat.le_refl _⟩
    rw [Term.extendedSize_apps, Term.extendedSize_apps]
    have h1 : h.extendedSize = 1 := atom_size ha
    have h2 : k.extendedSize = 1 := atom_size ka
    omega

theorem good_tree {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (tree : BoundTree final Γ a t s p) (hw : final.wellFormed)
    (cl : final.storeClashes) : Good final Γ t s p :=
  BoundTree.rec
    (motive_1 := fun Γ _ t s p _ => Good final Γ t s p)
    (motive_2 := fun Γ _ ts ss ps _ => GoodArgs final Γ ts ss ps)
    (fun Γ q ρ b hq ty ht hi =>
      good_hole (.leaf Γ q ρ b hq ty ht hi) hw
        (boundTree_leaf_clash final hw cl Γ q ρ b hq ty ht hi))
    (fun {Γ a b t s p} _ ih n size => by
      cases n with
      | zero => exact False.elim ((Nat.not_lt_of_ge size) (Term.nodeSize_pos _))
      | succ n =>
        rw [Term.nodeSize] at size
        obtain ⟨rep, le, payload⟩ := ih n (by omega)
        simp only [visit, inspect, dispatch]
        refine ⟨rep.lam a, ?_, ?_⟩
        case refine_2 =>
          rw [Frame.residual, Term.nodeSize, Term.nodeSize]
          omega
        rw [Term.extendedSize, Term.extendedSize]
        omega)
    (fun Γ b h as ts ss ps ha rig _ ih n size => by
      cases n with
      | zero => exact False.elim ((Nat.not_lt_of_ge size) (Term.nodeSize_pos _))
      | succ n =>
        rw [Term.nodeSize_apps] at size
        have hh := h.nodeSize_pos
        obtain ⟨rep, le, len, payload⟩ := ih n (by omega) _ _ (Represents.atom final h)
        simp only [visit, inspect_atom ha, dispatch, common_rigid ha rig, ↓reduceIte]
        refine ⟨rep, ?_, ?_⟩
        case refine_2 =>
          rw [Term.nodeSize_apps, Term.nodeSize_apps]
          rw [Frame.residual] at payload
          omega
        rw [Term.extendedSize_apps, Term.extendedSize_apps]
        have h1 : h.extendedSize = 1 := atom_size ha
        omega)
    (fun _ _ _ _ _ rep => ⟨rep, Nat.le_refl _, rfl, Nat.le_refl _⟩)
    (fun {Γ a as t s p ts ss ps} _ _ ih jh n size f h rep => by
      simp only [List.map_cons, List.sum_cons] at size
      obtain ⟨rt, lt, pt⟩ := ih n (by omega)
      obtain ⟨rs, ls, len, pl⟩ := jh n (by omega) _ _ (rep.app rt)
      simp only [branches, List.map_cons, List.sum_cons, List.length_cons]
      rw [Frame.residual] at pl
      exact ⟨rs, by omega, by omega, by omega⟩)
    tree

/-- For a real terminal decomposition, the executable first phase
reconstructs the same output from the unresolved calls. The visit bound
includes initialization and uses the paper's node size. -/
theorem compile_spec {final : State} {a : Ty} {t s p : Term}
    (tree : BoundTree final [] a t s p) (hw : final.wellFormed)
    (cl : final.storeClashes) :
    Represents final (compile t s).1 p ∧
    (((compile t s).1.pending []).map Hole.size).sum ≤ t.nodeSize + s.nodeSize ∧
    (compile t s).2 ≤ 8 * (t.nodeSize + s.nodeSize) := by
  obtain ⟨rep, le, payload⟩ := good_tree tree hw cl t.nodeSize (Nat.le_refl _)
  simp only [compile, measure_spec]
  refine ⟨rep, by simpa [Frame.pending_size] using payload, ?_⟩
  have := t.appCount_lt_size
  have := t.extendedSize_le_three
  have := s.extendedSize_le_three
  omega


/-- Closed inputs, as stated in Lemma 2. The compiler needs neither a
supplied witness nor an allocator. The reference run fixes the semantics
of the remaining holes and supplies a check against the existing executor. -/
theorem compile_inputs {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    (compile t s).2 ≤ 8 * (t.nodeSize + s.nodeSize) ∧
    (((compile t s).1.pending []).map Hole.size).sum ≤ t.nodeSize + s.nodeSize ∧
    ∃ (X : Symbol) (final : State) (p : Term),
      antiUnifyReferenceState (initialAUP X a t s) = some final ∧
      antiUnifyReference (initialAUP X a t s) = some p ∧
      final.wellFormed ∧ final.scoped ∧ final.storeClashes ∧ final.mergeSaturated ∧
      BoundTree final [] a t s p ∧ Represents final (compile t s).1 p := by
  let X := freshReference (t.freeOccurrences ++ s.freeOccurrences) a
  have fr : X ∉ t.freeOccurrences ++ s.freeOccurrences := freshReference_fresh _ _
  have ft : X ∉ t.freeOccurrences := fun h => fr (List.mem_append_left _ h)
  have fs : X ∉ s.freeOccurrences := fun h => fr (List.mem_append_right _ h)
  have hw := initialState_wellFormed X a t s rfl ht hs ft fs
  let q := initialAUP X a t s
  have qw : q.wellFormed := ⟨rfl, List.nodup_nil, ht, hs⟩
  have fresh : q.generalizer ∉ q.variables := by
    simpa only [q, initialAUP, AUP.variables, List.nil_append] using fr
  obtain ⟨final, n, run, steps, terminal⟩ := antiUnifyReferenceState_correct q qw fresh
  obtain ⟨p, hp, cv, _⟩ := terminal_run_least q qw fresh final n steps terminal
  obtain ⟨u, hu⟩ := interleaved_run_images steps terminal hw
    (initial_scoped q rfl) (initial_activeFixed X a t s) q List.mem_cons_self
  have tree : BoundTree final [] a t s u := hu.tree
  have he : p = u := hp.1.unique_of_conv hu.normal (cv.symm.trans hu.image)
  subst u
  have cl := steps.preservesStoreClashes (show (initialState X a t s).storeClashes from by
    intro r hr; cases hr)
  obtain ⟨rep, size, cost⟩ := compile_spec tree (steps.preservesWellFormed hw) cl
  refine ⟨cost, size, X, final, p, run, ?_, steps.preservesWellFormed hw,
    steps.preservesScoped (initial_scoped q rfl), cl,
    final.terminal_mergeSaturated (steps.preservesWellFormed hw) terminal, tree, rep⟩
  have eq := (Typed.ofType [] (final.subst.apply q.generalizer) q.metaType
    cv.typed.1).normalize_correct
  have same := eq.1.unique_of_conv hp.1 (eq.2.symm.trans cv)
  change antiUnifyReference q = _
  unfold antiUnifyReference
  rw [antiUnifyImage_eq, run]
  change (if h : (final.subst.apply q.generalizer).typeOf [] = some q.metaType then
    some (normalize (Typed.ofType [] (final.subst.apply q.generalizer) q.metaType h)) else none) = _
  rw [dite_eq_left cv.typed.1, same]

end Papers.higher_order_pattern_anti_unification.Compact
