module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemma 2 and Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Perform Dec and Abs by word comparison and retain the disagreement labels. -/
public import Papers.higher_order_pattern_anti_unification.WordInput

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- Only the labels needed downstream, in the structure of the frame. -/
inductive Mask where
  | atom
  | hole (left right : Tags)
  | lam (id : Nat) (body : Mask)
  | app (fn arg : Mask)

/-- Specification for retaining cached input identifiers alongside the frame. -/
@[expose] def mask (xs : List KeyToken) : Frame → Mask
  | .atom _ => .atom
  | .hole q => .hole (annotate (code xs) q.left) (annotate (code xs) q.right)
  | .lam a t => .lam (code xs (.lam a)) (mask xs t)
  | .app f x => .app (mask xs f) (mask xs x)

/-- A frame accompanied by the labels of all unresolved subtrees. -/
abbrev Marked := Frame × Mask

/-- Reference relation for an intermediate result and its visit count. -/
@[expose] def mark (xs : List KeyToken) (r : Frame × Nat) : Marked × Nat :=
  ((r.1,mask xs r.1),r.2)

/-- Scan spines by keeping the tree and label pointers together. -/
inductive View where
  | abs (a : Ty) (id : Nat) (body : Ref)
  | spine (head : Ref) (args : List Ref)

/-- Specification of the annotated view of a spine. -/
@[expose] def view (xs : List KeyToken) : Front → View
  | .abs a t => .abs a (code xs (.lam a)) (ref xs t)
  | .spine h ts => .spine (ref xs h) (ts.map (ref xs))

/-- Inspect one spine without traversing any symbol or type. -/
@[expose] def inspectWords : Term → Tags → List Ref → View × Nat
  | .app f x,.app u v, args =>
    let r := inspectWords f u ((x,v) :: args)
    (r.1,r.2+1)
  | .lam a t,.lam i u, _ => (.abs a i (t,u),1)
  | h, labels, args => (.spine (h,labels) args,1)

/-- Start scanning at a given pair of pointers. -/
@[expose] def scan (r : Ref) := inspectWords r.1 r.2

theorem scan_spec (xs : List KeyToken) (t : Term) (acc : List Term) :
    scan (ref xs t) (acc.map (ref xs)) =
      (view xs (inspect t acc).1,(inspect t acc).2) := by
  induction t generalizing acc with
  | app f x ih _ =>
    simp only [ref,annotate,scan,inspectWords,inspect]
    have eq := ih (x :: acc)
    simp only [List.map_cons,ref,scan] at eq
    rw [eq]
  | _ => simp only [ref,annotate,scan,inspectWords,inspect,view]

/-- Compare constant IDs or de Bruijn positions. Free variables are flexible. -/
@[expose] def same : Ref → Ref → Bool
  | (.const _,.symbol i),(.const _,.symbol j)
  | (.bound i,_),(.bound j,_) => decide (i = j)
  | _,_ => false

theorem same_spec (xs : List KeyToken) (h k : Term) :
    same (ref xs h) (ref xs k) = common h k := by
  cases h <;> cases k <;> try rfl
  rename_i u v
  have e : code xs (.const u) = code xs (.const v) ↔ u = v :=
    ⟨fun eq => KeyToken.const.inj (code_inj xs _ _ eq), fun eq => by rw [eq]⟩
  simp [ref,same,common,annotate,e]

/-- Recurse on pairs of arguments, accumulating both the frame and its marks. -/
@[expose] def children (child : Ref → Ref → Marked × Nat) :
    Marked → List Ref → List Ref → Marked × Nat
  | f, x :: ts, y :: us =>
    let c := child x y
    let r := children child (.app f.1 c.1.1,.app f.2 c.1.2) ts us
    (r.1,c.2 + 1 + r.2)
  | f, _, _ => (f,1)

theorem children_spec (xs : List KeyToken) (child : Ref → Ref → Marked × Nat)
    (old : Term → Term → Frame × Nat)
    (ih : ∀ x y, child (ref xs x) (ref xs y) = mark xs (old x y))
    (f : Frame) (ts us : List Term) :
    children child (f,mask xs f) (ts.map (ref xs)) (us.map (ref xs)) =
      mark xs (branches old f ts us) := by
  induction ts generalizing f us with
  | nil => rfl
  | cons x ts step =>
    cases us with
    | nil => rfl
    | cons y us =>
      rw [List.map_cons,List.map_cons,children,ih,branches]
      have recEq := step (.app f (old x y).1) us
      rw [mask] at recEq
      simp only [mark] at recEq ⊢
      rw [recEq]

/-- Retain the current pointers for Sol when headings disagree. -/
@[expose] def pending (Γ : Context) (x y : Ref) : Marked :=
  (.hole ⟨Γ,x.1,y.1⟩,.hole x.2 y.2)

/-- Dispatch on annotated views and share the unchanged context at Dec. -/
@[expose] def step (child : Context → Ref → Ref → Marked × Nat) (Γ : Context)
    (x y : Ref) : View → View → Marked × Nat
  | .abs a i t,.abs _ _ s =>
    let r := child (a :: Γ) t s
    ((.lam a r.1.1,.lam i r.1.2),r.2+1)
  | .spine h ts,.spine k us =>
    if same h k then
      let r := children (child Γ) (.atom h.1,.atom) ts us
      (r.1,r.2+1)
    else (pending Γ x y,1)
  | _,_ => (pending Γ x y,1)

/-- Word-based traversal, with the reference algorithm's depth budget. -/
@[expose] def descend : Nat → Context → Ref → Ref → Marked × Nat
  | 0, Γ, x, y => (pending Γ x y,1)
  | n+1, Γ, x, y =>
    let l := scan x []
    let r := scan y []
    let z := step (descend n) Γ x y l.1 r.1
    (z.1,l.2+r.2+z.2)

theorem descend_spec (xs : List KeyToken) (n : Nat) (Γ : Context) (t s : Term) :
    descend n Γ (ref xs t) (ref xs s) = mark xs (visit n Γ t s) := by
  induction n generalizing Γ t s with
  | zero => rfl
  | succ n ih =>
    have control (x y : Front) :
        step (descend n) Γ (ref xs t) (ref xs s) (view xs x) (view xs y) =
          mark xs (dispatch (visit n) Γ t s x y) := by
      cases x <;> cases y
      · rw [view,view,step,dispatch,ih]; rfl
      · rfl
      · rfl
      · rename_i h ts k us
        rw [view,view,step,dispatch,same_spec]
        split
        · have e := children_spec xs (descend n Γ) (visit n Γ) (ih Γ) (.atom h) ts us
          rw [mask] at e
          change ((children _ (.atom h,.atom) _ _).1,
            (children _ (.atom h,.atom) _ _).2+1) = _
          rw [e]
          rfl
        · rfl
    have l := scan_spec xs t []
    have r := scan_spec xs s []
    rw [List.map_nil] at l r
    rw [descend,visit,l,r]
    simp only [control,mark]

/-- All labels retained at pending sites or in the binder skeleton fit. -/
@[expose] def Mask.FitsAt (n : Nat) : Mask → Prop
  | .atom => True
  | .hole t s => Fits n t ∧ Fits n s
  | .lam i p => i < n ∧ p.FitsAt n
  | .app f x => f.FitsAt n ∧ x.FitsAt n

/-- The bounds needed to recurse after inspection. -/
@[expose] def View.FitsAt (n : Nat) : View → Prop
  | .abs _ i t => i < n ∧ Fits n t.2
  | .spine _ args => ∀ x ∈ args, Fits n x.2

theorem scan_fits (n : Nat) (t : Term) (u : Tags) (acc : List Ref) (ok : Fits n u)
    (rest : ∀ x ∈ acc, Fits n x.2) : (inspectWords t u acc).1.FitsAt n := by
  induction t generalizing u acc with
  | app f x ih _ =>
    cases u with
    | app l r =>
      rw [inspectWords]
      apply ih l _ ok.1
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact ok.2
      · exact rest _ h
    | _ => exact rest
  | lam a t _ =>
    cases u with
    | lam i v => exact ok
    | _ => exact rest
  | _ => exact rest

theorem children_fits (n : Nat) (child : Ref → Ref → Marked × Nat)
    (ih : ∀ x y : Ref, Fits n x.2 → Fits n y.2 → (child x y).1.2.FitsAt n)
    (f : Marked) (ts us : List Ref) (ok : f.2.FitsAt n)
    (l : ∀ x ∈ ts, Fits n x.2) (r : ∀ x ∈ us, Fits n x.2) :
    (children child f ts us).1.2.FitsAt n := by
  induction ts generalizing f us with
  | nil => exact ok
  | cons x ts step =>
    cases us with
    | nil => exact ok
    | cons y us =>
      rw [children]
      apply step
      · exact ⟨ok,ih x y (l _ List.mem_cons_self) (r _ List.mem_cons_self)⟩
      · exact fun _ h => l _ (List.mem_cons_of_mem _ h)
      · exact fun _ h => r _ (List.mem_cons_of_mem _ h)

theorem descend_fits (n fuel : Nat) (Γ : Context) (x y : Ref) (hx : Fits n x.2)
    (hy : Fits n y.2) : (descend fuel Γ x y).1.2.FitsAt n := by
  induction fuel generalizing Γ x y with
  | zero => exact ⟨hx,hy⟩
  | succ k ih =>
    have control (u v : View) (hu : u.FitsAt n) (hv : v.FitsAt n) :
        (step (descend k) Γ x y u v).1.2.FitsAt n := by
      cases u <;> cases v
      · exact ⟨hu.1,ih _ _ _ hu.2 hv.2⟩
      · exact ⟨hx,hy⟩
      · exact ⟨hx,hy⟩
      · rw [step]
        split
        · exact children_fits n _ (ih Γ) _ _ _ True.intro hu hv
        · exact ⟨hx,hy⟩
    exact control (scan x []).1 (scan y []).1
      (scan_fits n _ _ [] hx (by simp)) (scan_fits n _ _ [] hy (by simp))

/-- Reuse narrowing and typed signature construction on the frame from
indexed Dec/Abs. The second output retains labels for word emission. -/
@[expose] def prepareWords (x y : Ref) : Batch × Mask :=
  let m := measure x.1
  let phase := descend m.1 [] x y
  let f := phase.1.1
  let qs := f.extract []
  let args := narrow m.1 qs.1
  let prep := m.2 + phase.2 + qs.2 + args.2 + qs.1.length
  let r := sweep f ⟨#[], Array.replicate m.1 0, [], m.1⟩
  (⟨f,qs.1,args.1,r.keys,prep+r.visits⟩,phase.1.2)

/-- An input namespace contains every required symbol and type. Unused
positions are allowed, including padding by the non-atom app token. -/
@[expose] def Covers (xs : List KeyToken) (t s : Term) : Prop :=
  atoms t [] ⊆ xs ∧ atoms s [] ⊆ xs

theorem canonical_covers (t s : Term) : Covers (vocabulary t s) t s := by
  rw [Covers,vocabulary,atoms_append t (atoms s [])]
  exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩

theorem prepare_namespace (xs : List KeyToken) (t s : Term) (h : Covers xs t s) :
    let r := prepareWords (ref xs t) (ref xs s)
    r = (batch t s,mask xs (batch t s).frame) ∧ r.2.FitsAt xs.length := by
  constructor
  · rw [prepareWords,descend_spec]
    rfl
  · exact descend_fits _ _ _ _ _ (annotate_fits xs t h.1) (annotate_fits xs s h.2)

theorem prepareWords_spec (t s : Term) :
    let xs := vocabulary t s
    let r := prepareWords (encode t s).1 (encode t s).2
    r = (batch t s,mask xs (batch t s).frame) ∧ r.2.FitsAt xs.length := by
  obtain ⟨eq,_,l,r⟩ := encode_spec t s
  constructor
  · rw [eq,prepareWords,descend_spec]
    rfl
  · exact descend_fits _ _ _ _ _ l r

end Papers.higher_order_pattern_anti_unification.Compact.Words
