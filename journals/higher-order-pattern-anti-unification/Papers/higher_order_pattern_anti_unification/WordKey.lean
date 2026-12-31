module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemmas 5–6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Emit word keys from cached labels, canonical bound indices and the binder stack. -/
public import Papers.higher_order_pattern_anti_unification.WordFrame

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- Logical spelling of a digit. Only the raw encoder uses the dictionary.
An app token also encodes an absent type in the final type sequence. -/
@[expose] def digit (xs : List KeyToken) : KeyToken → Nat
  | .app => 0
  | .bound i => 4*i + 1
  | .const v => 4*code xs (.const v) + 2
  | .free v => 4*code xs (.free v) + 2
  | .lam a => 4*code xs (.lam a) + 3
  | .result a => 4*code xs (.lam a) + 4

theorem digit_inj (xs : List KeyToken) : Function.Injective (digit xs) := by
  intro u v h
  cases u <;> cases v <;> simp only [digit] at h <;> try omega
  case result.result =>
    rename_i a b
    have eq : code xs (.lam a) = code xs (.lam b) := by omega
    exact congrArg KeyToken.result (KeyToken.lam.inj (code_inj xs _ _ eq))
  case bound.bound => exact congrArg KeyToken.bound (by omega)
  case app.app => rfl
  all_goals apply code_inj xs <;> omega

/-- Logical key used to prove the actual emission pass injective. -/
@[expose] def key (xs : List KeyToken) (k : Signature) := k.tokens.map (digit xs)

theorem key_inj (xs : List KeyToken) (k u : Signature) (h : key xs k = key xs u) : k = u :=
  tokens_inj k u ((List.map_inj_right (f := digit xs) (digit_inj xs)).mp h)

/-- Use the de Bruijn coordinate from the remapped term and the labels
from its original occurrences. The final case rejects a mismatched shape
by returning an empty prefix. It is unreachable on annotated terms. -/
@[expose] def emit : Term → Tags → List Nat → List Nat × Nat
  | .bound i,.bound,acc => ((4*i+1) :: acc,1)
  | .const _,.symbol i,acc | .free _,.symbol i,acc => ((4*i+2) :: acc,1)
  | .lam _ t,.lam i u,acc =>
    let r := emit t u acc
    ((4*i+3) :: r.1, r.2+1)
  | .app f x,.app u v,acc =>
    let a := emit x v acc
    let b := emit f u a.1
    (0 :: b.1, a.2+b.2+1)
  | _,_,acc => (acc,1)

theorem emit_spec (xs : List KeyToken) (t : Term) (acc : List Nat) :
    emit t (annotate (code xs) t) acc =
      (t.tokens.map (digit xs) ++ acc,t.tokens.length) := by
  induction t generalizing acc with
  | lam a t ih =>
    rw [annotate,emit,ih]
    simp [Term.tokens,Term.tokensAcc,digit]
  | app f x ih jh =>
    rw [annotate,emit,jh,ih]
    have e : (f.app x).tokens = .app :: (f.tokens ++ x.tokens) := by
      rw [Term.tokens,Term.tokensAcc,Term.tokensAcc_append]; rfl
    simp [e,digit,List.append_assoc,Nat.add_comm]
  | _ => rfl

/-- Project the binder words in occurrence order, retaining repeats. -/
@[expose] def types (env : Array Nat) : List Nat → List Nat × Nat
  | [] => ([],0)
  | i :: is =>
    let r := types env is
    let c := if i < env.size then 4*env[env.size-1-i]?.getD 0 + 4 else 0
    (c :: r.1,r.2+1)

theorem types_spec (xs : List KeyToken) (Γ : Context) (env : Array Nat)
    (eq : env.toList.reverse = Γ.map (fun a => code xs (.lam a))) (is : List Nat) :
    types env is =
      (((is.map (fun i => Γ[i]?)).map typeToken).map (digit xs),is.length) := by
  have size : env.size = Γ.length := by simpa using congrArg List.length eq
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [types,ih,List.map_cons,List.map_cons,List.map_cons,List.length_cons]
    by_cases h : i < env.size
    · have lt : i < env.toList.length := by simpa using h
      have look := congrArg (fun l => l[i]?) eq
      simp only [List.getElem?_reverse lt,Array.length_toList,Array.getElem?_toList,
        List.getElem?_map] at look
      rw [ite_eq_left h,look,List.getElem?_eq_getElem (show i < Γ.length by omega)]
      rfl
    · rw [ite_eq_right h,List.getElem?_eq_none (show Γ.length ≤ i by omega)]
      rfl

/-- Combine two term emissions and the binder coordinates for this row. -/
@[expose] def row (q : Hole) (k : Signature) (l r : Tags) (env : Array Nat) :=
  let occ := q.indices
  let ty := types env occ.1
  let right := emit k.right r ty.1
  let left := emit k.left l right.1
  (left.1,occ.2+ty.2+right.2+left.2)

theorem row_spec (xs : List KeyToken) (q : Hole) (env : Array Nat)
    (eq : env.toList.reverse = q.ctx.map (fun a => code xs (.lam a))) :
    let u := row q q.signature (annotate (code xs) q.left) (annotate (code xs) q.right) env
    u.1 = key xs q.signature ∧ u.2 ≤ 5*q.size := by
  have l : annotate (code xs) q.left = annotate (code xs) q.signature.left :=
    (annotate_rename _ _ _).symm
  have r : annotate (code xs) q.right = annotate (code xs) q.signature.right :=
    (annotate_rename _ _ _).symm
  have idx := q.indices_spec.2
  have stream : q.indices.1 = q.support := q.indices_spec.1
  have budget := (signature_budget q).1
  have len : q.signature.types.length = q.support.length := List.length_map _
  simp only [Signature.tokens,Term.tokensAcc_append,List.length_append,
    List.length_map,len] at budget
  simp only [row,l,r,stream,types_spec xs _ _ eq,emit_spec]
  constructor
  · simp only [key,Signature.tokens,Term.tokensAcc_append,List.map_append]
    rfl
  · omega

theorem term_digit (xs : List KeyToken) (t : Term)
    (ok : Fits xs.length (annotate (code xs) t)) (d : KeyToken) (hd : d ∈ t.tokens) :
    digit xs d ≤ 4*xs.length ∨ ∃ i, d = .bound i := by
  induction t with
  | bound i =>
    have e : d = .bound i := List.mem_singleton.mp hd
    exact .inr ⟨_,e⟩
  | const v =>
    have e : d = .const v := List.mem_singleton.mp hd
    change code xs (.const v) < xs.length at ok
    rw [e,digit]; exact .inl (by omega)
  | free v =>
    have e : d = .free v := List.mem_singleton.mp hd
    change code xs (.free v) < xs.length at ok
    rw [e,digit]; exact .inl (by omega)
  | lam a t ih =>
    rw [Term.tokens,Term.tokensAcc] at hd
    rcases List.mem_cons.mp hd with rfl | h
    · have lt : code xs (.lam a) < xs.length := ok.1
      rw [digit]; exact .inl (by omega)
    · exact ih ok.2 h
  | app f x ih jh =>
    rw [Term.tokens,Term.tokensAcc,Term.tokensAcc_append] at hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact .inl (Nat.zero_le _)
    · exact (List.mem_append.mp h).elim (ih ok.1) (jh ok.2)

theorem key_digit (xs : List KeyToken) (q : Hole)
    (l : Fits xs.length (annotate (code xs) q.left))
    (r : Fits xs.length (annotate (code xs) q.right))
    (typesBound : ∀ a ∈ q.ctx, code xs (.lam a) < xs.length)
    (d : Nat) (hd : d ∈ key xs q.signature) :
    d ≤ 4*xs.length + 8*q.size := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
  have len : q.support.length ≤ q.size := by
    rw [show q.support = _ from q.indices_spec.1.symm]
    exact q.indices_length
  have term (t : Term) (ok : Fits xs.length (annotate (code xs) t))
      (lt : t.nodeSize ≤ q.size) (mem : z ∈ (t.renameBound (first q.support)).tokens) :
      digit xs z ≤ 4*xs.length + 8*q.size := by
    rw [← annotate_rename (code xs) t (first q.support)] at ok
    rcases term_digit xs _ ok z mem with h | ⟨i,rfl⟩
    · omega
    · have := (renamed_bound t (first q.support) _ (first_le _)).2 i mem
      rw [digit]; omega
  simp only [Signature.tokens,Hole.signature,Term.tokensAcc_append,List.mem_append] at hz
  rcases hz with hl | hr | ht
  · exact term _ l (Nat.le_add_right _ _) hl
  · exact term _ r (Nat.le_add_left _ _) hr
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hu
    cases u with
    | none => exact Nat.zero_le _
    | some a =>
      have := typesBound a (List.mem_of_getElem? hi)
      rw [typeToken,digit]
      omega

end Papers.higher_order_pattern_anti_unification.Compact.Words
