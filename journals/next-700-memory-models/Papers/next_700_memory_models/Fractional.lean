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

public import Papers.next_700_memory_models.Finite
public import Papers.next_700_memory_models.Read

public section

namespace Papers.next_700_memory_models.Fractional

/-- §6.2. Missing addresses, freed addresses and owned cells are different. -/
abbrev Heap := FMap Nat (Option (Val × Fraction))

/-- Symbolic lifting also makes the amount of ownership symbolic. -/
abbrev SymHeap := FMap Expr (Option (Expr × Expr))

/-- A points-to assertion specifies a nonzero share at most one. -/
@[expose] def PointsTo (n : Nat) (v : Val) (q : Fraction) (h : Heap) : Prop :=
  q.num ≤ q.den ∧ h = FMap.single n (some (v, q))

/-- Reading needs any valid positive share. -/
@[expose] def MayRead (h : Heap) (n : Nat) (v : Val) : Prop :=
  ∃ q : Fraction, h.get n = some (some (v, q)) ∧ q.num ≤ q.den

/-- Writing requires full ownership. -/
@[expose] def MayWrite (h : Heap) (n : Nat) (v : Val) : Prop :=
  ∃ q : Fraction, h.get n = some (some (v, q)) ∧ q.num = q.den

/-- Every fractional resource is readable. Full shares are exactly the writable ones. -/
theorem permissions {n : Nat} {v : Val} {q : Fraction} {h : Heap}
    (own : PointsTo n v q h) : MayRead h n v ∧ (MayWrite h n v ↔ q.num = q.den) := by
  obtain ⟨bound, rfl⟩ := own
  refine ⟨⟨q, FMap.get_put _ _ _, bound⟩, ?_, fun full => ⟨q, FMap.get_put _ _ _, full⟩⟩
  rintro ⟨r, hr, full⟩
  simp [FMap.single, FMap.get_put] at hr
  exact hr.symm ▸ full

/-- Normalize a positive fraction by dividing through by the greatest common divisor. -/
@[expose] def reduce (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Fraction :=
  ⟨a / a.gcd b, b / a.gcd b, Nat.div_gcd_pos_of_pos_left _ ha,
    Nat.div_gcd_pos_of_pos_right _ hb, Nat.gcd_div_gcd_div_gcd_of_pos_left ha⟩

/-- Normalization preserves the represented rational. -/
theorem reduce_value (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (reduce a b ha hb).num * b = a * (reduce a b ha hb).den := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left b ha)
  change a / a.gcd b * b * a.gcd b = a * (b / a.gcd b) * a.gcd b
  rw [Nat.mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

/-- The residual amount is defined in Rat+ precisely on the strict branch. -/
@[expose] def subtract : Option Val → Option Val → Option Val
  | some (.rat r), some (.rat q) =>
    if h : q.num * r.den < r.num * q.den then
      some (.rat (reduce (r.num * q.den - q.num * r.den) (r.den * q.den)
        (Nat.sub_pos_of_lt h) (Nat.mul_pos r.properDen q.properDen)))
    else none
  | _, _ => none

/-- §6.2, second rule. The positive residual denotes the exact difference. -/
theorem residual_value {q r : Fraction} (lt : q.num * r.den < r.num * q.den) :
    ∃ s : Fraction, subtract (some (.rat r)) (some (.rat q)) = some (.rat s) ∧
      s.num * (r.den * q.den) = (r.num * q.den - q.num * r.den) * s.den := by
  simp only [subtract, dite_eq_left lt]
  exact ⟨_, rfl, reduce_value _ _ _ _⟩

/-- Strict inequality of positive rational expressions. -/
@[expose] def smaller (q r : Expr) : Condition :=
  ⟨[q, r], fun xs => ∃ a b : Fraction, xs = [some (.rat a), some (.rat b)] ∧
    a.num * b.den < b.num * a.den⟩

/-- Footnote 10's guard tests disjointness after evaluation. -/
@[expose] def apart (k : Expr) (keys : List Expr) : Condition :=
  ⟨k :: keys, fun xs => ∃ v rest, xs = some v :: rest ∧ some v ∉ rest⟩

/-- Different symbolic names that alias at runtime cannot pass this guard. -/
theorem apart_excludes_alias {θ : Env} {k x : Expr} {keys : List Expr}
    (guard : (apart k keys).holds θ) (hx : x ∈ keys) : k.eval θ ≠ x.eval θ := by
  obtain ⟨v, rest, eq, disj⟩ := guard
  simp [apart] at eq
  obtain ⟨hk, rfl⟩ := eq
  intro same
  exact disj (List.mem_map.mpr ⟨x, hx, same.symm.trans hk⟩)

/-- The frame plus a single cell, with a fresh syntactic address. -/
@[expose] def Extend (f : SymHeap) (k v q : Expr) (h : SymHeap) : Prop :=
  f.get k = none ∧ h.get k = some (some (v, q)) ∧ ∀ x, x ≠ k → h.get x = f.get x

/-- Both printed success rules, page 373:18. The read keeps the oracle and has
an empty implication guard. Only complete removal needs the extra domain test. -/
inductive ConsumeShare (m : Mode) (o : Oracle) (l q : Expr) (h : SymHeap) :
    Read SymHeap → Prop where
  | whole {f k v r keys} : Extend f k v r h → (∀ x, x ∈ keys ↔ f.get x ≠ none) →
      ConsumeShare m o l q h ⟨o, [v], f, [],
        [matchesArgs [l] [k], matchesArgs [q] [r], apart k keys]⟩
  | partialShare {f k v r h'} : Extend f k v r h → Extend f k v (.binary subtract r q) h' →
      ConsumeShare m o l q h ⟨o, [v], h', [], [matchesArgs [l] [k], smaller q r]⟩


namespace FVF

/-- §6.6. A concrete chunk records either one live cell or the base and size of
a malloc block. The block metadata is distinct from its individual cells. -/
inductive CChunk where
  | pointsTo (base : Nat) (value : Val)
  | mallocBlock (base size : Nat)

/-- Symbolic user predicates are held separately by the engine. -/
inductive SChunk where
  | pointsTo (base value : Expr)
  | mallocBlock (base size : Expr)

/-- Concrete multiset union on enumerations. Multiplicities are retained. -/
@[expose] def Join (a b w : List CChunk) : Prop := w.Perm (a ++ b)

/-- The order of the two subheaps has no effect on composition. -/
theorem join_comm {a b w : List CChunk} (h : Join a b w) : Join b a w :=
  h.trans List.perm_append_comm

/-- The kind of chunk controls the type of its second parameter. -/
inductive Interprets (θ : Env) : SChunk → CChunk → Prop where
  | point {a e n v} : Expr.eval θ a = some (.nat n) → Expr.eval θ e = some v →
      Interprets θ (.pointsTo a e) (.pointsTo n v)
  | block {a e n s} : Expr.eval θ a = some (.nat n) → Expr.eval θ e = some (.nat s) →
      Interprets θ (.mallocBlock a e) (.mallocBlock n s)

/-- One concrete witness per symbolic occurrence. -/
inductive Related (R : SChunk → CChunk → Prop) : List SChunk → List CChunk → Prop where
  | nil : Related R [] []
  | cons {x y xs ys} : R x y → Related R xs ys → Related R (x :: xs) (y :: ys)

/-- The order-insensitive realization of symbolic chunks. -/
@[expose] def ModelsChunks (θ : Env) (cs : List CChunk) (ss : List SChunk) : Prop :=
  ∃ ds, cs.Perm ds ∧ Related (Interprets θ) ss ds

/-- Production adds a single chunk to the multiset. No separate action operation
is needed in this instance. -/
@[expose] def ProduceChunk (a : SChunk) (s u : List SChunk) : Prop := u.Perm (a :: s)

/-- Pointwise interpretation can be transported through a permutation by
applying the same reordering to the concrete witnesses. -/
theorem reorder {θ : Env} {ss us : List SChunk} {cs : List CChunk}
    (p : ss.Perm us) (h : Related (Interprets θ) ss cs) :
    ∃ ds, cs.Perm ds ∧ Related (Interprets θ) us ds := by
  induction p generalizing cs with
  | nil =>
    cases h
    exact ⟨[], .nil, .nil⟩
  | cons _ _ ih =>
    cases h with
    | cons head tail =>
      obtain ⟨ds, perm, rest⟩ := ih tail
      exact ⟨_, .cons _ perm, .cons head rest⟩
  | swap =>
    cases h with
    | cons first tail =>
      cases tail with
      | cons second rest => exact ⟨_, .swap _ _ _, .cons second (.cons first rest)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, p, mid⟩ := ih₁ h
    obtain ⟨_, q, fin⟩ := ih₂ mid
    exact ⟨_, p.trans q, fin⟩

/-- OX production retains every concrete realization of the frame and supplied chunk. -/
theorem produce_chunk_ox {θ : Env} {cs w : List CChunk} {ss us : List SChunk}
    {a : SChunk} {b : CChunk} (p : ProduceChunk a ss us)
    (h : ModelsChunks θ cs ss) (v : Interprets θ a b) (j : Join [b] cs w) :
    ModelsChunks θ w us := by
  obtain ⟨ds, q, rest⟩ := h
  obtain ⟨es, r, valid⟩ := reorder p.symm (.cons v rest)
  exact ⟨es, j.trans ((List.Perm.cons b q).trans r), valid⟩

/-- Unique-match consumption, phrased for the two different resource names.
The chosen address equality must follow from the whole initial state. Here we
use the OX-only version from §6.1 with an empty added path. -/
inductive ConsumeChunk (o : Oracle) (l : Expr) (ss : List SChunk) :
    String → Read (List SChunk) → Prop where
  | point {k v rest} :
      ss[o 0 % ss.length]? = some (.pointsTo k v) → ss.Perm (.pointsTo k v :: rest) →
      ConsumeChunk o l ss "PointsTo" ⟨shift o, [v], rest, [matchesArgs [l] [k]], []⟩
  | block {k size rest} :
      ss[o 0 % ss.length]? = some (.mallocBlock k size) →
      ss.Perm (.mallocBlock k size :: rest) →
      ConsumeChunk o l ss "Size" ⟨shift o, [size], rest, [matchesArgs [l] [k]], []⟩

/-- A singleton resource supplies the value or the size, according to its kind. -/
inductive Resource : String → Val → Val → CChunk → Prop where
  | point {n v} : Resource "PointsTo" (.nat n) v (.pointsTo n v)
  | block {n size} : Resource "Size" (.nat n) (.nat size) (.mallocBlock n size)

/-- Matching single arguments transfers the result of their evaluation. -/
theorem match_one {θ : Env} {l k : Expr} {v : Val}
    (g : SatPC θ [matchesArgs [l] [k]]) (h : k.eval θ = some v) : l.eval θ = some v := by
  obtain ⟨vs, hl, hk⟩ := matches_iff.mp (satPC_one.mp g)
  have eq := hl.trans hk.symm
  cases hx : l.eval θ <;> simp [vals, h, hx] at eq ⊢
  exact eq

/-- OX split on either successful branch, including agreement on the address and output. -/
theorem consume_chunk_ox {θ : Env} {cs : List CChunk} {ss : List SChunk}
    {o : Oracle} {l : Expr} {r : String} {u : Read (List SChunk)}
    (run : ConsumeChunk o l ss r u) (h : ModelsChunks θ cs ss) (g : SatPC θ u.required) :
    ∃ a v c ds, l.eval θ = some a ∧ vals θ u.out = some [v] ∧
      Resource r a v c ∧ Join [c] ds cs ∧ ModelsChunks θ ds u.mem := by
  obtain ⟨es, p, hp⟩ := h
  cases run with
  | point _ pick =>
    obtain ⟨_, q, hq⟩ := reorder pick hp
    cases hq with
    | cons head tail =>
      cases head with
      | point key value =>
        refine ⟨_, _, _, _, match_one g key, ?_, .point,
          p.trans q, _, List.Perm.refl _, tail⟩
        simp [vals, value]
  | block _ pick =>
    obtain ⟨_, q, hq⟩ := reorder pick hp
    cases hq with
    | cons head tail =>
      cases head with
      | block key value =>
        refine ⟨_, _, _, _, match_one g key, ?_, .block,
          p.trans q, _, List.Perm.refl _, tail⟩
        simp [vals, value]

end FVF

end Papers.next_700_memory_models.Fractional
