module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Heap

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-! Section 4, pp. 628–629. Forward symbolic execution. The tests and assignments in the
trace are recorded in execution order, before computing the path condition. -/

/-- Statements with the rest of the sequence stored in the last argument.
Method names are statically resolved identifiers. -/
inductive Code where
  | done
  | assign (h : Location) (e : Term) (tail : Code)
  | create (h : Location) (c : Nat) (tail : Code)
  | call (h : Location) (receiver : Term) (m : Nat) (args : List Term) (tail : Code)
  | ret (e : Term) (tail : Code)
  | branch (b : Term) (yes no tail : Code)
  | loop (b : Term) (body tail : Code)

/-- Compose sequences without changing the bodies of nested control structures. -/
@[expose] def Code.follow : Code → Code → Code
  | .done, t => t
  | .assign h e s, t => .assign h e (s.follow t)
  | .create h c s, t => .create h c (s.follow t)
  | .call h e m es s, t => .call h e m es (s.follow t)
  | .ret e s, t => .ret e (s.follow t)
  | .branch b l r s, t => .branch b l r (s.follow t)
  | .loop b body s, t => .loop b body (s.follow t)

/-- Associativity follows from the representation of sequences. -/
theorem Code.follow_assoc (p q r : Code) : (p.follow q).follow r = p.follow (q.follow r) := by
  induction p <;> simp_all [Code.follow]

/-- Variable occurrences. Field, class and method identifiers have their own name spaces. -/
@[expose] def Term.names : Term → List Nat
  | .nil | .bool _ => []
  | .var x => [x]
  | .read a _ | .neg a => a.names
  | .app _ args => (List.ofFn fun i => (args i).names).flatten
  | .eq a b | .conj a b => a.names ++ b.names
  | .ite g a b => g.names ++ a.names ++ b.names

/-- Variables anywhere in the remaining program, including untaken branches. -/
@[expose] def Code.names : Code → List Nat
  | .done => []
  | .assign h e s => h.term.names ++ e.names ++ s.names
  | .create h _ s => h.term.names ++ s.names
  | .call h e _ args s => h.term.names ++ e.names ++ args.flatMap Term.names ++ s.names
  | .ret e s => e.names ++ s.names
  | .branch b l r s => b.names ++ l.names ++ r.names ++ s.names
  | .loop b body s => b.names ++ body.names ++ s.names

/-- Variables mentioned by an action in the trace. -/
@[expose] def Action.names : Action → List Nat
  | .assign h e => h.term.names ++ e.names
  | .alloc x _ => [x]
  | .test b => b.names

/-- The two reserved names encode `this` (0) and the return variable r (1). -/
@[expose] def reserved (s : Code) (ρ : List Action) : List Nat :=
  0 :: 1 :: (s.names ++ ρ.flatMap Action.names)

/-- A block of fresh names exists at every configuration, for any finite arity. -/
theorem fresh_names (s : Code) (ρ : List Action) (n : Nat) :
    ∃ ys : List Nat, ys.length = n ∧ ys.Nodup ∧ ∀ y ∈ ys, y ∉ reserved s ρ := by
  have bound (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
    induction xs with
    | nil => contradiction
    | cons a as ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  induction n with
  | zero => exact ⟨[], rfl, .nil, by simp⟩
  | succ n ih =>
    obtain ⟨ys, len, nodup, avoid⟩ := ih
    let k := (ys ++ reserved s ρ).foldr max 0
    have fresh : k + 1 ∉ ys ++ reserved s ρ :=
      fun h => Nat.not_succ_le_self k (bound _ _ h)
    have left : k + 1 ∉ ys := fun h => fresh (List.mem_append_left _ h)
    refine ⟨(k + 1) :: ys, by rw [List.length_cons, len], List.nodup_cons.mpr ⟨left, nodup⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact fun h => fresh (List.mem_append_right _ h)
    · exact avoid y h

/-- Static method declaration. The formals are distinct, ordinary variable names. -/
structure Method where
  /-- Formal parameters in declaration order. -/
  params : List Nat
  /-- Body with occurrences of `this` and the formals. -/
  body : Code
  /-- A parameter cannot shadow another parameter. -/
  distinct : params.Nodup
  /-- A parameter cannot shadow a reserved name. -/
  ordinary : ∀ u ∈ params, 1 < u

/-- Simultaneous substitution of the receiver and fresh variables for the formals.
There is no further substitution inside any replacement. -/
@[expose] def Term.inlineCall (receiver : Term) (pairs : List (Nat × Nat)) : Term → Term
  | .nil => .nil
  | .bool b => .bool b
  | .var x => if x = 0 then receiver else .var ((pairs.lookup x).getD x)
  | .read a f => .read (inlineCall receiver pairs a) f
  | .app op args => .app op fun i => inlineCall receiver pairs (args i)
  | .eq a b => .eq (inlineCall receiver pairs a) (inlineCall receiver pairs b)
  | .neg a => .neg (inlineCall receiver pairs a)
  | .conj a b => .conj (inlineCall receiver pairs a) (inlineCall receiver pairs b)
  | .ite g a b => .ite (inlineCall receiver pairs g) (inlineCall receiver pairs a)
      (inlineCall receiver pairs b)

/-- A substituted left-hand side must still be a variable or a field access. -/
@[expose] def Location.inlineCall (receiver : Term) (pairs : List (Nat × Nat))
    (h : Location) : Option Location :=
  match Term.inlineCall receiver pairs h.term with
  | .var x => some (.var x)
  | .read a f => some (.field a f)
  | _ => none

/-- Replace all occurrences in a method body simultaneously, including in nested calls. -/
@[expose] def Code.inlineCall (e : Term) (ps : List (Nat × Nat)) : Code → Option Code
  | .done => some .done
  | .assign h a s => do
    return .assign (← h.inlineCall e ps) (Term.inlineCall e ps a) (← s.inlineCall e ps)
  | .create h c s => do
    return .create (← h.inlineCall e ps) c (← s.inlineCall e ps)
  | .call h a m args s => do
    return .call (← h.inlineCall e ps) (Term.inlineCall e ps a) m
      (args.map (Term.inlineCall e ps)) (← s.inlineCall e ps)
  | .ret a s => do
    return .ret (Term.inlineCall e ps a) (← s.inlineCall e ps)
  | .branch b l r s => do
    return .branch (Term.inlineCall e ps b) (← l.inlineCall e ps) (← r.inlineCall e ps)
      (← s.inlineCall e ps)
  | .loop b body s => do
    return .loop (Term.inlineCall e ps b) (← body.inlineCall e ps) (← s.inlineCall e ps)

/-- Append the receiver check and the assignments of actuals in parameter order. -/
@[expose] def callActions (e : Term) (ys : List Nat) (args : List Term) : List Action :=
  .test (.neg (.eq e .nil)) :: List.zipWith (fun y a => .assign (.var y) a) ys args

/-- Section 4, p. 629. The static unfolding rules emit actions on the right of the trace.
The negative choice branch preserves the continuation just like the positive branch. -/
inductive Generate (D : Nat → Option Method) : Code × List Action → Code × List Action → Prop where
  | assign {h e s ρ} :
      Generate D (.assign h e s, ρ) (s, ρ ++ [.assign h e])
  | create {h c s ρ x} (fresh : x ∉ reserved (.create h c s) ρ) :
      Generate D (.create h c s, ρ) (s, ρ ++ [.alloc x c, .assign h (.var x)])
  | call {h e m args s ρ d ys body}
      (decl : D m = some d) (arity : args.length = d.params.length)
      (count : ys.length = args.length) (distinct : ys.Nodup)
      (fresh : ∀ y ∈ ys, y ∉ reserved (.call h e m args s) ρ)
      (inlineBody : d.body.inlineCall e (d.params.zip ys) = some body) :
      Generate D (.call h e m args s, ρ)
        (body.follow (.assign h (.var 1) s), ρ ++ callActions e ys args)
  | ret {e s ρ} :
      Generate D (.ret e s, ρ) (s, ρ ++ [.assign (.var 1) e])
  | yes {b p q s ρ} :
      Generate D (.branch b p q s, ρ) (p.follow s, ρ ++ [.test b])
  | no {b p q s ρ} :
      Generate D (.branch b p q s, ρ) (q.follow s, ρ ++ [.test (.neg b)])
  | again {b p s ρ} :
      Generate D (.loop b p s, ρ) (p.follow (.loop b p s), ρ ++ [.test b])
  | exit {b p s ρ} :
      Generate D (.loop b p s, ρ) (s, ρ ++ [.test (.neg b)])

/-- Creating an object can always choose a temporary outside the program and trace. -/
theorem create_step (D : Nat → Option Method) (h : Location) (c : Nat) (s : Code)
    (ρ : List Action) :
    ∃ x, Generate D (.create h c s, ρ) (s, ρ ++ [.alloc x c, .assign h (.var x)]) := by
  obtain ⟨ys, len, _, fresh⟩ := fresh_names (.create h c s) ρ 1
  cases ys with
  | nil => contradiction
  | cons x _ => exact ⟨x, .create (fresh x (by simp))⟩

/-- A complete syntactic unfolding. This makes no assumption that the trace is feasible. -/
inductive Emits (D : Nat → Option Method) (trace : List Action) : Code × List Action → Prop where
  | done : Emits D trace (.done, trace)
  | step {p q} : Generate D p q → Emits D trace q → Emits D trace p

/-- A single method writes its parameter into field 0 of `this` and reads that field back.
The caller will use the formal's name (2) for the receiver. -/
@[expose] def setter (m : Nat) : Option Method :=
  if m = 0 then
    some ⟨[2], .assign (.field (.var 0) 0) (.var 2) (.ret (.read (.var 0) 0) .done),
      by simp, by simp⟩
  else none

/-- The original receiver 2 is preserved, the parameter is renamed to 5, and the result
travels through r (1) to the destination 4. -/
theorem setter_trace :
    Emits setter [.test (.neg (.eq (.var 2) .nil)),
      .assign (.var 5) (.var 3), .assign (.field (.var 2) 0) (.var 5),
      .assign (.var 1) (.read (.var 2) 0), .assign (.var 4) (.var 1)]
      (.call (.var 4) (.var 2) 0 [.var 3] .done, []) := by
  refine .step (.call (ys := [5])
    (body := .assign (.field (.var 2) 0) (.var 5) (.ret (.read (.var 2) 0) .done))
    rfl rfl rfl (by simp) ?_ rfl) (.step .assign (.step .ret (.step .assign .done)))
  simp [reserved, Code.names, Location.term, Term.names]

/-- Allocate into variable 2 via the fresh temporary 4, then take the negative branch
of the equality comparing the new object with field 0 of variable 3. -/
@[expose] def faultTrace : List Action :=
  [.alloc 4 0, .assign (.var 2) (.var 4), .test (.neg (.eq (.var 2) (.read (.var 3) 0)))]

/-- This trace comes from a program. The new name occurs in neither the guard nor
the destination, and the symbolic rule for choice emits its test without evaluating it. -/
theorem faultTrace_generated :
    Emits (fun _ => none) faultTrace
      (.create (.var 2) 0
        (.branch (.eq (.var 2) (.read (.var 3) 0))
          (.assign (.var 2) .nil .done) .done .done), []) := by
  refine .step (.create (x := 4) ?_) (.step .no .done)
  simp [reserved, Code.names, Location.term, Term.names]

end Papers.symbolic_execution_formally_explained.Heap
