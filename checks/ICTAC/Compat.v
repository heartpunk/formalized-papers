From Stdlib Require Import Arith.PeanoNat.
Module Arith_prebase.
  Lemma lt_n_Sm_le (n m : nat) : n < S m -> n <= m.
  Proof. apply Nat.succ_le_mono. Qed.
End Arith_prebase.
Module Lt.
  Lemma le_lt_or_eq_stt (n m : nat) : n <= m -> n < m \/ n = m.
  Proof. apply Nat.lt_eq_cases. Qed.
End Lt.
