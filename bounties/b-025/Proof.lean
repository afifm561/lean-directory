import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  rcases Classical.em (p.shares = 0) with hs | hs
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ite_true, Nat.zero_add,
      Nat.min_self]
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]
      exact Nat.le_refl _
  · have hmin : min (min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        (p.shares + min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1))
        = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) :=
      Nat.min_eq_left (Nat.le_add_left _ p.shares)
    simp only [addLiq, removeLiq, hs, ite_false, hmin]
    have key0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
        ≤ a0 * p.shares := by
      rcases Classical.em (p.r0 = 0) with hr0 | hr0
      · simp [hr0]
      · calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r0
            ≤ (a0 * p.shares / p.r0) * p.r0 :=
              Nat.mul_le_mul_right p.r0 (Nat.min_le_left _ _)
          _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
        ≤ a1 * p.shares := by
      rcases Classical.em (p.r1 = 0) with hr1 | hr1
      · simp [hr1]
      · calc min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) * p.r1
            ≤ (a1 * p.shares / p.r1) * p.r1 :=
              Nat.mul_le_mul_right p.r1 (Nat.min_le_right _ _)
          _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    constructor
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      have hc := Nat.mul_comm (min (a0 * p.shares / p.r0)
        (a1 * p.shares / p.r1)) a0
      have hc2 := Nat.mul_comm p.shares a0
      omega
    · apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      have hc := Nat.mul_comm (min (a0 * p.shares / p.r0)
        (a1 * p.shares / p.r1)) a1
      have hc2 := Nat.mul_comm p.shares a1
      omega
