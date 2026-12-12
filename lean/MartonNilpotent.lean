module

public import MartonNilpotentStatement
public import NilpotentCover
import Mathlib.Tactic.Ring

/-!
# Marton covers for nilpotent groups of fixed class and bounded exponent

For product doubling `k` we obtain at most `(2k)^(256 m³ 52^s)` left
cosets of a subgroup of order at most the set size. All constants are
independent of the number of generators and the size of the ambient group.
-/

@[expose] public section

namespace BGT

namespace Poly

variable {m k : ℕ}

theorem mk_le_abelianCost (m k : ℕ) : m * k ≤ abelianCost m k :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _)

/-- The weight `m*k` absorbs exactly the extra factor in the recurrence. -/
theorem nilCost_pow (m k s : ℕ) :
    nilCost m k s ^ 25 * (m * k) ≤ abelianCost m k ^ (26 ^ s) := by
  induction s with
  | zero => simpa [nilCost] using mk_le_abelianCost m k
  | succ s ih =>
    cases s with
    | zero =>
      change abelianCost m k ^ 25 * (m * k) ≤ abelianCost m k ^ 26
      rw [pow_succ (abelianCost m k) 25]
      exact Nat.mul_le_mul_left _ (mk_le_abelianCost m k)
    | succ s =>
      rw [show 26 ^ (s.succ + 1) = 26 ^ s.succ * 26 from pow_succ _ _, pow_mul]
      apply le_trans _ (Nat.pow_le_pow_left ih 26)
      change (m * k * nilCost m k (s+1) ^ 26) ^ 25 * (m * k) ≤ _
      exact le_of_eq (by ring)

theorem powerParam_exp (s k : ℕ) : powerParam (testLength s) k ≤ (2 * k) ^ (12 * 2 ^ s) := by
  by_cases hk : k = 0
  · simp [powerParam, hk]
  apply (powerParam_le _ _).trans
  apply Nat.pow_le_pow_right (by omega : 0 < 2 * k)
  have := testLength_eq s
  omega

theorem abelianCost_exp (s : ℕ) (hm : 2 ≤ m) (hk : 0 < k) :
    abelianCost m (powerParam (testLength s) k) ≤ (2 * k) ^ (3096 * m ^ 3 * 2 ^ s) := by
  have hb : 2 ≤ 2 * k := by omega
  have hu : m ≤ (2 * k) ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  have hc : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
  have hm' : 1 ≤ m ^ 3 := by omega
  have h₂ : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  unfold abelianCost
  apply (Nat.mul_le_mul hu (Nat.pow_le_pow_left (powerParam_exp s k) _)).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by omega : 0 < 2 * k)
  calc
    _ ≤ m ^ 3 * 2 ^ s + 12 * 2 ^ s * (257 * m ^ 3) :=
      Nat.add_le_add (hc.trans (Nat.le_mul_of_pos_right _ h₂)) (Nat.mul_le_mul_left _ (by omega))
    _ = 3085 * m ^ 3 * 2 ^ s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem nil_transfer_cost (s : ℕ) (hm : 2 ≤ m) (hk : 0 < k) :
    transferCost m k (nilCost m (powerParam (testLength s) k) s) ≤
      (2 * k) ^ (128 * m ^ 3 * 52 ^ s) := by
  let q := powerParam (testLength s) k
  let d := nilCost m q s
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos (by decide) hk)
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)))
  have hb : 2 ≤ 2 * k := by omega
  have hd : d ^ 25 ≤ (2 * k) ^ (3096 * m ^ 3 * 52 ^ s) := by
    have hu : d ^ 25 ≤ abelianCost m q ^ (26 ^ s) :=
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0 < m) hq)).trans (nilCost_pow _ _ _)
    apply (hu.trans (Nat.pow_le_pow_left (abelianCost_exp s hm hk) _)).trans_eq
    rw [← pow_mul, mul_assoc (3096 * m ^ 3), ← mul_pow]
    rfl
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hu : m ≤ (2 * k) ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  have hc : 8 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  have hm' : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
  have he : m ^ 3 ≤ m ^ 3 * 52 ^ s := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  apply (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp
  unfold transferCost
  rw [mul_pow, mul_pow, mul_pow (2 * k) m]
  apply (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _) hd)
    (Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_left hu _))).trans
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by omega : 0 < 2 * k)
  simp only [mul_assoc]
  rw [← mul_assoc (m ^ 3) (52 ^ s) 25, ← mul_assoc 128 (m ^ 3 * 52 ^ s) 25]
  omega

end Poly
open Poly

/-- Polynomial subgroup cover in every fixed class, right-difference form. -/
theorem martonNilpotentDiff : MartonNilpotentDiff := by
  intro s m k hm hk G _ _ hc hexp A ha hne hd
  apply (nil_power s hm (k := powerParam (testLength s) k) (by
    unfold powerParam
    exact Nat.mul_pos (Nat.mul_pos (by decide) hk)
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk))))).diff
    (by omega) hk hc hexp ha hne hd
  exact nil_transfer_cost s hm hk

/-- Polynomial subgroup cover in every fixed class, product form. -/
theorem martonNilpotent : MartonNilpotent := by
  intro s m k hm hk G _ _ hc hexp A ha hne hd
  have hk' : 0 < k ^ 2 := Nat.pow_pos hk
  apply (nil_power s hm (k := powerParam (testLength s) (k ^ 2)) (by
    unfold powerParam
    exact Nat.mul_pos (Nat.mul_pos (by decide) hk')
      (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk'))))).product
    (by omega) hk hc hexp ha hne hd
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  exact ((nil_transfer_cost s hm hk').trans
    (Nat.pow_le_pow_left ht _)).trans_eq (by rw [← pow_mul]; congr 1; ring)

end BGT
