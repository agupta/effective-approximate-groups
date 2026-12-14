module

public import EffectiveBGT.MartonThreeStatement
public import EffectiveBGT.PowerCover
public import EffectiveBGT.ThreeStep

/-!
# Marton covers in nilpotency class at most three
-/

@[expose] public section
namespace BGT

namespace Poly

variable {m k : ℕ}

def threeCost (m k : ℕ) : ℕ := m * k * twoCost m k ^ 26

theorem power_three (hm : 2 ≤ m) : PowerCover 3 m 43 k (threeCost m k) := by
  intro G _ _ _ hc hexp A h
  exact h.classThree le_rfl hm hexp hc

theorem abelianCost_le {b q e : ℕ} (hb : 2 ≤ b) (hq : q ≤ b ^ e) :
    abelianCost m q ≤ b ^ (m + e * (256 * m ^ 3 + 1)) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
    (Nat.pow_le_pow_left hq _)

theorem stepCost_le {b q e t u : ℕ} (hb : 2 ≤ b) (hq : q ≤ b ^ e) (ht : t ≤ b ^ u) :
    m * q * t ^ 26 ≤ b ^ (m + e + u * 26) := by
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)) hq)
    (Nat.pow_le_pow_left ht _)

theorem classThree_cost (hm : 2 ≤ m) (hk : 0 < k) :
    transferCost m k (threeCost m (powerParam 43 k)) ≤ (2 * k) ^ (15100000 * m ^ 3) := by
  have hb : 2 ≤ 2 * k := by omega
  have hq : powerParam 43 k ≤ (2 * k) ^ 87 := powerParam_le _ _
  have h₁ := abelianCost_le (m := m) hb hq
  have h₂ := stepCost_le (m := m) hb hq h₁
  have h₃ := stepCost_le (m := m) hb hq h₂
  apply (transferCost_le m k hk h₃).trans
  apply Nat.pow_le_pow_right (by omega : 0 < 2 * k)
  have he : 8 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  have hm' : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
  omega

end Poly

open Poly

/-- Polynomial cover for small right-difference sets in nilpotency class at most three. -/
theorem martonThreeDiff : MartonThreeDiff := by
  intro m k hm hk G _ _ hc hexp A ha hne hd
  exact (power_three hm).diff (by omega) hk hc hexp ha hne hd (classThree_cost hm hk)

/-- Polynomial cover for small product doubling in nilpotency class at most three. -/
theorem martonThree : MartonThree := by
  intro m k hm hk G _ _ hc hexp A ha hne hd
  apply (power_three hm).product (by omega) hk hc hexp ha hne hd
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  exact ((classThree_cost hm (Nat.pow_pos hk)).trans
    (Nat.pow_le_pow_left ht _)).trans_eq (by rw [← pow_mul]; congr 1; ring)

end BGT
