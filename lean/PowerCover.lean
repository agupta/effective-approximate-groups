module

public import MartonTwo
import Mathlib.Tactic.Ring

/-!
# Transferring power bounds to Marton covers

This interface keeps the nilpotency class, exponent and tested power as
separate parameters. The conversion costs are independent of the class.
-/

@[expose] public section
noncomputable section

namespace BGT.Poly
open scoped Pointwise

universe u

/-- A bound for symmetric sets satisfying one power estimate. -/
def PowerCover (s m n k d : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ s →
    (∀ x : G, x ^ m = 1) → ∀ A : Set G, Small A k n →
      ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧ cosets A J ≤ d

def powerParam (n k : ℕ) : ℕ := 2 * k * (2 * k ^ 2) ^ n

def transferCost (m k d : ℕ) : ℕ := (2 * k ^ 2) ^ 3 * d * (2 * k * m)

variable {s n k m d b e : ℕ}

theorem powerParam_le (n k : ℕ) : powerParam n k ≤ (2 * k) ^ (1 + 2 * n) := by
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  rw [pow_add, pow_one, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

theorem transferCost_le (m k : ℕ) (hk : 0 < k) (hd : d ≤ (2 * k) ^ e) :
    transferCost m k d ≤ (2 * k) ^ (7 + e + m) := by
  have hb : 2 ≤ 2 * k := by omega
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hm : m ≤ (2 * k) ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  unfold transferCost
  calc
    _ ≤ ((2 * k) ^ 2) ^ 3 * (2 * k) ^ e * (2 * k * (2 * k) ^ m) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hd) (Nat.mul_le_mul_left _ hm)
    _ = _ := by
      rw [← pow_succ' (2 * k) m, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem PowerCover.diff {G : Type u} [Group G] [Group.IsNilpotent G]
    (bound : PowerCover.{u} s m n (powerParam n k) d) (hm : 0 < m) (hk : 0 < k)
    (hc : Group.nilpotencyClass G ≤ s) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (ha : A.Finite) (hne : A.Nonempty) (hd : (A * A⁻¹).ncard ≤ k * A.ncard)
    (hcost : transferCost m k d ≤ b) :
    ∃ (H : Subgroup G) (X : Set G), Finite H ∧ X.Finite ∧
      H ≤ Subgroup.closure A ∧ X ⊆ A ∧ Nat.card H ≤ A.ncard ∧
      X.ncard ≤ b ∧ A ⊆ X * (H : Set G) := by
  let P := Subgroup.closure A
  haveI : Finite P := finite_closure hm hexp ha
  have hA : A ⊆ P := Subgroup.subset_closure
  have hne' : (part A P).Nonempty :=
    ⟨⟨hne.choose, hA hne.choose_spec⟩, hne.choose_spec⟩
  have hd' : Nat.card (part A P * (part A P)⁻¹) ≤ k * Nat.card (part A P) := by
    rw [card_difference_part_of_subset hA, card_part_of_subset hA,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hd
  obtain ⟨J, hJ, hj⟩ := bound P ((Subgroup.nilpotencyClass_le P).trans hc)
    (exponent_subgroup hexp P) _ (popular_small hne' hk hd' n)
  obtain ⟨L, hL, hl⟩ := transfer_popular hm hk (exponent_subgroup hexp P) hne' hd' J hJ hj
  exact cover_in_closure L hL (hl.trans hcost)

theorem PowerCover.product {G : Type u} [Group G] [Group.IsNilpotent G]
    (bound : PowerCover.{u} s m n (powerParam n (k ^ 2)) d) (hm : 0 < m) (hk : 0 < k)
    (hc : Group.nilpotencyClass G ≤ s) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (ha : A.Finite) (hne : A.Nonempty) (hd : (A * A).ncard ≤ k * A.ncard)
    (hcost : transferCost m (k ^ 2) d ≤ b) :
    ∃ (H : Subgroup G) (X : Set G), Finite H ∧ X.Finite ∧
      H ≤ Subgroup.closure A ∧ X ⊆ A ∧ Nat.card H ≤ A.ncard ∧
      X.ncard ≤ b ∧ A ⊆ X * (H : Set G) := by
  let P := Subgroup.closure A
  haveI : Finite P := finite_closure hm hexp ha
  have hA : A ⊆ P := Subgroup.subset_closure
  have hne' : (part A P).Nonempty :=
    ⟨⟨hne.choose, hA hne.choose_spec⟩, hne.choose_spec⟩
  have hd' : Nat.card (part A P * part A P) ≤ k * Nat.card (part A P) := by
    rw [card_product_part_of_subset hA, card_part_of_subset hA,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hd
  apply bound.diff hm (Nat.pow_pos hk) hc hexp ha hne _ hcost
  have hi := difference_of_doubling hne' hd'
  rwa [card_difference_part_of_subset hA, card_part_of_subset hA,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hi

end BGT.Poly
