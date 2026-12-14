module

public import EffectiveBGT.MartonStatement
public import EffectiveBGT.LocalFinite
public import EffectiveBGT.PolyPopular

/-!
# Marton covers for groups of class at most two and bounded exponent

The proof applies to small product sets and to small right-difference sets.
In the latter case the answer uses left cosets. No finiteness assumption
on the ambient group is needed.
-/

@[expose] public section
namespace BGT
open scoped Pointwise

namespace Poly

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {m k : ℕ}

/-- Pass a cover of the popular differences back to the original set.
Neither symmetry nor a small tripling hypothesis is needed here. -/
theorem transfer_popular (hm : 0 < m) (hk : 0 < k) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (hne : A.Nonempty) (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A)
    {d : ℕ} (H : Subgroup G) (hH : Nat.card H ≤ Nat.card (popular A k))
    (hc : cosets (popular A k) H ≤ d) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧
      cosets A J ≤ (2 * k ^ 2) ^ 3 * d * (2 * k * m) := by
  have hp : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
  obtain ⟨J, _, hJ, hj⟩ := trim_cover hm hexp hp (Nat.mul_pos (by decide) hk) A H
    (hH.trans (popular_upper hne k))
  have hi := (cosets_of_popular hne hd H).trans (Nat.mul_le_mul_left _ hc)
  rw [← pow_succ'] at hi
  exact ⟨J, hJ, hj.trans (Nat.mul_le_mul_right _ hi)⟩

/-- Absorb the constants of the power-set reduction into a simple exponent. -/
theorem classTwo_cost (hm : 2 ≤ m) (hk : 0 < k) :
    let q := 2 * k * (2 * k ^ 2) ^ 19
    (2 * k ^ 2) ^ 3 * (m * q * abelianCost m q ^ 26) * (2 * k * m) ≤
      (2 * k) ^ (260000 * m ^ 3) := by
  intro q
  let b := 2 * k
  have hb : 2 ≤ b := by unfold b; omega
  have hb' : 0 < b := by omega
  have ht : 2 * k ^ 2 ≤ b ^ 2 := by
    unfold b
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hq : q ≤ b ^ 39 := by
    calc
      _ ≤ b * (b ^ 2) ^ 19 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left ht _)
      _ = _ := by ring
  have hmp : m ≤ b ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  have ha : abelianCost m q ≤ b ^ m * (b ^ 39) ^ (256 * m ^ 3 + 1) :=
    Nat.mul_le_mul hmp (Nat.pow_le_pow_left hq _)
  have h₈ : 8 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  have h₃ : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (b ^ 2) ^ 3 * (b ^ m * b ^ 39 *
        (b ^ m * (b ^ 39) ^ (256 * m ^ 3 + 1)) ^ 26) * (b * b ^ m) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ht _)
        (Nat.mul_le_mul (Nat.mul_le_mul hmp hq) (Nat.pow_le_pow_left ha _)))
        (Nat.mul_le_mul_left _ hmp)
    _ = b ^ (1060 + 28 * m + 259584 * m ^ 3) := by
      rw [← pow_succ' b m, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul,
        ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ b ^ (260000 * m ^ 3) := Nat.pow_le_pow_right hb' (by omega)

theorem finite_two_diff (hm : 2 ≤ m) (hk : 0 < k)
    (hc : Group.nilpotencyClass G ≤ 2) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (hne : A.Nonempty) (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧ cosets A J ≤ (2 * k) ^ (260000 * m ^ 3) := by
  obtain ⟨H, hH, hc'⟩ := (popular_small hne hk hd 19).classTwo le_rfl hm hexp hc
  obtain ⟨J, hJ, hj⟩ := transfer_popular (by omega) hk hexp hne hd H hH hc'
  exact ⟨J, hJ, hj.trans (classTwo_cost hm hk)⟩

theorem finite_two (hm : 2 ≤ m) (hk : 0 < k)
    (hc : Group.nilpotencyClass G ≤ 2) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (hne : A.Nonempty) (hd : Nat.card (A * A) ≤ k * Nat.card A) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧ cosets A J ≤ (2 * k) ^ (520000 * m ^ 3) := by
  have ht : 2 * k ^ 2 ≤ (2 * k) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  obtain ⟨J, hJ, hj⟩ := finite_two_diff hm (Nat.pow_pos hk) hc hexp hne
    (difference_of_doubling hne hd)
  exact ⟨J, hJ, (hj.trans (Nat.pow_le_pow_left ht _)).trans_eq (by rw [← pow_mul]; congr 1; ring)⟩

end Poly

open Poly

/-- Marton's covering theorem in class at most two, right-difference form. -/
theorem martonTwoDiff : MartonTwoDiff := by
  intro m k hm hk G _ _ hc hexp A ha hne hd
  let P := Subgroup.closure A
  have : Finite P := finite_closure (by omega) hexp ha
  have hA : A ⊆ P := Subgroup.subset_closure
  have hne' : (part A P).Nonempty :=
    ⟨⟨hne.choose, hA hne.choose_spec⟩, hne.choose_spec⟩
  have hd' : Nat.card (part A P * (part A P)⁻¹) ≤ k * Nat.card (part A P) := by
    rw [card_difference_part_of_subset hA, card_part_of_subset hA,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hd
  obtain ⟨J, hJ, hj⟩ := finite_two_diff hm hk ((Subgroup.nilpotencyClass_le P).trans hc)
    (exponent_subgroup hexp P) hne' hd'
  exact cover_in_closure J hJ hj

/-- Marton's covering theorem in class at most two, product form. -/
theorem martonTwo : MartonTwo := by
  intro m k hm hk G _ _ hc hexp A ha hne hd
  let P := Subgroup.closure A
  have : Finite P := finite_closure (by omega) hexp ha
  have hA : A ⊆ P := Subgroup.subset_closure
  have hne' : (part A P).Nonempty :=
    ⟨⟨hne.choose, hA hne.choose_spec⟩, hne.choose_spec⟩
  have hd' : Nat.card (part A P * part A P) ≤ k * Nat.card (part A P) := by
    rw [card_product_part_of_subset hA, card_part_of_subset hA,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hd
  obtain ⟨J, hJ, hj⟩ := finite_two hm hk ((Subgroup.nilpotencyClass_le P).trans hc)
    (exponent_subgroup hexp P) hne' hd'
  exact cover_in_closure J hJ hj

end BGT
