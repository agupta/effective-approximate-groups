module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# Polynomial subgroup covers in class three

Only standard Mathlib definitions appear in these statements. The ambient
group may be infinite. The covering subgroup and the set of representatives
are both finite and the representatives may be taken from the input.
-/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- Marton's covering conclusion in nilpotency class at most three and
exponent dividing `m`, for product doubling. -/
def MartonThree : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → 1 ≤ k →
    ∀ (G : Type*) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 3 →
      (∀ x : G, x ^ m = 1) →
      ∀ A : Set G, A.Finite → A.Nonempty → (A * A).ncard ≤ k * A.ncard →
        ∃ (H : Subgroup G) (X : Set G), Finite H ∧ X.Finite ∧
          H ≤ Subgroup.closure A ∧ X ⊆ A ∧ Nat.card H ≤ A.ncard ∧
          X.ncard ≤ (2 * k) ^ (30200000 * m ^ 3) ∧ A ⊆ X * (H : Set G)

/-- The right-difference version gives a cover by left cosets. -/
def MartonThreeDiff : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → 1 ≤ k →
    ∀ (G : Type*) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 3 →
      (∀ x : G, x ^ m = 1) →
      ∀ A : Set G, A.Finite → A.Nonempty → (A * A⁻¹).ncard ≤ k * A.ncard →
        ∃ (H : Subgroup G) (X : Set G), Finite H ∧ X.Finite ∧
          H ≤ Subgroup.closure A ∧ X ⊆ A ∧ Nat.card H ≤ A.ncard ∧
          X.ncard ≤ (2 * k) ^ (15100000 * m ^ 3) ∧ A ⊆ X * (H : Set G)

end BGT
