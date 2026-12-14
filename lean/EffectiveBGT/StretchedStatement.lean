module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Nilpotent

/-! A one-scale stretched growth gap with an absolute volume hypothesis. -/

@[expose] public section
namespace BGT
open scoped Pointwise

/-- An absolute growth bound at a single radius, with a positive power
of the logarithm in the exponent. The logarithm is natural. -/
def StretchedGrowthGap : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    ((S^R).card : ℝ) ≤ (R:ℝ)^((Real.log R)^((1:ℝ)/500) / 4194304) →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A relative version for alphabets with a specified size bound. -/
def StretchedGrowthSmallAlphabet : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1 : G) ∈ S → (∀ x ∈ S, x⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ R : ℕ, 16 ≤ R →
    let d := (Real.log R)^((1:ℝ)/500) / 4194304
    (S.card:ℝ) ≤ (R:ℝ)^(1+16*d) →
    ((S^R).card : ℝ) ≤ (R:ℝ)^d * S.card →
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

end BGT
