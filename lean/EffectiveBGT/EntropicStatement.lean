module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.TypeStar

/-!
# Entropic Marton theorem with explicit finite sums

There are no measure-theoretic conventions hidden in this statement. The
quotient uses independent samples and right division. `Real.log` is the
natural logarithm and the contribution of a point with zero mass is zero.
-/

@[expose] public section

namespace BGT

open Classical in
/-- Entropic Marton bound in every fixed class and exponent. -/
def EntropicMartonNilpotent : Prop :=
  ∀ s m : ℕ, 2 ≤ m →
    ∀ (G : Type*) [Group G] [Fintype G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ s →
      (∀ x : G, x ^ m = 1) →
      ∀ p q : G → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
        (∀ x, 0 ≤ q x) → (∑ x, q x) = 1 →
        let entropy (a : G → ℝ) := ∑ x, a x * (-Real.log (a x))
        let dist (a b : G → ℝ) :=
          entropy (fun z => ∑ y, a (z * y) * b y) - (entropy a + entropy b) / 2
        ∃ H : Subgroup G,
          let u (x : G) := if x ∈ H then (Nat.card H : ℝ)⁻¹ else 0
          dist p u + dist q u ≤ (13 + 3072 * (m : ℝ) ^ 3 * 52 ^ s) * dist p q

end BGT
