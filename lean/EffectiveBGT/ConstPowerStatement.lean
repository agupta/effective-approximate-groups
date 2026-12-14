module
public import EffectiveBGT.CPParams
public import EffectiveBGT.TotalGroup

@[expose] public section
namespace BGT.CP
open scoped Pointwise

/-- An inner proper symmetric coset progression, with covering by
translates centred in the original set. -/
def Conclusion {G : Type} [Group G] [DecidableEq G] (k : ℕ) (A : Finset G) : Prop :=
  ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A^4 ∧
    A.card ≤ loss k * P.card ∧ r ≤ rankBound k ∧
    CosetNormal (Global.total G) P r 1 1 ∧
    ∃ T ⊆ A, T.card ≤ k^4 * loss k ∧ A ⊆ T * P

/-- Abelian constant-power progression theorem for a symmetric set
containing the identity, assuming only a bound on iterated growth. -/
def AbelianGrowth : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (G : Type) [CommGroup G] [DecidableEq G] (A : Finset G),
    (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
    (∀ n : ℕ, (A^(n+1)).card ≤ k^n * A.card) → Conclusion k A

/-- Abelian constant-power progression theorem in the global
approximate-group formulation, with arbitrary covering centres. -/
def AbelianProgression : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [CommGroup G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) → Conclusion k A

/-- The same inner structure assuming small doubling alone. -/
def AbelianDoubling : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (G : Type) [CommGroup G] [DecidableEq G] (A : Finset G),
    (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
    (A^2).card ≤ k*A.card → Conclusion (k^2) A

end BGT.CP
