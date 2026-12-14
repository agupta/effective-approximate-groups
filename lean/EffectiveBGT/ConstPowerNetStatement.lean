module
public import EffectiveBGT.NANet
public import EffectiveBGT.NAScale

@[expose] public noncomputable section
namespace BGT.NA
open scoped Pointwise

/-- All bounds for this reduction are explicit. k bounds the
eightieth power relative to D. m is the desired shrinking horizon.
B bounds the number of net points. -/
def tolInv (k m : ℕ) := 1000*precision (CP.coords k) (2*m)
def width (k m : ℕ) := 10000000*k^2*(tolInv k m)^2
def shrinkLoss (k m B : ℕ) :=
  CP.shrink k * price (CP.coords k) (2*m) (width k m ^ B)

/-- A finite noncommutative almost-period lemma at a fixed power.
The covering bound is independent of the horizon and net size.
The condition on the net is stated explicitly in NetAt. -/
def NetReduction : Prop :=
  ∀ (k m : ℕ), 0 < k → let T := width k m
    ∀ (G : Type) [Group G] [DecidableEq G] (D E : Finset G),
      (1:G) ∈ D → (∀ x ∈ D, x⁻¹ ∈ D) → (D^80).card ≤ k*D.card →
      Steps D E (layers k T) → ∀ N : Net D E T,
      ∃ W : Finset G, (1:G) ∈ W ∧ (∀ x ∈ W, x⁻¹ ∈ W) ∧ W^m ⊆ D^8 ∧
        D.card ≤ shrinkLoss k m (Fintype.card N.I) * W.card ∧
        ∃ Z : Finset G, Z ⊆ W^3 ∧ (Z.card:ℝ) ≤ coverK (CP.coords k) ∧ W^2 ⊆ Z*W

end BGT.NA
