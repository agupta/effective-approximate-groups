module
public import ConstPowerStatement
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
noncomputable section
namespace BGT.CP
open Classical Finset
open scoped Pointwise

def sliceLoss (k : ℕ) := k^4 * expense k (depth k) (2*radiusInv k)

/-- A single subgroup inside the fourth power controls all subsets with
prescribed orders of pairwise differences. For a common exponent p the
factor involving the orders is p raised to a cubic logarithm. -/
def AbelianSlices : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (G : Type) [CommGroup G] [DecidableEq G] (A : Finset G),
    (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
    (∀ n : ℕ, (A^(n+1)).card ≤ k^n * A.card) →
    ∃ (H : Subgroup G) (P : Finset G), (P:Set G) = H ∧ P.Nonempty ∧ P ⊆ A^4 ∧
      CosetNormal (Global.total G) P 0 0 1 ∧
      ∀ (L : Finset ℕ) (Y : Finset G), Y ⊆ A →
        (∀ x ∈ Y, ∀ y ∈ Y, ∃ n ∈ L, 0 < n ∧ (x⁻¹*y)^n = 1) →
        let D := sliceLoss k * (∑ n ∈ L, n)^coords k
        Y.card ≤ D * P.card ∧ (Y.image (QuotientGroup.mk (s := H))).card ≤ D

def gridParam (k : ℕ) := (8*k^2)^2

/-- A relative Bogolyubov statement on prime grids, uniform in ambient
dimension. No symmetry or identity membership is imposed on the input. -/
def PrimeGrid : Prop :=
  ∀ (k N p : ℕ) [Fact p.Prime], 1 ≤ k → 4 < p → N * sliceLoss (gridParam k) < p →
    ∀ (V : Type) [AddCommGroup V] [DecidableEq V] [Module (ZMod p) V] [Fintype V]
      (E : Finset V), Fintype.card V ≤ N*E.card → (E + E).card ≤ k*E.card →
      ∃ H : Submodule (ZMod p) V, (H : Set V) ⊆ (↑(E+E-(E+E)) : Set V) ∧
        Module.finrank (ZMod p) V ≤ Module.finrank (ZMod p) H + coords (gridParam k) + 1

end BGT.CP
