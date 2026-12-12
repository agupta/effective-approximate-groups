module

public import PolyCover
public import Mathlib.Data.Matrix.Mul
import PFR.TorsionEndgame

/-!
# The abelian bounded-exponent input

Use the Gowers–Green–Manners–Tao theorem as formalized by the PFR project
in Lean, with its precise certified exponent. This is the only module that
imports that development.
-/

@[expose] public section
namespace BGT.Poly
open scoped Pointwise

/-- Coset bound from the formalization of Marton's conjecture. -/
def abelianCost (m k : ℕ) : ℕ := m * k ^ (256 * m ^ 3 + 1)

theorem abelianCover {G : Type*} [CommGroup G] [Finite G] {m k : ℕ}
    (hm : 2 ≤ m) (hexp : ∀ x : G, x ^ m = 1) {A : Set G} (hne : A.Nonempty)
    (hd : Nat.card (A * A) ≤ k * Nat.card A) :
    ∃ H : Subgroup G, Nat.card H ≤ Nat.card A ∧ cosets A H ≤ abelianCost m k := by
  let S : Set (Additive G) := A
  have ht (x : Additive G) : m • x = 0 := hexp x.toMul
  have h : (Nat.card (S + S) : ℝ) ≤ (k : ℝ) * S.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact_mod_cast hd
  obtain ⟨H, c, hc, hH, hcov⟩ := torsion_PFR hm ht (show S.Nonempty from hne) h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hH
  let J := Subgroup.toAddSubgroup.symm H
  refine ⟨J, hH, (cosets_le_cover (R := (show Set G from c)) hcov).trans ?_⟩
  unfold abelianCost
  exact_mod_cast hc.le

end BGT.Poly
