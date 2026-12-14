module

public import EffectiveBGT.TwoStep
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier

/-!
# Reduction to finite generated subgroups
-/

@[expose] public section
namespace BGT.Poly
open scoped Pointwise IsMulCommutative
open Subgroup (center)

variable {G : Type*} [Group G] {m : ℕ}

/-- Quotient by the center, then apply Schreier to the finite-index center. -/
theorem finite_nilpotent [Group.IsNilpotent G] (hm : 0 < m)
    [Group.FG G] (hexp : ∀ x : G, x ^ m = 1) : Finite G := by
  revert hexp
  rename_i hfg
  revert hfg
  apply Group.nilpotent_center_quotient_ind
    (P := fun H _ _ => ∀ [Group.FG H], (∀ x : H, x ^ m = 1) → Finite H)
  · intro H _ _ _ _
    infer_instance
  · intro H _ _ ih _ he
    have : Finite (H ⧸ center H) := ih (exponent_quotient he _)
    have : (center H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    apply (Subgroup.finite_iff_finite_and_finiteIndex (center H)).mpr
    refine ⟨CommGroup.finite_of_fg_isMulTorsion _ ?_, inferInstance⟩
    exact fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, exponent_subgroup he _ x⟩

theorem finite_closure [Group.IsNilpotent G] (hm : 0 < m) (hexp : ∀ x : G, x ^ m = 1)
    {A : Set G} (ha : A.Finite) : Finite (Subgroup.closure A) := by
  have : Finite A := ha
  exact finite_nilpotent hm (exponent_subgroup hexp _)

theorem part_image_of_subset {A : Set G} {H : Subgroup G} (ha : A ⊆ H) :
    H.subtype '' part A H = A := by
  apply Set.image_preimage_eq_of_subset
  rintro x hx
  exact ⟨⟨x, ha hx⟩, rfl⟩

theorem card_part_of_subset {A : Set G} {H : Subgroup G} (ha : A ⊆ H) :
    Nat.card (part A H) = Nat.card A := by rw [card_part, Set.inter_eq_self_of_subset_left ha]

theorem card_product_part_of_subset {A : Set G} {H : Subgroup G} (ha : A ⊆ H) :
    Nat.card (part A H * part A H) = Nat.card (A * A) := by
  rw [← Nat.card_image_of_injOn (H.subtype_injective.injOn (s := part A H * part A H)),
    Set.image_mul, part_image_of_subset ha]

theorem card_difference_part_of_subset {A : Set G} {H : Subgroup G} (ha : A ⊆ H) :
    Nat.card (part A H * (part A H)⁻¹) = Nat.card (A * A⁻¹) := by
  rw [← Nat.card_image_of_injOn (H.subtype_injective.injOn (s := part A H * (part A H)⁻¹)),
    Set.image_mul, Set.image_inv, part_image_of_subset ha]

/-- Transfer a finite cover inside the generated subgroup to the ambient group. -/
theorem cover_in_closure {A : Set G} [Finite (Subgroup.closure A)] {d : ℕ}
    (J : Subgroup (Subgroup.closure A)) (hJ : Nat.card J ≤ Nat.card (part A (Subgroup.closure A)))
    (hc : cosets (part A (Subgroup.closure A)) J ≤ d) :
    ∃ (H : Subgroup G) (X : Set G), Finite H ∧ X.Finite ∧
      H ≤ Subgroup.closure A ∧ X ⊆ A ∧ Nat.card H ≤ A.ncard ∧
      X.ncard ≤ d ∧ A ⊆ X * (H : Set G) := by
  let P := Subgroup.closure A
  obtain ⟨R, hr, he, hcov⟩ := cosets_cover (part A P) J
  have ha : A ⊆ P := Subgroup.subset_closure
  refine ⟨J.map P.subtype, P.subtype '' R, ?_, (Set.toFinite R).image _,
    Subgroup.map_subtype_le _, ?_, ?_, ?_, ?_⟩
  · exact Finite.of_equiv J (J.equivMapOfInjective _ P.subtype_injective).toEquiv
  · exact (Set.image_mono hr).trans (part_image_of_subset ha).le
  · rw [Subgroup.card_map_of_injective P.subtype_injective, ← Nat.card_coe_set_eq,
      ← card_part_of_subset ha]
    exact hJ
  · rw [← Nat.card_coe_set_eq, Nat.card_image_of_injOn P.subtype_injective.injOn, he]
    exact hc
  · rw [Subgroup.coe_map, ← Set.image_mul]
    exact (part_image_of_subset ha).ge.trans (Set.image_mono hcov)

end BGT.Poly
