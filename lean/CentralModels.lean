module

public import LiftPair
public import TwoStep
import Mathlib.Tactic.Ring

/-!
# Lifting models through a general central extension

The projection and central models control the outer pairing on a dense
rectangle. No restriction on the nilpotency class enters the rectangle
estimate. If the rectangle can be converted into a suitable section, a cover
on that section can be pulled back while keeping the exact subgroup size.
-/

@[expose] public section
noncomputable section

namespace BGT.Poly
open scoped Pointwise
open Subgroup (center)

variable {G : Type*} [Group G] [Finite G] {A : Set G} {m n k d : ℕ}

theorem dense_slice (H : Subgroup G) (h : Nat.card G ≤ d * Nat.card A) :
    Nat.card H ≤ d * Nat.card (part (A⁻¹ * A) H) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H.index from
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  rw [Subgroup.index_mul_card, mul_left_comm]
  exact h.trans (Nat.mul_le_mul_left _ ((card_le_cosets_mul _ _).trans
    (Nat.mul_le_mul_right _ (cosets_le_index _ _))))

namespace Small

/-- A polynomial cover of the projection and of the central slice controls
the pairing of the projection model with its own centre. -/
theorem topRectangle (h : Small A k n) (P : Subgroup (G ⧸ center G))
    (N : Subgroup (center G)) (hP : Nat.card P ≤ Nat.card (modCenter G '' A))
    (hp : cosets (modCenter G '' A) P ≤ d)
    (hnc : cosets (part (A ^ 16) (center G)) N ≤ d) :
    ∃ (T : Set (center P)) (S : Set P) (U : Set (center G ⧸ N)),
      T.Nonempty ∧ S.Nonempty ∧
      (∀ y ∈ T, ∀ x ∈ S, QuotientGroup.mk' N (topPair P.subtype y x) ∈ U) ∧
      Nat.card (center P) * Nat.card P * Nat.card U ≤ d ^ 3 * (Nat.card T * Nat.card S) := by
  let Z := center G
  let π := modCenter G
  let V := π '' A
  let S := part (V ^ 2) P
  let T := part (S⁻¹ * S) (center P)
  let U := QuotientGroup.mk' N '' part (A ^ 16) Z
  have hV : Small V k 0 := by
    refine ⟨⟨1, h.one, map_one _⟩, by unfold V; rw [← Set.image_inv, h.symm], ?_⟩
    rw [pow_zero]
    have hn' : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨(h.nonempty.image π).to_subtype, inferInstance⟩
    rw [show (1 : Set (G ⧸ center G)) = {1} from rfl, Nat.card_coe_set_eq, Set.ncard_singleton]
    exact Nat.mul_pos h.k_pos hn'
  have hS : Nat.card P ≤ d * Nat.card S := hV.dense_model hP hp
  have hT : Nat.card (center P) ≤ d * Nat.card T := dense_slice (center P) hS
  have hU : Nat.card U ≤ d := by
    unfold U
    rw [← cosets_ker, QuotientGroup.ker_mk']
    exact hnc
  have hs : S.Nonempty := ⟨1, one_mem_part P (Set.one_mem_pow hV.one)⟩
  have ht : T.Nonempty := ⟨1, one_mem_part (center P) (by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x⁻¹, Set.inv_mem_inv.mpr hx, x, hx, inv_mul_cancel _⟩)⟩
  refine ⟨T, S, U, ht, hs, ?_, (Nat.mul_le_mul (Nat.mul_le_mul hT hS) hU).trans_eq (by ring)⟩
  intro y hy x hx
  have ha : P.subtype y.val ∈ π '' (A ^ 4) := by
    rw [Set.image_pow]
    have hy' : y.val ∈ S * S := by
      have hinv : S⁻¹ = S := by unfold S; rw [part_inv, hV.inv_power]
      change y.val ∈ S⁻¹ * S at hy
      rwa [hinv] at hy
    change P.subtype y.val ∈ V ^ 4
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact part_mul (V ^ 2) (V ^ 2) P hy'
  have hb : P.subtype x ∈ π '' (A ^ 4) := by
    rw [Set.image_pow]
    exact Set.pow_subset_pow_right hV.one (by decide : 2 ≤ 4) (show P.subtype x ∈ V ^ 2 from hx)
  obtain ⟨a, ha, ea⟩ := ha
  obtain ⟨b, hb, eb⟩ := hb
  refine ⟨topPair P.subtype y x, ?_, rfl⟩
  change ((topPair P.subtype y x : center G) : G) ∈ A ^ 16
  rw [topPair_apply P.subtype y x ea eb]
  exact h.commutator_mem ha hb

/-- The order bound on a central model can be transferred to any lift
which contains the whole centre. -/
theorem liftModel (h : Small A k n)
    (P : Subgroup (G ⧸ center G)) (N : Subgroup (center G))
    (hp : cosets (modCenter G '' A) P ≤ d)
    (hN : Nat.card N ≤ Nat.card (part (A ^ 16) (center G)))
    (hnc : cosets (part (A ^ 16) (center G)) N ≤ d)
    (K : Subgroup P) (D : Subgroup (center G ⧸ N)) {t : ℕ}
    (hK : K.index ≤ t) (hD : Nat.card D ≤ t) :
    let H := (K.map P.subtype).comap (modCenter G)
    let E := (D.comap (QuotientGroup.mk' N)).map (center G).subtype
    let I := E.subgroupOf H
    I.Normal ∧ cosets A H ≤ t * d ∧
      Nat.card I ≤ t * d * Nat.card (part (part (A ^ 32) H) I) := by
  intro H E I
  have hz : center G ≤ H := by
    have hh := Subgroup.ker_le_comap (modCenter G) (K.map P.subtype)
    rwa [show (modCenter G).ker = center G from QuotientGroup.ker_mk' _] at hh
  have hn : E.Normal := central_normal (Subgroup.map_subtype_le _)
  refine ⟨hn.subgroupOf H, ?_, ?_⟩
  · unfold H
    rw [cosets_comap, mul_comm t]
    exact (cosets_subgroup _ _ _).trans (Nat.mul_le_mul hp hK)
  · apply enlarge_central_model (center G) H hz N D _ hD
    let C := part (A ^ 16) (center G)
    have hsub : C⁻¹ * C ⊆ part (A ^ 32) (center G) := by
      have hc' : C⁻¹ = C := by unfold C; rw [part_inv, h.inv_power]
      rw [hc', show 32 = 16 + 16 from rfl, pow_add]
      exact part_mul _ _ _
    exact hN.trans ((card_le_cosets_mul C N).trans (Nat.mul_le_mul hnc
      (Nat.card_mono (Set.toFinite _) (part_mono hsub))))

theorem liftCover [Group.IsNilpotent G] (h : Small A k n) (hm : 0 < m)
    (hexp : ∀ x : G, x ^ m = 1) (H : Subgroup G) (I : Subgroup H) [I.Normal]
    {l u : ℕ} (hn : 1 + (2 + l) ≤ n)
    (hH : cosets A H ≤ d)
    (hI : Nat.card I ≤ d * Nat.card (part (part (A ^ l) H) I))
    (R : Subgroup (H ⧸ I)) (hR : Nat.card R ≤ Nat.card (QuotientGroup.mk' I '' part (A ^ 2) H))
    (hr : cosets (QuotientGroup.mk' I '' part (A ^ 2) H) R ≤ u) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧ cosets A J ≤ d * k * m * u := by
  let f := QuotientGroup.mk' I
  obtain ⟨h₁, h₂⟩ := h.pullback H f (QuotientGroup.mk'_surjective _) R (v := d) hn
    (by rwa [show f.ker = I from QuotientGroup.ker_mk' _]) hR
  obtain ⟨J, _, hJ, hj⟩ := trim_weighted hm hexp h.pos A _ h₂
    (h₁.trans (Nat.mul_le_mul_left _ hr))
  have hu : cosets A H ≤ d * k * m :=
    hH.trans ((Nat.le_mul_of_pos_right _ h.k_pos).trans (Nat.le_mul_of_pos_right _ hm))
  exact ⟨J, hJ, by rwa [max_eq_right hu] at hj⟩

end Small
end BGT.Poly
