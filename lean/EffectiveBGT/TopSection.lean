module

public import EffectiveBGT.CentralModels
public import EffectiveBGT.TopLayer

/-!
# Polynomial cost of reducing the class by one

One application of the dense rectangle estimate, with the intermediate
centre first, pays for the index of the subgroup obtained by character
compression. The total cost at this stage is independent of the class.
-/

@[expose] public noncomputable section

namespace BGT.Poly
open Subgroup (center)
open scoped Pointwise IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {A : Set G} {r k n d : ℕ}

theorem top_subgroup (P : Subgroup (G ⧸ center G))
    (hc : (⊤ : Subgroup P).lowerCentralSeries r ≤ center P) (N : Subgroup (center G))
    (M : Subgroup (center P)) (L : Subgroup P) (D : Subgroup (center G ⧸ N))
    (hb : ∀ y ∈ M, ∀ x ∈ L, QuotientGroup.mk' N (topPair P.subtype y x) ∈ D)
    (A : Set G) :
    ∃ J : Subgroup G, center G ≤ J ∧
      cosets A J ≤ cosets (modCenter G '' A) P * (M.index ^ 2 * L.index) ∧
      layer J (r+1) ≤ (D.comap (QuotientGroup.mk' N)).map (center G).subtype := by
  let π := modCenter G
  let H := (L.map P.subtype).comap π
  have him (x : H) : π x.val ∈ L.map P.subtype := x.property
  let p := (π.comp H.subtype).codRestrict P
    (fun x => Subgroup.map_subtype_le L (him x))
  have hp (x : H) : p x ∈ L :=
    (Subgroup.mem_map_iff_mem (K := L) (x := p x) P.subtype_injective).mp (him x)
  let f := (QuotientGroup.mk' D).comp (QuotientGroup.mk' N)
  have he (x : H) : π (H.subtype x) = P.subtype (p x) := rfl
  have hM (y : center P) (hy : y ∈ M) (x : H) : f (topPair P.subtype y (p x)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hb y hy _ (hp x))
  obtain ⟨K, hK, hz, hk⟩ := compress_topPair (Z := (center G ⧸ N) ⧸ D)
    P.subtype p H.subtype he f hc M hM
  refine ⟨K.map H.subtype, ?_, ?_, ?_⟩
  · intro z hZ
    have hz' : π z = 1 := (QuotientGroup.eq_one_iff _).mpr hZ
    have hH : z ∈ H := by change π z ∈ L.map P.subtype; rw [hz']; exact Subgroup.one_mem _
    exact ⟨⟨z, hH⟩, hz (MonoidHom.mem_ker.mpr (Subtype.ext hz')), rfl⟩
  · have hh : cosets A H ≤ cosets (π '' A) P * L.index := by
      unfold H
      rw [cosets_comap]
      exact cosets_subgroup _ _ _
    exact (cosets_subgroup A H K).trans ((Nat.mul_le_mul hh hK).trans_eq
      (by rw [mul_assoc, mul_comm L.index]))
  · rw [layer_map]
    have hf : f.ker = D.comap (QuotientGroup.mk' N) := by
      unfold f
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rwa [hf] at hk

namespace Small

theorem central_dense (h : Small A k n) (N : Subgroup (center G))
    (hN : Nat.card N ≤ Nat.card (part (A ^ 16) (center G)))
    (hnc : cosets (part (A ^ 16) (center G)) N ≤ d) :
    Nat.card N ≤ d * Nat.card (part (part (A ^ 32) (center G)) N) := by
  let C := part (A ^ 16) (center G)
  have hsub : C⁻¹ * C ⊆ part (A ^ 32) (center G) := by
    have hc' : C⁻¹ = C := by unfold C; rw [part_inv, h.inv_power]
    rw [hc', show 32 = 16 + 16 from rfl, pow_add]
    exact part_mul _ _ _
  exact hN.trans ((card_le_cosets_mul C N).trans (Nat.mul_le_mul hnc
    (Nat.card_mono (Set.toFinite _) (part_mono hsub))))

/-- If the quotient model has class at most `r+1`, then so does the
resulting section. The two polynomial losses use the same exponent. -/
theorem topSection [Group.IsNilpotent G] (h : Small A k n)
    (P : Subgroup (G ⧸ center G)) (N : Subgroup (center G))
    (hc : Group.nilpotencyClass P ≤ r+1)
    (hP : Nat.card P ≤ Nat.card (modCenter G '' A))
    (hp : cosets (modCenter G '' A) P ≤ d)
    (hN : Nat.card N ≤ Nat.card (part (A ^ 16) (center G)))
    (hnc : cosets (part (A ^ 16) (center G)) N ≤ d) :
    ∃ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal),
      cosets A H ≤ d ^ 25 ∧
      Nat.card I ≤ d ^ 25 * Nat.card (part (part (A ^ 32) H) I) ∧
      Group.nilpotencyClass (H ⧸ I) ≤ r+1 := by
  obtain ⟨T, S, U, ht, hs, hb, hq⟩ := h.topRectangle P N hP hp hnc
  let B := (topPair P.subtype).compr₂ (QuotientGroup.mk' N)
  obtain ⟨M, L, D, hm, _, _, hD⟩ := compress_rectangle B T S U (d ^ 3) ht hs hb hq
  have hm' : M.index ^ 4 * max L.index (Nat.card D) ≤ d ^ 24 := hm.trans_eq (by ring)
  have hM : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hL : M.index ^ 2 * L.index ≤ d ^ 24 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)) (le_max_left _ _)).trans hm'
  have hd : Nat.card D ≤ d ^ 24 := (le_max_right _ _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.pow_pos hM)).trans hm')
  have hc' := lowerCentral_le_center (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc)
  obtain ⟨H, hz, hH, he⟩ := top_subgroup P hc' N M L D hD A
  let E := (D.comap (QuotientGroup.mk' N)).map (center G).subtype
  have : E.Normal := central_normal (Subgroup.map_subtype_le _)
  have hi := enlarge_central_model (center G) H hz N D (h.central_dense N hN hnc) hd
  refine ⟨H, E.subgroupOf H, inferInstance, ?_, ?_, class_quotient_of_layer H E he⟩
  · exact hH.trans ((Nat.mul_le_mul hp hL).trans_eq (pow_succ' d 24).symm)
  · rwa [← pow_succ] at hi

end Small
end BGT.Poly
