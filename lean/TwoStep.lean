module

public import CentralPair
public import TorsionInput
import Mathlib.Tactic.Ring

/-!
# A polynomial Marton bound in groups of class at most two

First model the central slice and the projection separately. The commutator
of two short lifts belongs to the central slice. Compressing this pairing
makes a further section abelian at polynomial cost. A third use of the
abelian theorem in this section and a controlled pullback finish the proof.
-/

@[expose] public section
noncomputable section
namespace BGT.Poly
open scoped Pointwise
open Subgroup (center)

variable {G Q : Type*} [Group G] [Group Q] {m k : ℕ}

theorem exponent_subgroup (hexp : ∀ x : G, x ^ m = 1) (H : Subgroup G) (x : H) :
    x ^ m = 1 := Subtype.ext (by rw [Subgroup.coe_pow, hexp]; rfl)

theorem exponent_image (hexp : ∀ x : G, x ^ m = 1) (f : G →* Q) (hf : Function.Surjective f)
    (x : Q) : x ^ m = 1 := by
  obtain ⟨x, rfl⟩ := hf x
  rw [← map_pow, hexp, map_one]

theorem exponent_quotient (hexp : ∀ x : G, x ^ m = 1) (N : Subgroup G) [N.Normal]
    (x : G ⧸ N) : x ^ m = 1 :=
  exponent_image hexp (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective _) x

theorem abelian_quotient_cover [Finite G] (hm : 2 ≤ m)
    (hexp : ∀ x : G, x ^ m = 1) (N : Subgroup G) [N.Normal] (hc : commutator G ≤ N)
    {A : Set G} {n : ℕ} (h : Small A k n) (hn : 4 ≤ n) :
    ∃ H : Subgroup (G ⧸ N),
      Nat.card H ≤ Nat.card (QuotientGroup.mk' N '' A) ∧
      cosets (QuotientGroup.mk' N '' A) H ≤ abelianCost m k := by
  letI : IsMulCommutative (G ⧸ N) :=
    ⟨Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc⟩
  letI : CommGroup (G ⧸ N) := CommGroup.ofIsMulCommutative
  have hi := h.image (QuotientGroup.mk' N) (l := 2) hn
  exact abelianCover hm (exponent_quotient hexp N) hi.nonempty (hi.doubling le_rfl)

namespace Small

variable [Finite G] {A : Set G} {n : ℕ}

/-- Models of the central slice and projection give a large abelian section.
The factor `d^25` is the product of `d` for one model and `(d^3)^8`
for the two input densities and the number of commutator values. -/
theorem section_of_models (h : Small A k n) (hc : commutator G ≤ center G)
    {d : ℕ} (P : Subgroup (G ⧸ center G)) (N : Subgroup (center G))
    (hP : Nat.card P ≤ Nat.card (QuotientGroup.mk' (center G) '' A))
    (hp : cosets (QuotientGroup.mk' (center G) '' A) P ≤ d)
    (hN : Nat.card N ≤ Nat.card (part (A ^ 8) (center G)))
    (hnc : cosets (part (A ^ 8) (center G)) N ≤ d) :
    ∃ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal),
      cosets A H ≤ d ^ 25 ∧
      Nat.card I ≤ d ^ 25 * Nat.card (part (part (A ^ 16) H) I) ∧ commutator H ≤ I := by
  let Z := center G
  let π := QuotientGroup.mk' Z
  let f := QuotientGroup.mk' N
  let S := part ((π '' A) ^ 2) P
  let C := part (A ^ 8) Z
  let W := f '' C
  have hS : Nat.card P ≤ d * Nat.card S := by
    have e : (π '' A)⁻¹ = π '' A := by rw [← Set.image_inv, h.symm]
    have hb := card_le_cosets_mul (π '' A) P
    rw [e, ← sq] at hb
    exact hP.trans (hb.trans (Nat.mul_le_mul_right _ hp))
  have hs : S.Nonempty :=
    ⟨1, one_mem_part P (Set.one_mem_pow (show 1 ∈ π '' A from ⟨1, h.one, map_one _⟩))⟩
  have hw : Nat.card W ≤ d := by
    unfold W
    rw [← cosets_ker, show f.ker = N from QuotientGroup.ker_mk' _]
    exact hnc
  let B := (((quotientPair hc).comp P.subtype).compl₂ P.subtype).compr₂ f
  have hb (x : P) (hx : x ∈ S) (y : P) (hy : y ∈ S) : B x y ∈ W := by
    have hx' : (x : G ⧸ Z) ∈ π '' (A ^ 2) := by rw [Set.image_pow]; exact hx
    have hy' : (y : G ⧸ Z) ∈ π '' (A ^ 2) := by rw [Set.image_pow]; exact hy
    refine ⟨quotientPair hc x y, ?_, rfl⟩
    change ((quotientPair hc x y : center G) : G) ∈ A ^ 8
    obtain ⟨a, ha, ea⟩ := hx'
    obtain ⟨b, hb, eb⟩ := hy'
    rw [← ea, ← eb]
    exact h.commutator_mem ha hb
  obtain ⟨L, D, hl, hd, hpair⟩ := compress_square B S W hs hS hw hb
  have hd' : Nat.card D ≤ d ^ 24 := hd.trans_eq (by ring)
  let H := (L.map P.subtype).comap π
  let E := (D.comap f).map Z.subtype
  have hz : Z ≤ H := by
    have he := Subgroup.ker_le_comap π (L.map P.subtype)
    rwa [show π.ker = Z from QuotientGroup.ker_mk' _] at he
  have hE : E.Normal := central_normal (Subgroup.map_subtype_le _)
  let I := E.subgroupOf H
  refine ⟨H, I, hE.subgroupOf H, ?_, ?_, ?_⟩
  · unfold H
    rw [cosets_comap]
    exact (cosets_subgroup _ _ _).trans ((Nat.mul_le_mul hp hl).trans_eq (by ring))
  · have hN' : Nat.card N ≤ d * Nat.card (part (part (A ^ 16) Z) N) := by
      have h₀ := card_le_cosets_mul C N
      have hsub : C⁻¹ * C ⊆ part (A ^ 16) Z := by
        have hc' : C⁻¹ = C := by unfold C; rw [part_inv, h.inv_power]
        rw [hc', show 16 = 8 + 8 from rfl, pow_add]
        exact part_mul _ _ _
      exact hN.trans (h₀.trans (Nat.mul_le_mul hnc
        (Nat.card_mono (Set.toFinite _) (part_mono hsub))))
    have he := enlarge_central_model Z H hz N D hN' hd'
    rw [show d ^ 25 = d ^ 24 * d from pow_succ _ _]
    exact he
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    have hx : π x ∈ L.map P.subtype := x.2
    have hy : π y ∈ L.map P.subtype := y.2
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    change ⁅(x : G), (y : G)⁆ ∈ E
    refine ⟨quotientPair hc (π x) (π y), ?_, rfl⟩
    rw [← ea, ← eb]
    exact hpair a ha b hb

theorem classTwoSection (h : Small A k n) (hn : 17 ≤ n) (hm : 2 ≤ m)
    (hexp : ∀ x : G, x ^ m = 1) (hc : commutator G ≤ center G) :
    ∃ (H : Subgroup G) (I : Subgroup H) (_ : I.Normal),
      cosets A H ≤ abelianCost m k ^ 25 ∧
      Nat.card I ≤ abelianCost m k ^ 25 * Nat.card (part (part (A ^ 16) H) I) ∧
      commutator H ≤ I := by
  obtain ⟨P, hP, hp⟩ := abelian_quotient_cover hm hexp (center G) hc h (by omega)
  have hc' := h.slice (center G) (r := 8) (l := 2) (by decide) hn
  obtain ⟨N, hN, hnc⟩ := abelianCover hm (exponent_subgroup hexp (center G))
    hc'.nonempty (hc'.doubling le_rfl)
  exact h.section_of_models hc P N hP hp hN hnc

/-- Lift an abelian model on a section, retaining the exact size restriction. -/
theorem lift_abelian [Group.IsNilpotent G] (h : Small A k n) (hm : 2 ≤ m)
    (hexp : ∀ x : G, x ^ m = 1) (H : Subgroup G) (I : Subgroup H) [I.Normal]
    {l d : ℕ} (hn : 1 + (2 + l) ≤ n) (hn' : 9 ≤ n) (hc : commutator H ≤ I)
    (hH : cosets A H ≤ d)
    (hI : Nat.card I ≤ d * Nat.card (part (part (A ^ l) H) I)) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧
      cosets A J ≤ d * k * m * abelianCost m k := by
  have hb := h.slice H (r := 2) (l := 4) le_rfl hn'
  obtain ⟨R, hR, hr⟩ := abelian_quotient_cover hm (exponent_subgroup hexp H) I hc hb le_rfl
  let f := QuotientGroup.mk' I
  obtain ⟨h₁, h₂⟩ := h.pullback H f (QuotientGroup.mk'_surjective _) R (v := d) hn
    (by rwa [show f.ker = I from QuotientGroup.ker_mk' _]) hR
  have hm' : 0 < m := by omega
  obtain ⟨J, _, hJ, hj⟩ := trim_weighted hm' hexp h.pos A _ h₂
    (h₁.trans (Nat.mul_le_mul_left _ hr))
  have hu : cosets A H ≤ d * k * m :=
    hH.trans ((Nat.le_mul_of_pos_right _ h.k_pos).trans (Nat.le_mul_of_pos_right _ hm'))
  exact ⟨J, hJ, by rwa [max_eq_right hu] at hj⟩

/-- The power-set version of the polynomial covering theorem. -/
theorem classTwo [Group.IsNilpotent G] (h : Small A k n) (hn : 19 ≤ n)
    (hm : 2 ≤ m) (hexp : ∀ x : G, x ^ m = 1) (hc : Group.nilpotencyClass G ≤ 2) :
    ∃ J : Subgroup G, Nat.card J ≤ Nat.card A ∧
      cosets A J ≤ m * k * abelianCost m k ^ 26 := by
  obtain ⟨H, I, hnormal, hH, hI, hc'⟩ :=
    h.classTwoSection (by omega) hm hexp (central_of_class_two hc)
  obtain ⟨J, hJ, hj⟩ := h.lift_abelian hm hexp H I hn (by omega) hc' hH hI
  exact ⟨J, hJ, hj.trans_eq (by ring)⟩

end Small
end BGT.Poly
