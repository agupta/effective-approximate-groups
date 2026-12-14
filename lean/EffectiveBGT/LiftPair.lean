module

public import EffectiveBGT.CentralPair
public import EffectiveBGT.CyclicCompression

/-!
# Lifting commuting subgroups through the centre

The lifts of two commuting *elements* of a central quotient need not commute.
Their commutator is well defined and central. On a class-two subgroup of that
quotient we obtain a pair of successive bihomomorphisms satisfying Jacobi.
-/

@[expose] public noncomputable section
namespace BGT.Poly

open Subgroup (center)
open scoped commutatorElement IsMulCommutative
variable {G X Y : Type*} [Group G] [Group X] [Group Y]

abbrev modCenter (G : Type*) [Group G] : G →* G ⧸ center G :=
  QuotientGroup.mk' (center G)

theorem modCenter_out (x : G ⧸ center G) : modCenter G x.out = x :=
  Quotient.out_eq' x

theorem comm_eq_of_modCenter_eq {x y a b : G}
    (hx : modCenter G x = modCenter G a) (hy : modCenter G y = modCenter G b) :
    ⁅x, y⁆ = ⁅a, b⁆ := by
  have hx' : a⁻¹ * x ∈ center G := QuotientGroup.eq.mp hx.symm
  have hy' : b⁻¹ * y ∈ center G := QuotientGroup.eq.mp hy.symm
  have e₁ : ⁅a⁻¹ * x, y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hx' y).symm
  have e₂ : ⁅a, b⁻¹ * y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hy' a)
  calc
    _ = ⁅a * (a⁻¹ * x), y⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅a, y⁆ := by rw [comm_mul_left (by rw [e₁]; exact Subgroup.one_mem _), e₁, mul_one]
    _ = ⁅a, b * (b⁻¹ * y)⁆ := by rw [mul_inv_cancel_left]
    _ = ⁅a, b⁆ := by rw [comm_mul_right (by rw [e₂]; exact Subgroup.one_mem _), e₂, mul_one]

theorem comm_central_of_image_commute {x y : G}
    (h : modCenter G x * modCenter G y = modCenter G y * modCenter G x) :
    ⁅x,y⁆ ∈ center G := by
  apply (QuotientGroup.eq_one_iff ⁅x, y⁆).mp
  change modCenter G ⁅x, y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr h

variable (i : X →* G ⧸ center G) (j : Y →* G ⧸ center G)
  (h : ∀ x y, i x * j y = j y * i x)

theorem lifted_central (x : X) (y : Y) (hc : i x * j y = j y * i x) :
    ⁅(i x).out, (j y).out⁆ ∈ center G :=
  comm_central_of_image_commute (by rw [modCenter_out, modCenter_out, hc])

/-- Lift the cross-commutator when the images commute. -/
def liftPair (hc : ∀ x y, i x * j y = j y * i x) : X →* Y →* center G :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y =>
    ⟨⁅(i x).out, (j y).out⁆, lifted_central i j x y (hc x y)⟩) (by
      intro y z
      apply Subtype.ext
      change ⁅(i x).out, (j (y * z)).out⁆ = ⁅(i x).out, (j y).out⁆ * ⁅(i x).out, (j z).out⁆
      rw [← comm_mul_right (lifted_central i j x z (hc x z))]
      exact comm_eq_of_modCenter_eq rfl (by rw [map_mul, map_mul, modCenter_out, modCenter_out,
        modCenter_out]))) (by
    intro x w
    apply MonoidHom.ext
    intro y
    apply Subtype.ext
    change ⁅(i (x * w)).out, (j y).out⁆ = ⁅(i x).out, (j y).out⁆ * ⁅(i w).out, (j y).out⁆
    rw [← comm_mul_left (lifted_central i j w y (hc w y))]
    exact comm_eq_of_modCenter_eq (by rw [map_mul, map_mul, modCenter_out, modCenter_out,
      modCenter_out]) rfl)

theorem liftPair_apply (x : X) (y : Y) {a b : G} (ha : modCenter G a = i x)
    (hb : modCenter G b = j y) :
    ((liftPair i j h x y : center G) : G) = ⁅a, b⁆ :=
  comm_eq_of_modCenter_eq ((modCenter_out _).trans ha.symm) ((modCenter_out _).trans hb.symm)

def commPair (hc : commutator X ≤ center X) : X →* X →* center X :=
  centralPair (MonoidHom.id X) (MonoidHom.id X) (fun x y =>
    hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))

def topPair (i : X →* G ⧸ center G) : center X →* X →* center G :=
  liftPair (i.comp (center X).subtype) i (fun x y => by
    change i x.val * i y = i y * i x.val
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp x.property y])

theorem topPair_apply (x : center X) (y : X) {a b : G}
    (ha : modCenter G a = i x.val) (hb : modCenter G b = i y) :
    ((topPair i x y : center G) : G) = ⁅a, b⁆ := liftPair_apply _ _ _ _ _ ha hb

/-- This Hall–Witt word is valid in every group with the convention
`[x,y] = x y x⁻¹ y⁻¹`. -/
theorem cyclic_word (x y z : G) :
    (y * ⁅⁅x,y⁻¹⁆⁻¹,z⁆ * y⁻¹) * (z * ⁅⁅y,z⁻¹⁆⁻¹,x⁆ * z⁻¹) * (x * ⁅⁅z,x⁻¹⁆⁻¹,y⁆ * x⁻¹) = 1 := by
  simp only [commutatorElement_def]
  group

theorem cyclic_factor (hc : commutator X ≤ center X) (x y z : X) {a b c : G}
    (ha : modCenter G a = i x) (hb : modCenter G b = i y) (hc' : modCenter G c = i z) :
    ((topPair i (commPair hc x y) z : center G) : G) = b * ⁅⁅a,b⁻¹⁆⁻¹,c⁆ * b⁻¹ := by
  have he : modCenter G ⁅a, b⁻¹⁆⁻¹ = i (commPair hc x y).val := by
    rw [map_inv, map_commutatorElement, map_inv, ha, hb, ← map_inv, ← map_commutatorElement,
      ← map_inv]
    have hw : (⁅x, y⁻¹⁆ : X)⁻¹ = ⁅x, y⁆ := by
      change ((commPair hc x y⁻¹)⁻¹ : center X).val = (commPair hc x y).val
      rw [map_inv, inv_inv]
    rw [hw]
    rfl
  have he' := topPair_apply i (commPair hc x y) z he hc'
  rw [← he', Subgroup.mem_center_iff.mp (topPair i (commPair hc x y) z).property b,
    mul_inv_cancel_right]

theorem cyclic_lift (hc : commutator X ≤ center X) : CyclicPair (commPair hc) (topPair i) := by
  constructor
  · intro x y
    exact Subtype.ext (commutatorElement_inv x y).symm
  · intro x y z
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_one]
    rw [cyclic_factor i hc x y z (modCenter_out _) (modCenter_out _) (modCenter_out _),
      cyclic_factor i hc y z x (modCenter_out _) (modCenter_out _) (modCenter_out _),
      cyclic_factor i hc z x y (modCenter_out _) (modCenter_out _) (modCenter_out _)]
    exact cyclic_word _ _ _

end BGT.Poly
