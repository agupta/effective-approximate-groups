module

public import FibreFailure
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# Unbounded failure in class two at exponent three

The upper unitriangular group over `(Fin n → ZMod 3)` is the direct power
of the order-27 Heisenberg group. Its horizontal subgroup and a single
vertical translation give a defect of `n * log 3`.
-/

@[expose] public section

namespace BGT.Poly

@[ext]
structure Heis (R : Type*) where
  a : R
  b : R
  c : R
  deriving Fintype

namespace Heis

variable {R : Type*} [CommRing R]

instance : Mul (Heis R) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

instance : One (Heis R) where
  one := ⟨0, 0, 0⟩

instance : Inv (Heis R) where
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

@[simp] theorem mul_def (x y : Heis R) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
@[simp] theorem one_def : (1 : Heis R) = ⟨0, 0, 0⟩ := rfl
@[simp] theorem inv_def (x : Heis R) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Group (Heis R) where
  mul_assoc x y z := by ext <;> simp only [mul_def] <;> ring
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by ext <;> simp only [mul_def, inv_def, one_def] <;> ring

theorem comm_def (x y : Heis R) : ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp only [commutatorElement_def, mul_def, inv_def] <;> ring

theorem class_two (R : Type*) [CommRing R] : lowerCentralSeries (Heis R) 2 = ⊥ := by
  apply lowerCentralSeries_succ_eq_bot (n := 1)
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [comm_def]
  apply Subgroup.mem_center_iff.mpr
  intro z
  ext <;> simp only [mul_def] <;> ring

instance : Group.IsNilpotent (Heis R) :=
  nilpotent_iff_lowerCentralSeries.mpr ⟨2, class_two R⟩

theorem cube (h : ∀ a : R, a + a + a = 0) (x : Heis R) : x ^ 3 = 1 := by
  rw [pow_succ, sq]
  ext <;> simp only [mul_def, one_def, h]
  calc
    _ = x.c + x.c + x.c + (x.a * x.b + x.a * x.b + x.a * x.b) := by ring
    _ = 0 := by rw [h, h, add_zero]

def axis (R : Type*) [CommRing R] : Subgroup (Heis R) where
  carrier := {x | x.b = 0 ∧ x.c = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2, hy.1]⟩
  inv_mem' := by
    intro x hx
    exact ⟨by simp [hx.1], by simp [hx.2, hx.1]⟩

def vertical (R : Type*) [CommRing R] : Heis R := ⟨0, 1, 0⟩

theorem axis_card (R : Type*) [CommRing R] : Nat.card (axis R) = Nat.card R := by
  let e : axis R ≃ R :=
    { toFun := fun x => x.val.a
      invFun := fun a => ⟨⟨a,0,0⟩, rfl, rfl⟩
      left_inv := fun x => Subtype.ext (Heis.ext rfl x.property.1.symm x.property.2.symm)
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem overlap_axis (R : Type*) [CommRing R] : Law.overlap (axis R) (vertical R) = {1} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨(axis R).one_mem, by rw [mul_one, inv_mul_cancel]; exact (axis R).one_mem⟩, ?_⟩
  intro x hx
  have ha : x.a = 0 := by
    have hh : ((vertical R)⁻¹ * x * vertical R).c = 0 := hx.2.2
    simpa [vertical, hx.1.2] using hh
  exact Heis.ext ha hx.1.1 hx.1.2

end Heis
end BGT.Poly

namespace BGT
open Poly Law

/-- All input distances are zero but the first proposed output distance
can be arbitrarily large, with exponent and nilpotency class fixed. -/
theorem fourVariableObstruction (n : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Group.IsNilpotent G),
      Group.nilpotencyClass G ≤ 2 ∧ (∀ x : G, x ^ 3 = 1) ∧
      ∃ (A B C D : Law G), A.dist B = 0 ∧ C.dist D = 0 ∧
        (A.rdiv C).dist (B.rdiv D) = n * Real.log 3 := by
  let R := Fin n → ZMod 3
  let H := Heis.axis R
  let t := Heis.vertical R
  refine ⟨Heis R, inferInstance, inferInstance, inferInstance,
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (Heis.class_two _), ?_, haar H, haar H,
    point 1, point t, dist_haar_self H, dist_point _ _, ?_⟩
  · apply Heis.cube
    intro a
    funext i
    exact (by decide : ∀ x : ZMod 3, x + x + x = 0) (a i)
  · have hh := four_defect H t
    rw [dist_haar_self, dist_point, zero_add, sub_zero, show H = _ from rfl, Heis.axis_card,
      show t = _ from rfl, Heis.overlap_axis, Nat.card_coe_set_eq, Set.ncard_singleton,
      Nat.cast_one, Real.log_one, sub_zero] at hh
    rw [hh]
    unfold R
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, Real.log_pow]
    norm_num

end BGT
