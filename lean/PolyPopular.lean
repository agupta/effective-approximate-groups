module

public import PolyPowers
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Popular differences in an arbitrary group

Small right difference set gives a large symmetric neighbourhood of popular
left differences. Its powers are controlled even if the original set has
large tripling. All products below are ordered.
-/

@[expose] public section
noncomputable section
namespace BGT.Poly
open scoped Pointwise
open Classical

section Fibres

variable {X Y : Type*}

/-- Cardinality of a fibre. -/
def mult (f : X → Y) (y : Y) : ℕ := Nat.card {x // f x = y}

/-- Number of collisions of a map. -/
def collisions (f : X → Y) : ℕ :=
  Nat.card {p : X × X // f p.1 = f p.2}

theorem sum_mult [Finite X] [Fintype Y] (f : X → Y) :
    ∑ y, mult f y = Nat.card X := by
  unfold mult
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f)

theorem sum_mult_sq [Finite X] [Fintype Y] (f : X → Y) :
    ∑ y, mult f y ^ 2 = collisions f := by
  unfold mult
  simp_rw [sq, ← Nat.card_prod]
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  exact {
    toFun := fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx.trans hy.symm⟩
    invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨f y, ⟨x, h⟩, ⟨y, rfl⟩⟩
    left_inv := by
      rintro ⟨_, ⟨x, hx⟩, ⟨y, rfl⟩⟩
      rfl
    right_inv := fun _ => rfl
  }

/-- Count the collisions from below using just the size of the codomain. -/
theorem card_sq_le_collisions [Finite X] [Finite Y] (f : X → Y) :
    Nat.card X ^ 2 ≤ Nat.card Y * collisions f := by
  letI := Fintype.ofFinite Y
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) (mult f)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    sum_mult, sum_mult_sq, Nat.card_eq_fintype_card] using h

/-- If all fibres above a threshold are counted, their total number is
bounded above by the total mass divided by that threshold. -/
theorem card_mul_le_of_popular [Finite X] [Finite Y] (f : X → Y) (D : Set Y) {a b : ℕ}
    (h : ∀ y ∈ D, a ≤ b * mult f y) :
    Nat.card D * a ≤ b * Nat.card X := by
  letI := Fintype.ofFinite Y
  rw [← sum_mult f, Finset.mul_sum, Nat.card_eq_fintype_card, ← Set.toFinset_card,
    ← smul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum (fun y hy => h y (by simpa using hy))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

end Fibres

variable {G : Type*} [Group G]

/-- The order of multiplication matters here. -/
def leftDiff (A : Set G) : A × A → G := fun p => (p.1 : G)⁻¹ * p.2

def rightDiff (A : Set G) : A × A → ↥(A * A⁻¹) :=
  fun p => ⟨(p.1 : G) * (p.2 : G)⁻¹, Set.mul_mem_mul p.1.2 (Set.inv_mem_inv.mpr p.2.2)⟩

theorem difference_energy (A : Set G) : collisions (rightDiff A) = collisions (leftDiff A) := by
  have he (x y z w : A) :
      rightDiff A (x, y) = rightDiff A (z, w) ↔ leftDiff A (x, z) = leftDiff A (y, w) := by
    rw [Subtype.ext_iff]
    change (x : G) * (y : G)⁻¹ = (z : G) * (w : G)⁻¹ ↔
      (x : G)⁻¹ * z = (y : G)⁻¹ * w
    rw [eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, mul_assoc]
    exact eq_comm
  apply Nat.card_congr
  exact {
    toFun := fun ⟨⟨⟨x, y⟩, ⟨z, w⟩⟩, h⟩ => ⟨((x, z), (y, w)), (he x y z w).mp h⟩
    invFun := fun ⟨⟨⟨x, z⟩, ⟨y, w⟩⟩, h⟩ => ⟨((x, y), (z, w)), (he x y z w).mpr h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/-- The popular left differences with multiplicity at least `|A|/(2k)`. -/
def popular (A : Set G) (k : ℕ) : Set G :=
  {z | Nat.card A ≤ 2 * k * mult (leftDiff A) z}

theorem mult_leftDiff_le [Finite G] (A : Set G) (g : G) :
    mult (leftDiff A) g ≤ Nat.card A := by
  apply Nat.card_le_card_of_injective (fun p : {p // leftDiff A p = g} => p.1.1)
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
  change a = a' at h
  subst a'
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (mul_left_cancel (hab.trans hab'.symm))))

theorem popular_symm (A : Set G) (k : ℕ) : (popular A k)⁻¹ = popular A k := by
  ext g
  change Nat.card A ≤ 2 * k * mult (leftDiff A) g⁻¹ ↔ Nat.card A ≤ 2 * k * mult (leftDiff A) g
  have he : mult (leftDiff A) g⁻¹ = mult (leftDiff A) g := by
    apply Nat.card_congr
    have swap (a b : A) : leftDiff A (a, b) = g⁻¹ ↔ leftDiff A (b, a) = g := by
      rw [← inv_inj]
      simp [leftDiff]
    exact {
      toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(b, a), (swap a b).mp h⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(b, a), (swap b a).mpr h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [he]

variable [Finite G] {A : Set G} {k : ℕ}

theorem one_mem_popular (A : Set G) (hk : 0 < k) : 1 ∈ popular A k := by
  have hi : Nat.card A ≤ mult (leftDiff A) 1 := by
    apply Nat.card_le_card_of_injective
      (fun a : A => (⟨(a, a), inv_mul_cancel _⟩ : {p // leftDiff A p = 1}))
    intro a b h
    exact congrArg (fun p : {p // leftDiff A p = 1} => p.1.1) h
  exact hi.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hk))

theorem rightDiff_lower (hne : A.Nonempty)
    (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A) :
    Nat.card A ^ 3 ≤ k * collisions (leftDiff A) := by
  have hp := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
  have h := card_sq_le_collisions (rightDiff A)
  rw [Nat.card_prod, difference_energy] at h
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (Nat.card A * Nat.card A) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ k * Nat.card A * collisions (leftDiff A) := Nat.mul_le_mul_right _ hd
    _ = _ := by ring

/-- At least `|A|/(2k)` popular differences, without assuming that
the left difference set is small. -/
theorem popular_lower (hne : A.Nonempty) (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A) :
    Nat.card A ≤ 2 * k * Nat.card (popular A k) := by
  letI := Fintype.ofFinite G
  let r := mult (leftDiff A)
  let D := popular A k
  have h (g : G) : 2 * k * r g ^ 2 ≤ Nat.card A * r g +
      if g ∈ D then 2 * k * Nat.card A ^ 2 else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mult_leftDiff_le A g) _)).trans
        (Nat.le_add_left _ _)
    · rename_i hnot
      have hh : 2 * k * r g ≤ Nat.card A :=
        (lt_of_not_ge (show ¬Nat.card A ≤ 2 * k * r g from hnot)).le
      rw [add_zero, sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun g _ => h g)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const_nat (m := 2 * k * Nat.card A ^ 2) (fun _ _ => rfl)] at hs
  have he : (Finset.univ.filter fun g => g ∈ D).card = Nat.card D := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold r at hs
  rw [he, sum_mult, sum_mult_sq, Nat.card_prod] at hs
  have hp : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n := 2))
  apply Nat.le_of_add_le_add_left (a := Nat.card A ^ 3)
  calc
    _ = 2 * Nat.card A ^ 3 := by ring
    _ ≤ 2 * (k * collisions (leftDiff A)) := Nat.mul_le_mul_left _ (rightDiff_lower hne hd)
    _ = 2 * k * collisions (leftDiff A) := (mul_assoc _ _ _).symm
    _ ≤ _ := hs
    _ = _ := by unfold D; ring

theorem popular_upper (hne : A.Nonempty) (k : ℕ) :
    Nat.card (popular A k) ≤ 2 * k * Nat.card A := by
  have h := card_mul_le_of_popular (leftDiff A) (popular A k) (a := Nat.card A)
    (b := 2 * k) (fun _ h => h)
  rw [Nat.card_prod, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩)

/-- Ruzsa's triangle inequality changes product doubling to right-difference doubling. -/
theorem difference_of_doubling (hne : A.Nonempty) (hd : Nat.card (A * A) ≤ k * Nat.card A) :
    Nat.card (A * A⁻¹) ≤ k ^ 2 * Nat.card A := by
  letI := Fintype.ofFinite G
  have hr : Nat.card (A * A⁻¹) * Nat.card A ≤ Nat.card (A * A) * Nat.card (A * A) := by
    have hu : (A⁻¹).toFinset = A.toFinset⁻¹ := by ext; simp
    simp only [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_mul, hu]
    exact Finset.ruzsa_triangle_inequality_mulInv_mul_mul _ _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩)
  exact (hr.trans (Nat.mul_le_mul hd hd)).trans_eq (by ring)

/-- For each representation `x = u d v`, replace `d` by all its
representations `a⁻¹ b`. The two outside products determine `x`, and for
this fixed representation of `x` they also recover `a,b`. -/
theorem popular_product (A U V : Set G) (k : ℕ) :
    Nat.card (U * popular A k * V) * Nat.card A ≤
      2 * k * (Nat.card (U * A⁻¹) * Nat.card (A * V)) := by
  let f : ↥(U * A⁻¹) × ↥(A * V) → G := fun p => (p.1 : G) * (p.2 : G)
  conv_rhs => rw [← Nat.card_prod]
  apply card_mul_le_of_popular f
  rintro _ ⟨_, ⟨u, hu, d, hd, rfl⟩, v, hv, rfl⟩
  apply (show Nat.card A ≤ 2 * k * mult (leftDiff A) d from hd).trans
  apply Nat.mul_le_mul_left
  let g : {p // leftDiff A p = d} → {p // f p = u * d * v} :=
    fun ⟨⟨a, b⟩, hab⟩ =>
      ⟨(⟨u * (a : G)⁻¹, Set.mul_mem_mul hu (Set.inv_mem_inv.mpr a.2)⟩,
         ⟨(b : G) * v, Set.mul_mem_mul b.2 hv⟩), by
        change u * (a : G)⁻¹ * ((b : G) * v) = _
        rw [← hab]
        simp only [leftDiff, mul_assoc]⟩
  apply Nat.card_le_card_of_injective g
  rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d'⟩, hc⟩ he
  have he₁ : u * (a : G)⁻¹ = u * (c : G)⁻¹ :=
    congrArg (fun p : {p // f p = u * d * v} => (p.1.1 : G)) he
  have he₂ : (b : G) * v = (d' : G) * v :=
    congrArg (fun p : {p // f p = u * d * v} => (p.1.2 : G)) he
  exact Subtype.ext (Prod.ext (Subtype.ext (inv_injective (mul_left_cancel he₁)))
    (Subtype.ext (mul_right_cancel he₂)))

theorem popular_grow (hne : A.Nonempty) (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A)
    (U : Set G) (n : ℕ) :
    Nat.card (U * popular A k ^ n * A⁻¹) ≤ (2 * k ^ 2) ^ n * Nat.card (U * A⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc U]
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩)
    exact ((popular_product _ _ _ _).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih hd))).trans_eq (by ring)

theorem card_mul_le_of_nonempty_right (U : Set G) {V : Set G} (hne : V.Nonempty) :
    Nat.card U ≤ Nat.card (U * V) := by
  obtain ⟨v, hv⟩ := hne
  rw [← Nat.card_image_of_injOn ((Equiv.mulRight v).injective.injOn (s := U))]
  exact Nat.card_mono (Set.toFinite _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mul_mem_mul hx hv)

theorem popular_small (hne : A.Nonempty) (hk : 0 < k)
    (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A) (n : ℕ) :
    Small (popular A k) (2 * k * (2 * k ^ 2) ^ n) n := by
  refine ⟨one_mem_popular A hk, popular_symm A k, ?_⟩
  have h := popular_grow hne hd 1 n
  rw [one_mul, one_mul, Set.natCard_inv] at h
  exact ((card_mul_le_of_nonempty_right _ hne.inv).trans
    (h.trans (Nat.mul_le_mul_left _ (popular_lower hne hd)))).trans_eq (by ring)

theorem cosets_of_popular (hne : A.Nonempty) (hd : Nat.card (A * A⁻¹) ≤ k * Nat.card A)
    (J : Subgroup G) :
    cosets A J ≤ 2 * k ^ 2 * (2 * k ^ 2) ^ 2 * cosets (popular A k) J := by
  let D := popular A k
  have hu : Nat.card (A * D ^ 2) ≤ (2 * k ^ 2) ^ 2 * (k * Nat.card A) :=
    (card_mul_le_of_nonempty_right _ hne.inv).trans
      ((popular_grow hne hd A 2).trans (Nat.mul_le_mul_left _ hd))
  have hl := card_le_cosets_mul D J
  rw [show D⁻¹ = D from popular_symm A k, ← sq] at hl
  have hp := (cosets_part_le A (D ^ 2) J).trans hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos_iff.mpr ⟨hne.to_subtype, Set.toFinite _⟩)
  calc
    _ ≤ cosets A J * (2 * k * (cosets D J * Nat.card (part (D ^ 2) J))) :=
      Nat.mul_le_mul_left _ ((popular_lower hne hd).trans (Nat.mul_le_mul_left _ hl))
    _ = 2 * k * cosets D J * (cosets A J * Nat.card (part (D ^ 2) J)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
    _ = _ := by unfold D; ring

end BGT.Poly
