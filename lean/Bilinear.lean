module

public import Slice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Ring

/-!
# Bihomomorphisms with many zero pairs

Average the sizes of the row images over the zero set, as in Lampert's
argument for trilinear forms. A second averaging over translates of a
subgroup gives a uniform bound without an exceptional set.
-/

@[expose] public section
open scoped Pointwise

namespace BGT.Poly
open Classical

variable {X Y Z : Type*} [Group X] [Group Y] [CommGroup Z]

/-- Summing by rows or by columns in the set of zero pairs. -/
theorem sum_on_kernels [Fintype X] [Fintype Y] (B : X →* Y →* Z) (r : X → ℕ) :
    ∑ y : Y, ∑ x : (B.flip y).ker, r x =
      ∑ x : X, Nat.card (B x).ker * r x := by
  have fibre (y : Y) : ∑ x : (B.flip y).ker, r x =
      ∑ x : X, if B x y = 1 then r x else 0 := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subtype
    intro x
    simp [MonoidHom.mem_ker]
  simp_rw [fibre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter, Finset.sum_const_nat (m := r x) (fun _ _ => rfl)]
  have he : (Finset.univ.filter fun y => B x y = 1).card = Nat.card (B x).ker := by
    change _ = Nat.card {y // B x y = 1}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [he]

/-- Pick a column whose kernel has both small index and small mean row image. -/
theorem select_kernel [Fintype X] [Fintype Y] [Finite Z] (B : X →* Y →* Z) (q : ℕ)
    (h : Nat.card X * Nat.card Y ≤ q * ∑ x : X, Nat.card (B x).ker) :
    ∃ L : Subgroup X, (∀ x, (∀ y, B x y = 1) → x ∈ L) ∧
      (∑ x : L, (Nat.card (B x).range + L.index)) ≤ Nat.card L * (2 * q) := by
  let L (y : Y) := (B.flip y).ker
  let r (x : X) := Nat.card (B x).range
  have h₁ : ∑ y : Y, ∑ x : L y, r x = Nat.card X * Nat.card Y := by
    rw [sum_on_kernels]
    rw [Finset.sum_const_nat (m := Nat.card Y), Finset.card_univ, ← Nat.card_eq_fintype_card]
    intro x _
    rw [mul_comm]
    exact card_range_mul_ker (B x)
  have h₂ : ∑ y : Y, (Nat.card (L y)) = ∑ x : X, Nat.card (B x).ker := by
    simpa only [L, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card] using sum_on_kernels B (fun _ => 1)
  have hl : ∑ y : Y, (∑ x : L y, (r x + (L y).index)) =
      2 * (Nat.card X * Nat.card Y) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, Subgroup.card_mul_index]
    rw [h₁, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    ring
  have he : ∑ y : Y, (∑ x : L y, (r x + (L y).index)) ≤
      ∑ y : Y, Nat.card (L y) * (2 * q) := by
    rw [hl, ← Finset.sum_mul, h₂]
    exact (Nat.mul_le_mul_left 2 h).trans_eq (by ring)
  obtain ⟨y, _, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  refine ⟨L y, fun x hx => MonoidHom.mem_ker.mpr (hx y), ?_⟩
  convert hy using 2
  congr 1
  exact Subsingleton.elim _ _

private theorem product_bound {a b d q : ℕ} (h : a + d + (b + d) ≤ 2 * (2 * q)) :
    d ^ 2 * (a * b) ≤ q ^ 4 := by
  apply Nat.le_of_mul_le_mul_left (c := 16) _ (by decide)
  have h₁ : d * (a + b) ≤ 2 * q ^ 2 := by
    apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
    calc
      _ = 4 * (2 * d) * (a + b) := by ring
      _ ≤ (2 * d + (a + b)) ^ 2 := four_mul_le_sq_add _ _
      _ ≤ (2 * (2 * q)) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  calc
    _ = 4 * (d ^ 2 * (4 * a * b)) := by ring
    _ ≤ 4 * (d ^ 2 * (a + b) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (four_mul_le_sq_add _ _))
    _ = 4 * (d * (a + b)) ^ 2 := by ring
    _ ≤ 4 * (2 * q ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = _ := by ring

/-- An arithmetic mean on a subgroup controls the maximum on that subgroup. -/
theorem uniform_slice [Finite Z] (B : X →* Y →* Z) (q : ℕ)
    (L : Subgroup X) [Fintype L]
    (h : (∑ x : L, (Nat.card (B x).range + L.index)) ≤ Nat.card L * (2 * q)) (a : L) :
    L.index ^ 2 * Nat.card (B a).range ≤ q ^ 4 := by
  let r (x : L) := Nat.card (B x).range + L.index
  have hs : ∑ x : L, (r (a * x) + r x) ≤ ∑ _x : L, 2 * (2 * q) := by
    rw [Finset.sum_add_distrib, show ∑ x : L, r (a * x) = ∑ x : L, r x from
      Equiv.sum_comp (Equiv.mulLeft a) r, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    exact (Nat.add_le_add h h).trans_eq (by ring)
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  have hp := card_range_div_le (B a) (B x)
  rw [← map_mul] at hp
  exact (Nat.mul_le_mul_left _ hp).trans (product_bound hx)

/-- A polynomial inverse theorem for the zero probability of a bihomomorphism.
Both input radicals are preserved. -/
theorem compress_kernels [Fintype X] [Fintype Y] [Finite Z] (B : X →* Y →* Z) (q : ℕ)
    (h : Nat.card X * Nat.card Y ≤ q * ∑ x : X, Nat.card (B x).ker) :
    ∃ (L : Subgroup X) (M : Subgroup Y) (D : Subgroup Z),
      L.index ^ 4 * max M.index (Nat.card D) ≤ q ^ 8 ∧
      (∀ x, (∀ y, B x y = 1) → x ∈ L) ∧ (∀ y, (∀ x, B x y = 1) → y ∈ M) ∧
      ∀ x ∈ L, ∀ y ∈ M, B x y ∈ D := by
  obtain ⟨L, hrad, hL⟩ := select_kernel B q h
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset L)
    (fun x => Nat.card (B x).range) Finset.univ_nonempty
  obtain ⟨M, D, hm, hd, hr, hB⟩ := compress_slices (B.comp L.subtype) (Nat.card (B a).range)
    (fun x => ha x (Finset.mem_univ _))
  refine ⟨L, M, D, ?_, hrad, fun y hy => hr y (fun x => hy x), fun x hx y hy => hB ⟨x, hx⟩ y hy⟩
  calc
    _ ≤ L.index ^ 4 * Nat.card (B a).range ^ 2 := Nat.mul_le_mul_left _ (max_le hm hd)
    _ = (L.index ^ 2 * Nat.card (B a).range) ^ 2 := by ring
    _ ≤ (q ^ 4) ^ 2 := Nat.pow_le_pow_left (uniform_slice B q L hL a) _
    _ = q ^ 8 := by ring

/-- A set occupies at most one full kernel per value of a homomorphism. -/
theorem card_le_image_mul_ker [Finite X] (f : X →* Y) (S : Set X) :
    Nat.card S ≤ Nat.card (f '' S) * Nat.card f.ker := by
  let g : S → (f '' S : Set Y) := fun x => ⟨f x, x, x.2, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let s := Function.surjInv hg
  have hs : ∀ x, g (s x) = x := Function.surjInv_eq hg
  let k : S → f.ker := fun x => ⟨(s (g x) : X)⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact congrArg Subtype.val (hs (g x))⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun x : S => (g x, k x))
  intro x y he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  apply Subtype.ext
  have h₃ : (s (g x) : X)⁻¹ * x = (s (g y) : X)⁻¹ * y := congrArg Subtype.val h₂
  rw [h₁] at h₃
  exact mul_left_cancel h₃

/-- A dense rectangle with few output values supplies many zero pairs.
The hypothesis packages the product of the two reciprocal densities and
the number of values into one parameter. -/
theorem compress_rectangle [Finite X] [Finite Y] [Finite Z] (B : X →* Y →* Z)
    (S : Set X) (T : Set Y) (W : Set Z) (q : ℕ)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hw : ∀ x ∈ S, ∀ y ∈ T, B x y ∈ W)
    (hq : Nat.card X * Nat.card Y * Nat.card W ≤ q * (Nat.card S * Nat.card T)) :
    ∃ (L : Subgroup X) (M : Subgroup Y) (D : Subgroup Z),
      L.index ^ 4 * max M.index (Nat.card D) ≤ q ^ 8 ∧
      (∀ x, (∀ y, B x y = 1) → x ∈ L) ∧ (∀ y, (∀ x, B x y = 1) → y ∈ M) ∧
      ∀ x ∈ L, ∀ y ∈ M, B x y ∈ D := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  have hp : Nonempty W := ⟨⟨_, hw _ hS.choose_spec _ hT.choose_spec⟩⟩
  have hprod : Nat.card S * Nat.card T ≤ Nat.card W * ∑ x : X, Nat.card (B x).ker := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card, ← smul_eq_mul, ← Finset.sum_const,
      Finset.mul_sum]
    refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))
    intro x hx
    refine (card_le_image_mul_ker (B x) T).trans (Nat.mul_le_mul_right _ (Nat.card_mono
      (Set.toFinite _) ?_))
    rintro _ ⟨y, hy, rfl⟩
    exact hw _ (by simpa using hx) _ hy
  apply compress_kernels
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card W from Nat.card_pos)
  exact (hq.trans (Nat.mul_le_mul_left q hprod)).trans_eq (by ring)

end BGT.Poly
