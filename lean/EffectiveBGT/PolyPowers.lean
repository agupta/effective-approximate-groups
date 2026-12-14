module

public import EffectiveBGT.PolyCover
public import EffectiveBGT.Slice

/-!
# Growth bounds inherited by slices and images

Keeping the same growth factor, at the expense of the tested power, is useful
when alternating between normal quotients and subgroups of large index.
-/

@[expose] public section
namespace BGT.Poly
open scoped Pointwise

variable {G Q : Type*} [Group G] [Group Q] [Finite G]
variable {A : Set G} {k n : ℕ}

/-- A symmetric identity neighbourhood with one controlled power. -/
structure Small (A : Set G) (k n : ℕ) : Prop where
  one : 1 ∈ A
  symm : A⁻¹ = A
  bound : Nat.card ↥(A ^ n) ≤ k * Nat.card A

namespace Small

variable (h : Small A k n)
include h

omit [Finite G] in
theorem nonempty : A.Nonempty := ⟨1, h.one⟩

theorem pos : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨h.nonempty.to_subtype, inferInstance⟩

theorem pow_pos (r : ℕ) : 0 < Nat.card ↥(A ^ r) := by
  have : Nonempty ↥(A ^ r) := ⟨⟨1, Set.one_mem_pow h.one⟩⟩
  exact Nat.card_pos

theorem k_pos : 0 < k := Nat.pos_of_mul_pos_right ((h.pow_pos n).trans_le h.bound)

omit [Finite G] in
theorem inv_mem {x : G} (hx : x ∈ A) : x⁻¹ ∈ A :=
  Set.mem_inv.mp (h.symm.symm ▸ hx : x ∈ A⁻¹)

omit [Finite G] in
theorem inv_power (r : ℕ) : (A ^ r)⁻¹ = A ^ r := by rw [← inv_pow, h.symm]

theorem power_le {r : ℕ} (hr : r ≤ n) : Nat.card ↥(A ^ r) ≤ k * Nat.card A :=
  (Nat.card_mono (Set.toFinite _) (Set.pow_subset_pow_right h.one hr)).trans h.bound

theorem weaken {r : ℕ} (hr : r ≤ n) : Small A k r := ⟨h.one, h.symm, h.power_le hr⟩

theorem doubling (hr : 2 ≤ n) : Nat.card (A * A) ≤ k * Nat.card A := by
  simpa only [sq] using h.power_le hr

theorem cosets_lower (H : Subgroup G) {r : ℕ} (hr : 2 ≤ r) :
    Nat.card A ≤ cosets A H * Nat.card (part (A ^ r) H) := by
  have hx := card_le_cosets_mul A H
  rw [h.symm, ← sq] at hx
  exact hx.trans (Nat.mul_le_mul_left _ (Nat.card_mono (Set.toFinite _)
    (part_mono (Set.pow_subset_pow_right h.one hr))))

theorem cosets_upper (H : Subgroup G) {r : ℕ} (hr : 1 + r ≤ n) :
    cosets A H * Nat.card (part (A ^ r) H) ≤ k * Nat.card A := by
  have hu := h.power_le hr
  rw [pow_add, pow_one] at hu
  exact (cosets_part_le A _ H).trans hu

/-- Subgroup slices retain the growth factor, even for sparse slices. -/
theorem slice (H : Subgroup G) {r l : ℕ} (hr : 2 ≤ r) (hl : 1 + r * l ≤ n) :
    Small (part (A ^ r) H) k l := by
  refine ⟨one_mem_part H (Set.one_mem_pow h.one), by rw [part_inv, h.inv_power], ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (cosets_pos h.nonempty H)
  calc
    _ ≤ cosets A H * Nat.card (part (A ^ (r * l)) H) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.card_mono (Set.toFinite _) (part_pow (A ^ r) H l))
    _ ≤ k * Nat.card A := h.cosets_upper H hl
    _ ≤ k * (cosets A H * Nat.card (part (A ^ r) H)) :=
      Nat.mul_le_mul_left _ (h.cosets_lower H hr)
    _ = _ := by ring

/-- For homomorphic images we spend two powers on a fibre. -/
theorem image (f : G →* Q) {l : ℕ} (hl : l + 2 ≤ n) : Small (f '' A) k l := by
  refine ⟨⟨1, h.one, map_one _⟩, by rw [← Set.image_inv, h.symm], ?_⟩
  have hp := h.cosets_lower f.ker (r := 2) le_rfl
  rw [cosets_ker] at hp
  have hpos : 0 < Nat.card (part (A ^ 2) f.ker) :=
    Nat.pos_of_mul_pos_left (h.pos.trans_le hp)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ Nat.card ↥(A ^ l * A ^ 2) := by rw [← Set.image_pow]; exact image_mul_part_le _ _ _
    _ ≤ k * Nat.card A := by rw [← pow_add]; exact h.power_le hl
    _ ≤ k * (Nat.card (f '' A) * Nat.card (part (A ^ 2) f.ker)) := Nat.mul_le_mul_left k hp
    _ = _ := (mul_assoc _ _ _).symm

/-- A subgroup model for a power slice meets the original set of that slice
in a controlled number of cosets, hence its doubled slice is dense in the model. -/
theorem dense_model {H : Subgroup G} {d : ℕ} (hsize : Nat.card H ≤ Nat.card A)
    (hcov : cosets A H ≤ d) : Nat.card H ≤ d * Nat.card (part (A ^ 2) H) :=
  hsize.trans ((h.cosets_lower H le_rfl).trans (Nat.mul_le_mul_right _ hcov))

theorem refine_cover (H : Subgroup G) (J : Subgroup H) :
    cosets A (J.map H.subtype) ≤ cosets A H * cosets (part (A ^ 2) H) J := by
  simpa only [h.symm, sq] using cosets_refine A H J

/-- An induced subgroup model on a quotient of a slice can be pulled back.
The vertical loss is paid in its size. The horizontal loss is paid in the
number of occupied cosets. -/
theorem pullback (H : Subgroup G) (f : H →* Q) (hf : Function.Surjective f)
    (J : Subgroup Q) {v l : ℕ} (hn : 1 + (2 + l) ≤ n)
    (hker : Nat.card f.ker ≤ v * Nat.card (part (part (A ^ l) H) f.ker))
    (hJ : Nat.card J ≤ Nat.card (f '' part (A ^ 2) H)) :
    let P := (J.comap f).map H.subtype
    cosets A P ≤ cosets A H * cosets (f '' part (A ^ 2) H) J ∧
    cosets A H * Nat.card P ≤ v * k * Nat.card A := by
  constructor
  · rw [← cosets_comap]
    exact h.refine_cover H _
  · rw [Subgroup.card_map_of_injective H.subtype_injective, card_comap_mul_of_surjective f hf]
    have hi := image_mul_part_le f (part (A ^ 2) H) (part (A ^ l) H)
    have hm : part (A ^ 2) H * part (A ^ l) H ⊆ part (A ^ (2 + l)) H := by
      rw [pow_add]; exact part_mul _ _ _
    have h₁ := hi.trans (Nat.card_mono (Set.toFinite _) hm)
    calc
      _ ≤ cosets A H * (Nat.card (f '' part (A ^ 2) H) *
          (v * Nat.card (part (part (A ^ l) H) f.ker))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hJ hker)
      _ = v * (cosets A H * (Nat.card (f '' part (A ^ 2) H) *
          Nat.card (part (part (A ^ l) H) f.ker))) := by ring
      _ ≤ v * (cosets A H * Nat.card (part (A ^ (2 + l)) H)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)
      _ ≤ v * (k * Nat.card A) := Nat.mul_le_mul_left _ (h.cosets_upper H hn)
      _ = _ := (mul_assoc _ _ _).symm

end Small
end BGT.Poly
