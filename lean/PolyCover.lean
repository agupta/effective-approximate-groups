module

public import Bilinear
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Counting left cosets and slicing finite sets

All cosets are left cosets. In particular neither the slicing inequalities
nor the refinement argument assumes that the covering subgroup is normal.
-/

@[expose] public section
noncomputable section
namespace BGT.Poly
open scoped Pointwise
open Classical

variable {G Q : Type*} [Group G] [Group Q]

/-- Number of left cosets of `H` that meet `A`. -/
def cosets (A : Set G) (H : Subgroup G) : ℕ :=
  Nat.card (QuotientGroup.mk (s := H) '' A)

/-- Regard a slice of a set as a set in the subgroup itself. -/
def part (A : Set G) (H : Subgroup G) : Set H := H.subtype ⁻¹' A

theorem mem_part {A : Set G} {H : Subgroup G} {x : H} : x ∈ part A H ↔ (x : G) ∈ A :=
  Iff.rfl

theorem one_mem_part {A : Set G} (H : Subgroup G) (h : 1 ∈ A) : 1 ∈ part A H := h

theorem part_mono {A B : Set G} {H : Subgroup G} (h : A ⊆ B) : part A H ⊆ part B H :=
  Set.preimage_mono h

theorem part_mul (A B : Set G) (H : Subgroup G) : part A H * part B H ⊆ part (A * B) H := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Set.mul_mem_mul (mem_part.mp hx) (mem_part.mp hy)

theorem part_pow (A : Set G) (H : Subgroup G) (n : ℕ) :
    (part A H) ^ n ⊆ part (A ^ n) H := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    intro x hx
    obtain rfl : x = 1 := hx
    exact one_mem_part H rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Set.mul_subset_mul_right ih).trans (part_mul _ _ _)

theorem part_inv (A : Set G) (H : Subgroup G) : (part A H)⁻¹ = part A⁻¹ H := rfl

theorem card_part (A : Set G) (H : Subgroup G) : Nat.card (part A H) =
    Nat.card ↥(A ∩ (H : Set G)) := by
  rw [← Nat.card_image_of_injOn (H.subtype_injective.injOn (s := part A H))]
  apply congrArg (fun U : Set G => Nat.card U)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx'⟩, hx, rfl⟩

theorem card_part_map (A : Set G) (H : Subgroup G) (J : Subgroup H) :
    Nat.card (part A (J.map H.subtype)) = Nat.card (part (part A H) J) := by
  rw [card_part, card_part, ← Nat.card_image_of_injOn
    (H.subtype_injective.injOn (s := part A H ∩ (J : Set H)))]
  apply congrArg (fun U : Set G => Nat.card U)
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨y, ⟨hx, hy⟩, rfl⟩
    exact ⟨hx, y, hy, rfl⟩

/-- Representatives taken from the set itself, one per occupied coset. -/
theorem representatives (A : Set G) (H : Subgroup G) :
    ∃ R : Set G, R ⊆ A ∧ Nat.card R = cosets A H ∧
      Set.InjOn (QuotientGroup.mk (s := H)) R ∧
      A ⊆ R * (H.subtype '' part (A⁻¹ * A) H) := by
  let q := QuotientGroup.mk (s := H)
  have he (y : q '' A) : ∃ x ∈ A, q x = y := y.2
  choose r hr her using he
  let R := Set.range r
  have hi : Set.InjOn q R := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [her, her] at h
    rw [Subtype.ext h]
  refine ⟨R, ?_, ?_, hi, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hr x
  · have eq : q '' R = q '' A := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨r x, hr x, rfl⟩
      · intro hz
        exact ⟨r ⟨z, hz⟩, ⟨_, rfl⟩, her _⟩
    rw [← Nat.card_image_of_injOn hi, eq]
    rfl
  · intro x hx
    let y : q '' A := ⟨q x, x, hx, rfl⟩
    have hm : (r y)⁻¹ * x ∈ H := QuotientGroup.eq.mp (her y)
    refine ⟨r y, ⟨_, rfl⟩, (r y)⁻¹ * x, ⟨⟨_, hm⟩, ?_, rfl⟩, mul_inv_cancel_left _ _⟩
    exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (hr y)) hx

theorem cosets_cover (A : Set G) (H : Subgroup G) :
    ∃ R : Set G, R ⊆ A ∧ Nat.card R = cosets A H ∧ A ⊆ R * (H : Set G) := by
  obtain ⟨R, hR, he, _, hcov⟩ := representatives A H
  exact ⟨R, hR, he, hcov.trans (Set.mul_subset_mul_left (by
    rintro _ ⟨x, _, rfl⟩
    exact x.2))⟩

theorem card_le_cosets_mul (A : Set G) (H : Subgroup G) [Finite G] :
    Nat.card A ≤ cosets A H * Nat.card (part (A⁻¹ * A) H) := by
  obtain ⟨R, _, he, _, hcov⟩ := representatives A H
  have h := (Nat.card_mono (Set.toFinite _) hcov).trans Set.natCard_mul_le
  rwa [he, Nat.card_image_of_injOn H.subtype_injective.injOn] at h

theorem cosets_mul_le [Finite G] (A : Set G) (H : Subgroup G) (T : Set H) :
    cosets A H * Nat.card T ≤ Nat.card (A * (H.subtype '' T)) := by
  obtain ⟨R, hR, he, hi, _⟩ := representatives A H
  rw [← he, ← Nat.card_prod]
  let f : R × T → ↥(A * (H.subtype '' T)) := fun ⟨x, y⟩ =>
    ⟨x * (y : G), Set.mul_mem_mul (hR x.2) (Set.mem_image_of_mem _ y.2)⟩
  apply Nat.card_le_card_of_injective f
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have e : (x : G) * (y : G) = (x' : G) * (y' : G) := congrArg Subtype.val h
  have hx : x = x' := by
    apply Subtype.ext
    apply hi x.2 x'.2
    rw [QuotientGroup.eq]
    have eq : (x : G)⁻¹ * x' = (y : G) * (y' : G)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e, inv_mul_cancel_left]
    rw [eq]
    exact H.mul_mem y.1.2 (H.inv_mem y'.1.2)
  subst x'
  exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_left_cancel e)))

theorem cosets_part_le [Finite G] (A B : Set G) (H : Subgroup G) :
    cosets A H * Nat.card (part B H) ≤ Nat.card (A * B) :=
  (cosets_mul_le A H _).trans (Nat.card_mono (Set.toFinite _) (Set.mul_subset_mul_left
    (Set.image_preimage_subset _ _)))

theorem cosets_le_cover [Finite G] {A R : Set G} {H : Subgroup G}
    (h : A ⊆ R * (H : Set G)) : cosets A H ≤ Nat.card R := by
  let q := QuotientGroup.mk (s := H)
  suffices q '' A ⊆ q '' R from
    (Nat.card_mono (Set.toFinite _) this).trans (Nat.card_image_le (Set.toFinite _))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, z, hz, rfl⟩ := h hx
  exact ⟨r, hr, QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using hz)⟩

theorem cosets_le_index [Finite G] (A : Set G) (H : Subgroup G) : cosets A H ≤ H.index :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem cosets_pos [Finite G] {A : Set G} (h : A.Nonempty) (H : Subgroup G) :
    0 < cosets A H := by
  have : Nonempty ↥(QuotientGroup.mk (s := H) '' A) :=
    (h.image (QuotientGroup.mk (s := H))).to_subtype
  exact Nat.card_pos

theorem cosets_mono [Finite G] {A B : Set G} (h : A ⊆ B) (H : Subgroup G) :
    cosets A H ≤ cosets B H :=
  Nat.card_mono (Set.toFinite _) (Set.image_mono h)

theorem cosets_refine [Finite G] (A : Set G) (H : Subgroup G) (J : Subgroup H) :
    cosets A (J.map H.subtype) ≤ cosets A H * cosets (part (A⁻¹ * A) H) J := by
  obtain ⟨R, _, he, _, hcov⟩ := representatives A H
  obtain ⟨T, _, ht, hT⟩ := cosets_cover (part (A⁻¹ * A) H) J
  have hs : A ⊆ R * (H.subtype '' T) * (↑(J.map H.subtype) : Set G) := by
    rw [mul_assoc, Subgroup.coe_map, ← Set.image_mul]
    exact hcov.trans (Set.mul_subset_mul_left (Set.image_mono hT))
  have h := (cosets_le_cover hs).trans Set.natCard_mul_le
  rwa [Nat.card_image_of_injOn H.subtype_injective.injOn, he, ht] at h

theorem cosets_subgroup [Finite G] (A : Set G) (H : Subgroup G) (J : Subgroup H) :
    cosets A (J.map H.subtype) ≤ cosets A H * J.index :=
  (cosets_refine A H J).trans (Nat.mul_le_mul_left _ (cosets_le_index _ _))

theorem cosets_comap (f : G →* Q) (A : Set G) (J : Subgroup Q) :
    cosets A (J.comap f) = cosets (f '' A) J := by
  let q := QuotientGroup.mk (s := J.comap f)
  let r := QuotientGroup.mk (s := J)
  let F : G ⧸ J.comap f → Q ⧸ J := Quotient.map' f (by
    intro x y he
    rw [QuotientGroup.leftRel_apply] at he ⊢
    rw [← map_inv, ← map_mul]
    exact he)
  have hi : Function.Injective F := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change r (f a) = r (f b) → q a = q b
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact id
  change Nat.card (q '' A) = Nat.card (r '' (f '' A))
  rw [← Nat.card_image_of_injOn (hi.injOn (s := q '' A)), Set.image_image, Set.image_image]
  rfl

theorem cosets_ker (f : G →* Q) (A : Set G) :
    cosets A f.ker = Nat.card (f '' A) := by
  rw [← MonoidHom.comap_bot, cosets_comap]
  exact Nat.card_image_of_injOn (fun a _ b _ he => inv_mul_eq_one.mp
    (Subgroup.mem_bot.mp (QuotientGroup.eq.mp he)))

theorem card_le_image_mul_part [Finite G] (f : G →* Q) (A : Set G) :
    Nat.card A ≤ Nat.card (f '' A) * Nat.card (part (A⁻¹ * A) f.ker) := by
  rw [← cosets_ker]
  exact card_le_cosets_mul _ _

theorem image_mul_part_le [Finite G] (f : G →* Q) (A B : Set G) :
    Nat.card (f '' A) * Nat.card (part B f.ker) ≤ Nat.card (A * B) := by
  rw [← cosets_ker]
  exact cosets_part_le _ _ _

/-- Refining the subgroup pays only its relative index. -/
theorem cosets_refine_le [Finite G] (A : Set G) {H J : Subgroup G} (hj : J ≤ H) :
    cosets A J ≤ cosets A H * J.relIndex H := by
  have he : (J.subgroupOf H).map H.subtype = J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hj hx⟩, hx, rfl⟩
  simpa only [he, Subgroup.relIndex] using cosets_subgroup A H (J.subgroupOf H)

/-- A finite nilpotent group has a subgroup at every size scale up to a
factor of its exponent. Enlarge a maximal candidate inside its normalizer. -/
theorem subgroup_at_scale [Finite G] [Group.IsNilpotent G] {m n : ℕ}
    (hm : 0 < m) (hexp : ∀ x : G, x ^ m = 1) (hn : 0 < n) (hG : n ≤ Nat.card G) :
    ∃ L : Subgroup G, Nat.card L ≤ n ∧ n ≤ m * Nat.card L := by
  letI := Fintype.ofFinite G
  let S := Finset.univ.filter (fun L : Subgroup G => Nat.card L ≤ n)
  have hS (L : Subgroup G) : L ∈ S ↔ Nat.card L ≤ n := by simp [S]
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image S (fun L => Nat.card L)
    ⟨⊥, (hS _).mpr (by simpa using hn)⟩
  refine ⟨L, (hS _).mp hL, ?_⟩
  by_cases h : L = ⊤
  · rw [h, Subgroup.card_top]
    exact hG.trans (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨x, hx, hout⟩ := SetLike.exists_of_lt
    (normalizerCondition_of_isNilpotent L (lt_top_iff_ne_top.mpr h))
  let J := L ⊔ Subgroup.zpowers x
  have hj : Nat.card L < Nat.card J := by
    have hc : (L : Set G) ⊂ (J : Set G) :=
      ⟨show L ≤ J from le_sup_left, fun e => hout (e (show x ∈ J from
        (le_sup_right : Subgroup.zpowers x ≤ J) (Subgroup.mem_zpowers x)))⟩
    simpa only [← Nat.card_coe_set_eq] using Set.ncard_lt_ncard hc
  have hnj : n < Nat.card J :=
    lt_of_not_ge (fun hn' => hj.not_ge (hmax _ ((hS J).mpr hn')))
  have he : (J : Set G) = (L : Set G) * (Subgroup.zpowers x : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ (Subgroup.zpowers_le.mpr hx)
  have hc : Nat.card J ≤ Nat.card L * Nat.card (Subgroup.zpowers x) := by
    change Nat.card ↥(J : Set G) ≤ _
    rw [he]
    exact Set.natCard_mul_le
  rw [Nat.card_zpowers] at hc
  rw [mul_comm]
  exact hnj.le.trans (hc.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one (hexp x)))))

/-- The extra horizontal factor in the cover cancels the inverse
horizontal factor in the bound on the model size. -/
theorem trim_weighted [Finite G] [Group.IsNilpotent G] {m n u v d : ℕ}
    (hm : 0 < m) (hexp : ∀ x : G, x ^ m = 1) (hn : 0 < n)
    (A : Set G) (H : Subgroup G) (hsize : u * Nat.card H ≤ v * n)
    (hcov : cosets A H ≤ u * d) :
    ∃ J : Subgroup G, J ≤ H ∧ Nat.card J ≤ n ∧
      cosets A J ≤ max u (v * m) * d := by
  rcases le_total (Nat.card H) n with h|h
  · exact ⟨H, le_rfl, h, hcov.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩
  have hpow (x : H) : x ^ m = 1 := Subtype.ext (by rw [Subgroup.coe_pow, hexp]; rfl)
  obtain ⟨L, hL, hL'⟩ := subgroup_at_scale hm hpow hn h
  have hi : u * L.index ≤ v * m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card L from Nat.card_pos)
    rw [mul_assoc, Subgroup.index_mul_card, mul_assoc]
    exact hsize.trans (Nat.mul_le_mul_left _ hL')
  refine ⟨L.map H.subtype, Subgroup.map_subtype_le L,
    (Subgroup.card_map_of_injective H.subtype_injective).le.trans hL, ?_⟩
  calc
    _ ≤ cosets A H * L.index := cosets_subgroup A H L
    _ ≤ u * d * L.index := Nat.mul_le_mul_right _ hcov
    _ = u * L.index * d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hi.trans (le_max_right _ _))

/-- Impose the exact size constraint at a cost proportional to the excess size. -/
theorem trim_cover [Finite G] [Group.IsNilpotent G] {m n d : ℕ}
    (hm : 0 < m) (hexp : ∀ x : G, x ^ m = 1) (hn : 0 < n) (hd : 0 < d)
    (A : Set G) (H : Subgroup G) (hsize : Nat.card H ≤ d * n) :
    ∃ J : Subgroup G, J ≤ H ∧ Nat.card J ≤ n ∧
      cosets A J ≤ cosets A H * (d * m) := by
  obtain ⟨J, hJ, hJ', hc⟩ := trim_weighted hm hexp hn A H
    (u := 1) (v := d) (d := cosets A H) (by rwa [one_mul]) (by rw [one_mul])
  rw [max_eq_right (Nat.mul_pos hd hm), mul_comm] at hc
  exact ⟨J, hJ, hJ', hc⟩

end BGT.Poly
