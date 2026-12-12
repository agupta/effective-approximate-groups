module
public import CPSamplePower
public import Cells
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section
/-! Translating each entry of a good sample. The cost depends on the
doubling of the set, even in a very large ambient group. -/
noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A : Finset G} {k m q : ℕ}

theorem orbit (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) (F : Finset (Tuple ↥A m q))
    (large : Fintype.card (Tuple ↥A m q) ≤ 2*F.card) :
    ∃ U ⊆ A, A.card ≤ 2*k^(m*q)*U.card ∧
      ∀ s ∈ U, ∀ t ∈ U, ∃ a ∈ F, ∃ b ∈ F, ∀ i j, (a i j).val*s⁻¹ = (b i j).val*t⁻¹ := by
  letI : Nonempty ↥A := ⟨⟨1,one⟩⟩
  let color (p : Tuple ↥A m q × ↥A) : Tuple ↥(A^2) m q :=
    fun i j => ⟨_,by rw [sq]; exact mul_mem_mul (p.1 i j).property (inv _ p.2.property)⟩
  have pos : 0 < Fintype.card (Tuple ↥A m q) := Fintype.card_pos
  obtain ⟨B,hB,size,same⟩ := Spectral.large_fiber (F ×ˢ (univ : Finset ↥A))
    ((card_pos.mp (by omega : 0 < F.card)).product univ_nonempty) color
  let c (p : Tuple ↥A m q × ↥A) := p.2.val
  let U := B.image c
  have inject : Set.InjOn c B := by
    intro x hx y hy e
    have d := same x hx y hy
    refine Prod.ext ?_ (Subtype.ext e)
    funext i j
    apply Subtype.ext
    have h : (x.1 i j).val*x.2.val⁻¹ = (y.1 i j).val*y.2.val⁻¹ :=
      congrArg Subtype.val (congrFun (congrFun d i) j)
    change x.2.val = y.2.val at e
    rw [e] at h
    exact mul_right_cancel h
  have count (V : Finset G) : Fintype.card (Tuple ↥V m q) = V.card^(m*q) := by
    simp [Tuple,← pow_mul,Nat.mul_comm]
  rw [card_product,card_univ,Fintype.card_coe,count] at size
  rw [count] at pos large
  refine ⟨U,image_subset_iff.mpr (fun x _ => x.2.property),?_,?_⟩
  · have u := size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dbl _))
    rw [_root_.mul_pow] at u
    apply Nat.le_of_mul_le_mul_left _ pos
    apply (Nat.mul_le_mul_right A.card large).trans
    unfold U
    rw [card_image_of_injOn inject,mul_assoc]
    exact (Nat.mul_le_mul_left 2 u).trans_eq (by ring)
  intro s hs t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  exact ⟨_,(mem_product.mp (hB hx)).1,_,(mem_product.mp (hB hy)).1,fun i j =>
    congrArg Subtype.val (congrFun (congrFun (same x hx y hy) i) j)⟩

def hit (A : Finset G) (x : G) (a : ↥A) : ℝ := if x*a.val⁻¹ ∈ A^2 then 1 else 0
def overlap (A : Finset G) (x : G) := 𝔼 a, hit A x a
def signal (k : ℕ) (A : Finset G) (x : G) := overlap A x ^ blocks k

theorem hit_sq (x : G) (a : ↥A) : hit A x a ^ 2 ≤ hit A x a := by
  unfold hit
  split <;> norm_num

theorem overlap_nn (A : Finset G) (x : G) : 0 ≤ overlap A x :=
  expect_nonneg (fun _ _ => by unfold hit; split <;> norm_num)

theorem overlap_le (one : (1:G) ∈ A) (x : G) : overlap A x ≤ 1 := by
  letI : Nonempty ↥A := ⟨⟨1,one⟩⟩
  exact expect_le univ_nonempty (fun _ _ => by unfold hit; split <;> norm_num)

theorem signal_in (inv : ∀ a ∈ A, a⁻¹ ∈ A) {x : G} (hx : x ∈ A) (k : ℕ) :
    signal k A x = 1 := by
  letI : Nonempty ↥A := ⟨⟨x,hx⟩⟩
  have e (a : ↥A) : hit A x a = 1 := if_pos (by rw [sq]; exact mul_mem_mul hx (inv _ a.property))
  simp only [signal,overlap,e,expect_const univ_nonempty,one_pow]

variable [Fintype G]

theorem overlap_mass (one : (1:G) ∈ A) : (∑ x, overlap A x) = ((A^2).card:ℝ) := by
  letI : Nonempty ↥A := ⟨⟨1,one⟩⟩
  have e (a : ↥A) : (∑ x, hit A x a) = ((A^2).card:ℝ) := by
    exact (Fintype.sum_equiv (Equiv.mulRight a.val⁻¹) _ (fun x => if x ∈ A^2 then (1:ℝ) else 0)
      (fun _ => rfl)).trans (by simp)
  unfold overlap
  rw [← expect_sum_comm]
  simp only [e,expect_const univ_nonempty]

def energy (f : G → ℝ) := ∑ x, f x ^ 2

theorem mass_lower (inv : ∀ a ∈ A, a⁻¹ ∈ A) (k : ℕ) :
    (A.card:ℝ) ≤ energy (signal k A) := by
  have eq : ∑ x ∈ A, signal k A x ^ 2 = (A.card:ℝ) := by
    apply (sum_congr rfl (g := fun _ => (1:ℝ)) (fun x hx => by rw [signal_in inv hx,one_pow])).trans
    simp
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)

def err (k : ℕ) (A : Finset G) (a : Tuple ↥A (blocks k) (width (blocks k))) :=
  ∑ x, (estimate (hit A x) a - signal k A x)^2

theorem many (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) :
    Fintype.card (Tuple ↥A (blocks k) (width (blocks k))) ≤
      2 * (univ.filter fun a => err k A a ≤ energy (signal k A)/10000000).card := by
  letI : Nonempty ↥A := ⟨⟨1,one⟩⟩
  have b := mass_lower inv k
  have p := lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr (show A.Nonempty from ⟨_,one⟩))) b
  apply half_good _ (by positivity) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))

  rw [expect_sum_comm]
  refine (sum_le_sum (fun x _ => power_variance (blocks_pos k) rfl (hit A x) (overlap A x)
    rfl (hit_sq x))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,overlap_mass one]
  have up : ((A^2).card:ℝ) ≤ k*(A.card:ℝ) := by exact_mod_cast dbl
  have d := (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (1/2:ℝ)^(blocks k)))
  rw [← mul_assoc] at d
  have c := d.trans (mul_le_mul (blocks_bound k) b (by positivity) (by norm_num))
  change 1/1000000000 * energy (signal k A) + _ ≤ _
  linarith

def separation (f : G → ℝ) (s t : G) := ∑ x, (f (x*s) - f (x*t))^2

theorem translated (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) :
    ∃ U ⊆ A, A.card ≤ shrink k * U.card ∧ ∀ s ∈ U, ∀ t ∈ U,
      separation (signal k A) s t ≤ energy (signal k A)/1000000 := by
  obtain ⟨U,sub,sz,same⟩ := orbit one inv dbl (univ.filter fun a =>
    err k A a ≤ energy (signal k A)/10000000) (many one inv dbl)
  refine ⟨U,sub,sz,?_⟩
  intro s hs t ht
  obtain ⟨a,ma,b,mb,e⟩ := same s hs t ht
  have eq (x : G) : estimate (hit A (x*s)) a = estimate (hit A (x*t)) b := by
    apply prod_congr rfl
    intro i _
    apply expect_congr rfl
    intro j _
    have w := congrArg Inv.inv (e i j)
    simp only [mul_inv_rev,inv_inv] at w
    rw [hit,hit,mul_assoc,mul_assoc,w]
  have bound : separation (signal k A) s t ≤ 2*err k A a + 2*err k A b := by
    unfold separation err
    rw [← Equiv.sum_comp (Equiv.mulRight s) (fun x =>
      (estimate (hit A x) a - signal k A x)^2),
      ← Equiv.sum_comp (Equiv.mulRight t) (fun x =>
      (estimate (hit A x) b - signal k A x)^2),mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    change _ ≤ 2*(estimate (hit A (x*s)) a - signal k A (x*s))^2 + 2*(estimate (hit A (x*t)) b - signal k A (x*t))^2
    rw [eq]
    nlinarith [sq_nonneg (2*estimate (hit A (x*t)) b - signal k A (x*s) - signal k A (x*t))]
  linarith [(mem_filter.mp ma).2,(mem_filter.mp mb).2,mass_lower inv k,
    Nat.cast_nonneg (α := ℝ) A.card]

end BGT.CP
