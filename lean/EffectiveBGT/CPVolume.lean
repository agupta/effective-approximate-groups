module
public import EffectiveBGT.CPAmplify
public import EffectiveBGT.CPRank

@[expose] public noncomputable section
/-! An explicit relative lower bound for a simultaneous Bohr
neighbourhood in A². No density or minimal model is needed. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} {q m n k M : ℕ}


theorem repetitions (inv : ∀ a ∈ A, a⁻¹ ∈ A) (sub : U ⊆ A) (ne : U.Nonempty)
    (dbl : (A^2).card ≤ k*A.card) (sz : A.card ≤ 2^m * U.card) (hq : 0 < q) :
    ∃ V ⊆ U, A.card ≤ 2*(k*2^m)^(m*q)*2^m*V.card ∧
      ∀ s ∈ V, ∀ t ∈ V, ∃ x ∈ good U m q, ∃ y ∈ good U m q,
        ∀ i j, (x i j).val*s⁻¹ = (y i j).val*t⁻¹ := by
  have : Nonempty ↥U := ⟨⟨_,ne.choose_spec⟩⟩
  let color (p : Tuple ↥U m q × ↥U) : Tuple ↥(A^2) m q :=
    fun i j => ⟨_,by rw [sq]; exact mul_mem_mul (sub (p.1 i j).property) (inv _ (sub p.2.property))⟩
  have large := good_many ne hq m
  have pos : 0 < Fintype.card (Tuple ↥U m q) := Fintype.card_pos
  obtain ⟨B,hB,size,same⟩ := Spectral.large_fiber (good U m q ×ˢ (univ : Finset ↥U))
    ((card_pos.mp (by omega : 0 < (good U m q).card)).product univ_nonempty) color
  let c (p : Tuple ↥U m q × ↥U) := p.2.val
  let V := B.image c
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
  have count (W : Finset G) : Fintype.card (Tuple ↥W m q) = W.card^(m*q) := by
    simp [Tuple,← pow_mul,Nat.mul_comm]
  rw [card_product,card_univ,Fintype.card_coe,count] at size
  rw [count] at pos large
  refine ⟨V,image_subset_iff.mpr (fun x _ => x.2.property),?_,?_⟩
  · have l : (A^2).card ≤ k*2^m*U.card := by
      rw [mul_assoc]
      exact dbl.trans (Nat.mul_le_mul_left _ sz)
    have u := size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l _))
    rw [_root_.mul_pow] at u
    apply sz.trans
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U.card large)).trans
    unfold V
    rw [card_image_of_injOn inject,mul_assoc 2 (good U m q).card]
    exact (Nat.mul_le_mul_left (2^m) (Nat.mul_le_mul_left 2 u)).trans_eq (by ring)
  intro s hs t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  exact ⟨_,(mem_product.mp (hB hx)).1,_,(mem_product.mp (hB hy)).1,fun i j =>
    congrArg Subtype.val (congrFun (congrFun (same x hx y hy) i) j)⟩

namespace Spectrum
variable (S : Spectrum A U)

theorem discrepancy (sub : U ⊆ A) (ne : U.Nonempty)
    {s t : G} (hs : s ∈ U) (ht : t ∈ U) (i : S.I)
    (x y : Fin q → ↥U) (e : ∀ j, (x j).val*s⁻¹ = (y j).val*t⁻¹) :
    |S.phase (s*t⁻¹) i| ≤ 4*(‖S.deviation i x‖+‖S.deviation i y‖) := by
  have a := S.inc _ (sub hs)
  have b := S.inc _ (sub ht)
  have eq : (𝔼 j, S.char i (x j).val)*S.char i t =
      (𝔼 j, S.char i (y j).val)*S.char i s := by
    rw [expect_mul,expect_mul]
    apply expect_congr rfl
    intro j _
    have w := congrArg (S.char i) (e j)
    rw [S.map _ _ (S.inc _ (sub (x j).property)) _ (S.H.inv_mem a),
      S.map _ _ (S.inc _ (sub (y j).property)) _ (S.H.inv_mem b),
      S.char_inv i a,S.char_inv i b,← div_eq_mul_inv,← div_eq_mul_inv] at w
    exact (div_eq_div_iff (S.nz i s) (S.nz i t)).mp w
  have val : S.avg i * (S.char i s-S.char i t) =
      S.deviation i x*S.char i t - S.deviation i y*S.char i s := by
    rw [deviation,deviation,sub_mul,sub_mul,eq]
    ring
  have bd := norm_sub_le (S.deviation i x*S.char i t) (S.deviation i y*S.char i s)
  rw [← val,norm_mul,norm_mul,norm_mul,S.unit,S.unit,mul_one,mul_one] at bd
  linarith [S.phase_bound a b i,mul_le_mul_of_nonneg_right (S.avg_large ne i)
    (norm_nonneg (S.char i s-S.char i t))]

theorem narrow (one : (1:G) ∈ A) (sub : U ⊆ A) (ne : U.Nonempty)
    (hk : 0 < k) (hm : 0 < m) (hM : 0 < M) (sz : A.card ≤ 2^m*U.card)
    (growth : (A^(m+1)).card ≤ k^m*A.card)
    {s t : G} (hs : s ∈ U) (ht : t ∈ U)
    {x y : Tuple ↥U m (lane k M)} (hx : x ∈ good U m (lane k M))
    (hy : y ∈ good U m (lane k M)) (e : ∀ i j, (x i j).val*s⁻¹ = (y i j).val*t⁻¹) :
    S.small (1/M) (s*t⁻¹) := by
  intro i
  let q := lane k M
  let p := |S.phase (s*t⁻¹) i|
  have l : ((q:ℝ)*p^2/32)^m ≤ S.product i x * S.product i y := by
    unfold product
    rw [← prod_mul_distrib]
    apply le_trans (b := ∏ _ : Fin m, ((q:ℝ)*p^2/32)) (by simp [div_pow])
    apply prod_le_prod₀ (by intros; unfold p; positivity)
    intro j _
    let a := ‖S.deviation i (x j)‖
    let b := ‖S.deviation i (y j)‖
    have r : p ≤ 4*(a+b) := S.discrepancy sub ne hs ht i _ _ (e j)
    have z : p^2 ≤ 32*(a^2+b^2) := by
      nlinarith only [pow_le_pow_left₀ (abs_nonneg _) r 2,sq_nonneg (a-b)]
    change _ ≤ (1+(q:ℝ)*a^2)*(1+(q:ℝ)*b^2)
    nlinarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) q),
      sq_nonneg ((q:ℝ)*a*b)]
  have up : S.product i x * S.product i y ≤ (1024*(k:ℝ)^2)^m := by
    apply (mul_le_mul (S.product_good one sub ne sz growth i hx)
      (S.product_good one sub ne sz growth i hy)
      (prod_nonneg (by intros; positivity)) (by positivity)).trans
    rw [← sq,_root_.mul_pow,← pow_mul,mul_comm m 2,pow_mul,
      show (1024:ℝ)*k^2 = 8^2*(4*(k:ℝ))^2 by ring,_root_.mul_pow (8^2:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hm.ne') (by positivity)
  have z : (q:ℝ)*p^2/32 ≤ 1024*(k:ℝ)^2 := by
    by_contra! h
    exact (l.trans up).not_gt (pow_lt_pow_left₀ h (by positivity) hm.ne')
  change p ≤ 1/M
  rw [le_div_iff₀ (by positivity)]
  have t : 0 < (k:ℝ)^2 := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ t
  unfold q lane at z
  push_cast at z
  linarith

theorem core_size (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A) (sub : U ⊆ A)
    (ne : U.Nonempty) (hk : 0 < k) (hm : 0 < m) (hM : 0 < M) (sz : A.card ≤ 2^m*U.card)
    (dbl : (A^2).card ≤ k*A.card) (growth : (A^(m+1)).card ≤ k^m*A.card) :
    A.card ≤ expense k m M * (S.core (1/M)).card := by
  obtain ⟨V,hV,size,h⟩ := repetitions inv sub ne dbl sz (show 0 < lane k M by unfold lane; positivity)
  have p := (card_pos.mpr (show A.Nonempty from ⟨_,one⟩)).trans_le size
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_mul_pos_left p)
  apply size.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun s => s*t⁻¹) _ (fun _ _ _ _ eq => mul_right_cancel eq)
  intro s hs
  obtain ⟨x,hx,y,hy,e⟩ := h s hs t ht
  have l : s*t⁻¹ ∈ A^2 := by rw [sq]; exact mul_mem_mul (sub (hV hs)) (inv _ (sub (hV ht)))
  exact S.mem_core.mpr ⟨pow_subset_pow_right one (by decide : 2 ≤ 4) l,
    S.narrow one sub ne hk hm hM sz growth (hV hs) (hV ht) hx hy e⟩

end Spectrum
end BGT.CP
