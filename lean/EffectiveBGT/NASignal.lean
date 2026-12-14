module
public import EffectiveBGT.NACutoff
public import EffectiveBGT.CPSamplePower
public import EffectiveBGT.NACorrect

@[expose] public noncomputable section
/-! All signals have finite support. We only need sums over
arbitrary finite test sets, even when the ambient group is infinite. -/
namespace BGT.NA
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E S : Finset G}
  {m k : ℕ} {x y : G}

omit [Group G] in
theorem sum_local {f : G → ℝ} (nn : ∀ x, 0 ≤ f x) (supp : ∀ x ∉ S, f x = 0)
    (X : Finset G) (j : G → G) (inj : Function.Injective j) :
    ∑ x ∈ X, f (j x) ≤ ∑ y ∈ S, f y := by
  rw [← sum_image inj.injOn]
  have sub : X.image j ⊆ X.image j ∪ S := subset_union_left
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nn _)).trans
  exact le_of_eq (sum_subset subset_union_right (fun x _ hx => supp x hx)).symm

namespace Cutoff
variable (C : Cutoff D E m)

def hit (x : G) (a : ↥D) := C.w (x*a.val⁻¹)
def mean (x : G) := 𝔼 a, C.hit x a
def f (k : ℕ) (x : G) := C.mean x ^ blocks k
def energy (k : ℕ) := ∑ x ∈ D^4, C.f k x ^ 2
def sep (k : ℕ) (X : Finset G) (s t : G) :=
  ∑ x ∈ X, (C.f k (x*s)-C.f k (x*t))^2

theorem hit_sq (x : G) (a : ↥D) : C.hit x a ^ 2 ≤ C.hit x a := by
  unfold hit
  exact pow_le_of_le_one (C.nn _) (C.le _) (by decide)

theorem mean_nn (x : G) : 0 ≤ C.mean x := expect_nonneg (fun _ _ => C.nn _)

theorem mean_le (one : (1:G) ∈ D) (x : G) : C.mean x ≤ 1 := by
  have : Nonempty ↥D := ⟨⟨1,one⟩⟩
  exact expect_le univ_nonempty (fun _ _ => C.le _)

theorem top_f (sym : ∀ a ∈ D, a⁻¹ ∈ D) (k : ℕ) (hx : x ∈ D) : C.f k x = 1 := by
  have : Nonempty ↥D := ⟨⟨x,hx⟩⟩
  have e (a : ↥D) : C.hit x a = 1 := C.top _ (by rw [sq]; exact mul_mem_mul hx (sym _ a.property))
  simp only [f,mean,e,expect_const univ_nonempty,one_pow]

theorem hit_zero (hx : x ∉ D^4) (a : ↥D) : C.hit x a = 0 := by
  apply C.zero
  intro h
  apply hx
  rw [show (4:ℕ) = 3+1 by decide,pow_succ]
  simpa using mul_mem_mul h a.property

theorem f_zero (k : ℕ) (hx : x ∉ D^4) : C.f k x = 0 := by
  simp [f,mean,C.hit_zero hx,zero_pow (blocks_pos k).ne']

theorem lip_f (one : (1:G) ∈ D) (k : ℕ)
    (small : ∀ a ∈ D, (x*a⁻¹)⁻¹*(y*a⁻¹) ∈ E) :
    |C.f k x-C.f k y| ≤ (blocks k:ℝ)/m := by
  have : Nonempty ↥D := ⟨⟨1,one⟩⟩
  have t : |C.mean x-C.mean y| ≤ 1/(m:ℝ) := by
    unfold mean
    rw [← expect_sub_distrib]
    apply (abs_expect_le ..).trans
    exact expect_le univ_nonempty (fun a _ => C.lip _ _ (small _ a.property))
  have b : max |C.mean x| |C.mean y| ≤ 1 := by
    rw [abs_of_nonneg (C.mean_nn _),abs_of_nonneg (C.mean_nn _)]
    exact max_le (C.mean_le one _) (C.mean_le one _)
  apply (abs_pow_sub_pow_le ..).trans
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀
    (le_trans (abs_nonneg _) (le_max_left _ _)) b)).trans
  exact (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq (by ring)

theorem lower (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D) (k : ℕ) :
    (D.card:ℝ) ≤ C.energy k := by
  have eq : ∑ x ∈ D, C.f k x ^ 2 = (D.card:ℝ) := by
    apply (sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ hx => by rw [C.top_f sym k hx,one_pow])).trans
    simp
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (mem_higher one (by decide)) (fun _ _ _ => sq_nonneg _)

theorem positive (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D) (k : ℕ) : 0 < C.energy k :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨_,one⟩)) (C.lower one sym k)

theorem translated_le (k : ℕ) (X : Finset G) (s : G) :
    ∑ x ∈ X, C.f k (x*s)^2 ≤ C.energy k :=
  sum_local (f := fun x => C.f k x ^ 2) (fun _ => sq_nonneg _)
    (fun _ hx => by simp [C.f_zero k hx]) X (fun x => x*s) (fun _ _ h => mul_right_cancel h)

theorem translated_eq (k : ℕ) (X : Finset G) (s : G)
    (l : ∀ x ∈ D^4, x*s⁻¹ ∈ X) :
    ∑ x ∈ X, C.f k (x*s)^2 = C.energy k := by
  apply le_antisymm (C.translated_le ..)
  have hs := sum_inj_le (fun x => x*s⁻¹)
    (fun _ _ h => mul_right_cancel h) l (fun x => C.f k (x*s)^2) (fun _ => sq_nonneg _)
  simp only [inv_mul_cancel_right] at hs
  exact hs

theorem sep_bd (k : ℕ) (X : Finset G) (s t : G) : C.sep k X s t ≤ 4*C.energy k := by
  have b (x : G) : (C.f k (x*s)-C.f k (x*t))^2 ≤
      2*C.f k (x*s)^2+2*C.f k (x*t)^2 := by nlinarith [sq_nonneg (C.f k (x*s)+C.f k (x*t))]
  apply (sum_le_sum (s := X) (fun x _ => b x)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [C.translated_le k X s,C.translated_le k X t]

end Cutoff
end BGT.NA
