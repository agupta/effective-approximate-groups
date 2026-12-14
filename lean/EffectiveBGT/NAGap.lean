module
public import EffectiveBGT.NANet

@[expose] public noncomputable section
namespace BGT.NA.Net
open Classical Finset
open scoped BigOperators Pointwise
set_option maxRecDepth 8192

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {T k : ℕ} (N : Net D E T) [NeZero T]
  (C : Cutoff D E (layers k T))

/-- The window contains every support needed for the separation estimate. -/
def window := D^4 / ((univ.image N.w)*D^80)

theorem inside (z : N.Box) {g : G} (hg : g ∈ D^80) :
    ∀ x ∈ D^4, x*(N.w z*g)⁻¹ ∈ N.window := by
  intro x hx
  rw [← div_eq_mul_inv]
  exact div_mem_div hx (mul_mem_mul (mem_image_of_mem _ (mem_univ _)) hg)

theorem full (one : (1:G) ∈ D) (z : N.Box) :
    ∑ x ∈ N.window, C.f k (x*N.w z)^2 = C.energy k :=
  C.translated_eq k _ _ (by simpa using N.inside z (one_mem_pow one))

omit [NeZero T] in
theorem tiny {v : ℝ} (t : 10000000 ≤ T) (p : 0 ≤ v) : 5*v/T ≤ v/1000000 := by
  have b : (10000000:ℝ) ≤ T := by exact_mod_cast t
  rw [div_le_iff₀ (by linarith : 0 < (T:ℝ))]
  nlinarith

theorem frequent (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 10000000 ≤ T) (growth : (D^4).card ≤ k*D.card)
    {s u : G} (hs : s ∈ D) (hu : u ∈ D)
    (near : ∀ X, C.sep k X s u ≤ C.energy k/1000000) {x : G} (hx : x ∈ D) :
    (𝔼 z : N.Box, C.sep k N.window (N.w (z*N.e (x*s))) (N.w (z*N.e (x*u)))) ≤
      C.energy k/100000 := by
  have l (y : G) (hy : y ∈ D) : x*y ∈ D^80 :=
    pow_subset_pow_right one (by decide : 2 ≤ 80) (by rw [sq]; exact mul_mem_mul hx hy)
  have ep := C.positive one sym k
  have left := (N.basic C one sym p (by omega) growth N.window (l s hs)).trans (tiny t ep.le)
  have right := (N.basic C one sym p (by omega) growth N.window (l u hu)).trans (tiny t ep.le)
  have mid (z : N.Box) : C.sep k N.window (N.w z*(x*s)) (N.w z*(x*u)) ≤ C.energy k/1000000 := by
    rw [← mul_assoc,← mul_assoc,C.common]
    exact near _
  have f (z : N.Box) :=
    C.flip k N.window (N.w z*(x*u)) (N.w (z*N.e (x*u)))
  apply (expect_le_expect (s := univ) (fun z _ => C.tri k N.window (N.w (z*N.e (x*s)))
    (N.w z*(x*s)) (N.w z*(x*u)) (N.w (z*N.e (x*u))))).trans
  simp only [f,expect_add_distrib,← mul_expect]
  linarith only [left,right,ep,expect_le univ_nonempty (fun z _ => mid z)]

theorem gap (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D)
    (p : 0 < k) (t : 10000000 ≤ T) (growth : (D^4).card ≤ k*D.card)
    {g : G} (hg : g ∈ D^16) (miss : g ∉ D^8) {x : G} (hx : x ∈ D) :
    C.energy k/2 ≤ 𝔼 z : N.Box,
      C.sep k N.window (N.w (z*N.e (x*g))) (N.w (z*N.e (x*1))) := by
  have l : x*g ∈ D^80 := mul_mem one (by decide) hx hg
  have r : x ∈ D^80 := CP.mem_higher one (by decide) hx
  have ep := C.positive one sym k
  have left := (N.basic C one sym p (by omega) growth N.window l).trans (tiny t ep.le)
  have right := (N.basic C one sym p (by omega) growth N.window r).trans (tiny t ep.le)
  have mid (z : N.Box) : C.sep k N.window (N.w z*(x*g)) (N.w z*x) = 2*C.energy k := by
    rw [← mul_assoc]
    exact C.outside one sym k _ _ _ miss (by rw [mul_assoc]; exact N.inside z l) (N.inside z r)
  have f (z : N.Box) :=
    C.flip k N.window (N.w z*(x*g)) (N.w (z*N.e (x*g)))
  have a := expect_le_expect (s := univ) (fun z _ => C.tri k N.window (N.w z*(x*g))
    (N.w (z*N.e (x*g))) (N.w (z*N.e x)) (N.w z*x))
  simp only [mid,f,expect_add_distrib,← mul_expect,expect_const univ_nonempty] at a
  rw [mul_one]
  linarith only [ep,left,right,a]

end BGT.NA.Net
