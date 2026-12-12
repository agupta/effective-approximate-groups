module
public import NACount
public import Mathlib.Combinatorics.Additive.RuzsaCovering

@[expose] public section
/-! Finding a low-growth radius while allowing an arbitrarily small
outer scale. The fine structure of the phase maps only enters the
relative cardinality loss. -/
noncomputable section
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U X : Finset G}
  {ε a b t : ℝ} {n r q : ℕ}

theorem scale_choice {α : Type} (f : α → ℕ) (g : α → α) (K : ℕ)
    (x : α) (p : 0 < K) (hn : 0 < n) (le : f (g^[n] x) ≤ K^n*f x) :
    ∃ i < n, f (g (g^[i] x)) ≤ K*f (g^[i] x) := by
  by_contra! h
  have cmp (i : ℕ) (hi : i < n) : K^(i+1)*f x < f (g^[i+1] x) := by
    induction i with
    | zero => simpa using h 0 hn
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact lt_trans (Nat.mul_lt_mul_of_pos_left (ih (by omega)) p) (h _ hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact le.not_gt (cmp j (by omega))

theorem ten_scale (f : ℝ → ℕ) (K : ℕ) (p : 0 < K) (hn : 0 < n) (pt : 0 < t)
    (le : f (10^n*t) ≤ K^n*f t) :
    ∃ u : ℝ, t ≤ u ∧ u ≤ 10^n*t ∧ f (10*u) ≤ K*f u := by
  let g (x : ℝ) := 10*x
  have eq (i : ℕ) : g^[i] t = 10^i*t := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_assoc]
  obtain ⟨i,hi,h⟩ := scale_choice f g K t p hn (by rwa [eq])
  refine ⟨_,?_,?_,h⟩
  · rw [eq]
    exact le_mul_of_one_le_left pt.le (one_le_pow₀ (by norm_num))
  rw [eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) pt.le

omit [DecidableEq G] in
theorem fiber_bound {α : Type} [Fintype α] (B : Finset G) (ne : X.Nonempty)
    (c : G → α) (h : ∀ x ∈ X, ∀ y ∈ X, c x = c y → x*y⁻¹ ∈ B) :
    X.card ≤ Fintype.card α * B.card := by
  obtain ⟨Y,sub,l,e⟩ := Spectral.large_fiber X ne c
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le l))
  apply l.trans
  apply Nat.mul_le_mul_left
  exact card_le_card_of_injOn (fun x => x*y⁻¹)
    (fun x hx => h _ (sub hx) _ (sub hy) (e x hx y hy)) (fun _ _ _ _ q => mul_right_cancel q)

namespace Spectrum
variable (S : Spectrum D U ε)

theorem diff_ball (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D) (sub : U ⊆ D)
    (ne : U.Nonempty) (hq : 0 < q)
    (sm : (q:ℝ)⁻¹ ≤ 1) (le : (q:ℝ)⁻¹+ε ≤ t) :
    U.card ≤ (8*q+1)^(Fintype.card S.I) * (S.ball t).card := by
  have cap (i : S.I) (x : G) : |S.center i x| ≤ ((4:ℕ):ℝ) := by simpa using S.cap i x
  let c (x : G) (i : S.I) := Spectral.bin 4 q _ (cap i x)
  have f {x y : G} (hx : x ∈ U) (hy : y ∈ U) (e : c x = c y) : S.close (x*y⁻¹) t := by
    intro i
    have d := Spectral.bin_dist hq (hx := cap i x) (hy := cap i y) (congrFun e i)
    have h := S.diff x hx y hy i (d.trans sm)
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans (by linarith)
  have h := fiber_bound (S.ball t) ne c (by
    intro x hx y hy e
    have d : x*y⁻¹ ∈ D^2 := by rw [sq]; exact mul_mem_mul (sub hx) (sym _ (sub hy))
    exact S.mem_ball.mpr ⟨pow_subset_pow_right one (by decide : 2 ≤ 8) d,f hx hy e,
      by rw [mul_inv_rev,inv_inv]; exact f hy hx e.symm⟩)
  rwa [Fintype.card_fun,Fintype.card_fin] at h

theorem comparison (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D) (pa : 0 < a) (sm : a+a ≤ 1/10)
    (hq : 0 < q) (hb : b = a/q) (pb : 0 ≤ b)
    (row : Fin r → S.I) (h : Near (fun x : ↥(S.ball a) => S.v x.val) row b)
    (le : 3^r*(b+2*b)+ε ≤ t) (small : t ≤ 1/10) :
    (S.ball a).card ≤ (2*q+1)^r * (S.ball t).card := by
  let V := S.ball a
  let g (x : G) (j : Fin r) : ℝ := if x ∈ V then S.v x (row j)/a else 0
  have cap (x : G) (j) : |g x j| ≤ ((1:ℕ):ℝ) := by
    unfold g
    split
    next hx =>
      rw [abs_div,abs_of_pos pa,Nat.cast_one,div_le_iff₀ pa,one_mul]
      exact (S.mem_ball.mp hx).2.1 _
    norm_num
  let c (x : G) (j : Fin r) := Spectral.bin 1 q _ (cap x j)
  have f {x y : G} (hx : x ∈ V) (hy : y ∈ V) (e : c x = c y) : S.close (x*y⁻¹) t := by
    have s (j : Fin r) : |S.v x (row j)-S.v y (row j)| ≤ b := by
      have u := Spectral.bin_dist hq (hx := cap x j) (hy := cap y j) (congrFun e j)
      unfold g at u
      rw [if_pos hx,if_pos hy,← sub_div,abs_div,abs_of_pos pa,div_le_iff₀ pa] at u
      rw [hb,div_eq_inv_mul]
      exact u
    intro i
    obtain ⟨mx,cx,_⟩ := S.mem_ball.mp hx
    obtain ⟨my,cy,_⟩ := S.mem_ball.mp hy
    have d := S.sub x mx y my i ((abs_sub ..).trans ((add_le_add (cx i) (cy i)).trans
      (by linarith)))
    have u : |S.v x i-S.v y i| ≤ 3^r*(b+2*b) := h ⟨x,hx⟩ ⟨y,hy⟩ _ pb s i
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans d)).trans (by linarith)
  have h := fiber_bound (S.ball t) (show V.Nonempty from ⟨1,S.one_ball one pa.le⟩) c (by
    intro x hx y hy e
    have m : x*y⁻¹ ∈ D^16 := by
      rw [show (16:ℕ) = 8+8 by decide,pow_add]
      exact mul_mem_mul (S.mem_ball.mp hx).1 (CP.power_sym sym (S.mem_ball.mp hy).1)
    exact S.mem_ball.mpr ⟨S.detect _ m (fun i => (f hx hy e i).trans small),f hx hy e,
      by rw [mul_inv_rev,inv_inv]; exact f hy hx e.symm⟩)
  simpa only [Fintype.card_fun,Fintype.card_fin,mul_one] using h

end Spectrum
end BGT.NA
