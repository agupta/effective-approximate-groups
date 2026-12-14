module
public import EffectiveBGT.CPFourier

@[expose] public noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [CommGroup G] [DecidableEq G] {A : Finset G} {k : ℕ}

theorem square_inv (inv : ∀ a ∈ A, a⁻¹ ∈ A) {x : G} (hx : x ∈ A^2) : x⁻¹ ∈ A^2 := by
  rw [sq] at hx ⊢
  obtain ⟨a,ma,b,mb,rfl⟩ := Finset.mem_mul.mp hx
  rw [mul_inv_rev]
  exact mul_mem_mul (inv _ mb) (inv _ ma)

theorem no_overlap (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    {v : G} (miss : v ∉ A^4) (x : G) : overlap A (x*v) + overlap A x ≤ 1 := by
  have : Nonempty ↥A := ⟨⟨1,one⟩⟩
  rw [overlap,overlap,← expect_add_distrib]
  apply expect_le univ_nonempty
  intro a _
  unfold hit
  split_ifs with h g
  · exfalso
    apply miss
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact Finset.mem_mul.mpr ⟨_,h,_,square_inv inv g,by rw [mul_comm x v]; group⟩
  all_goals norm_num

theorem tail_product {x : ℝ} (nx : 0 ≤ x) (bx : x ≤ 1/2) (k : ℕ) :
    (x^blocks k)^2 ≤ (1/2)^blocks k * x := by
  rw [sq]
  exact mul_le_mul (pow_le_pow_left₀ nx bx _) (pow_le_of_le_one nx
    (by linarith) (blocks_pos k).ne') (by positivity) (by positivity)

theorem energy_point (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    {v : G} (miss : v ∉ A^4) (x : G) (k : ℕ) :
    let f := signal k A
    f x ^ 2 ≤ 2*(f (x*v) - f (x*1))^2 +
      2*(1/2)^blocks k*(overlap A (x*v) + overlap A x) := by
  dsimp only [signal]
  rw [mul_one]
  have z (x : G) := overlap_nn A x
  have b (x : G) : 0 ≤ (1/2:ℝ)^blocks k*overlap A x := mul_nonneg (by positivity) (z x)
  rcases le_or_gt (overlap A x) (1/2) with le|gt
  · linarith [tail_product (z x) le k,b (x*v),b x,
      sq_nonneg (overlap A (x*v)^blocks k - overlap A x ^ blocks k)]
  have l : overlap A (x*v) ≤ 1/2 := by linarith [no_overlap one inv miss x]
  linarith [tail_product (z (x*v)) l k, b x,
    sq_nonneg (2*overlap A (x*v)^blocks k - overlap A x ^ blocks k)]

variable [Fintype G]

theorem supported (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) {v : G}
    (small : separation (signal k A) v 1 ≤ energy (signal k A)/10) :
    v ∈ A^4 := by
  by_contra miss
  have l := sum_le_sum (s := univ) (fun x _ => energy_point one inv miss x k)
  have shift : (∑ x, overlap A (x*v)) = ∑ x, overlap A x :=
    Equiv.sum_comp (Equiv.mulRight v) (overlap A)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,shift,overlap_mass one] at l
  have u : (1/2:ℝ)^(blocks k) * (A^2).card ≤ (1/1000000000) * A.card := by
    have d : ((A^2).card:ℝ) ≤ k*(A.card:ℝ) := by exact_mod_cast dbl
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (blocks_bound k) (by positivity))
  change energy (signal k A) ≤ 2 * separation (signal k A) v 1 + _ at l
  linarith [mass_lower inv k,
    Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (show A.Nonempty from ⟨_,one⟩))]

/-- A relative Croot–Sisask lemma selecting the spectrum of a large subset
of the original set and obtaining actual fourfold containment. -/
theorem fourfold (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (dbl : (A^2).card ≤ k*A.card) :
    ∃ U ⊆ A, U.Nonempty ∧ A.card ≤ shrink k * U.card ∧
      ∀ v : G, (∀ χ, scatter U χ ≤ 1/1000 → ‖ev χ v - 1‖ ≤ 1/10) → v ∈ A^4 := by
  obtain ⟨U,sub,big,per⟩ := translated one inv dbl
  have pos : 0 < A.card := card_pos.mpr ⟨1,one⟩
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le big))
  exact ⟨U,sub,ne,big,fun v near => supported one inv dbl (near_spectrum ne _ per near)⟩

end BGT.CP
