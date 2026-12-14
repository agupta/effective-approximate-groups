module
public import EffectiveBGT.CPCore
public import Mathlib.Combinatorics.Additive.RuzsaCovering

@[expose] public noncomputable section
/-! A set of comparable size whose quotient set lies in the progression
also gives a cover with explicit centres. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U X P : Finset G} {r n M k D : ℕ}

theorem cover_of_cluster (one : (1:G) ∈ A) (sub : X ⊆ A^4)
    (size : A.card ≤ D * X.card) (inside : X / X ⊆ P) (growth : (A^5).card ≤ k^4*A.card) :
    P.Nonempty ∧ A.card ≤ D * P.card ∧ ∃ T ⊆ A, T.card ≤ k^4 * D ∧ A ⊆ T * P := by
  have pos := (card_pos.mpr (show A.Nonempty from ⟨_,one⟩)).trans_le size
  have ne := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  let y := ne.choose
  have hy : y ∈ X := ne.choose_spec
  have sz : X.card ≤ P.card := card_le_card_of_injOn (fun x => x/y)
    (fun _ hx => inside (div_mem_div hx hy)) (fun _ _ _ _ h => div_left_injective h)
  have bd : (A*X).card ≤ k^4 * D * X.card := by
    apply (card_le_card (mul_subset_mul (Finset.Subset.refl A) sub)).trans
    rw [← pow_succ',mul_assoc]
    exact growth.trans (Nat.mul_le_mul_left _ size)
  obtain ⟨T,ht,t,cov⟩ := ruzsa_covering_mul (A := A) (B := X) (K := ↑(k^4*D))
    ne (by exact_mod_cast bd)
  exact ⟨card_pos.mp ((card_pos.mpr ne).trans_le sz),size.trans (Nat.mul_le_mul_left _ sz),
    T,ht,by exact_mod_cast t,cov.trans (mul_subset_mul (Finset.Subset.refl T) inside)⟩

namespace Spectrum
variable (S : Spectrum A U)

theorem cluster (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A) (pM : 0 < M)
    (sm : 1/(M:ℝ)+1/M ≤ 1/10) (row : Fin r → S.I) (le : r ≤ n)
    (control : Controls (fun x : ↥(S.core (1/M)) => S.phase x.val) row) :
    ∃ (P X : Finset G) (s : ℕ), P ⊆ A^4 ∧ X ⊆ A^4 ∧ X / X ⊆ P ∧
      (S.core (1/((2*M:ℕ):ℝ))).card ≤ binCount n M * X.card ∧ s ≤ 10*n ∧
      CosetNormal (Global.total G) P s 1 1 := by
  obtain ⟨P,s,hP,rk,norm,h⟩ := S.short_box one inv pM sm row le control
  let V := S.core (1/((2*M:ℕ):ℝ))
  have ne : V.Nonempty := ⟨_,S.core_one one (by positivity)⟩
  have b (x : G) (j : Fin r) : |S.phase x (row j)| ≤ ((4:ℕ):ℝ) :=
    (Complex.abs_arg_le_pi _).trans (by simpa using Real.pi_le_four)
  let color (x : G) (j : Fin r) := Spectral.bin 4 (bins n M) _ (b x j)
  obtain ⟨X,hX,size,same⟩ := Spectral.large_fiber V ne color
  refine ⟨P,X,s,hP.trans (filter_subset ..),hX.trans (filter_subset ..),?_,?_,rk,norm⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp hz
    rw [div_eq_mul_inv]
    have p : 0 < (M:ℝ) := by positivity
    have eq : 1/((2*M:ℕ):ℝ)+1/((2*M:ℕ):ℝ) = 1/M := by push_cast; field_simp; ring
    have small : 1/((2*M:ℕ):ℝ)+1/((2*M:ℕ):ℝ) ≤ 1/10 := by
      rw [eq]; linarith
    obtain ⟨m,e⟩ := S.core_inv inv small (hX hy)
    obtain ⟨u,v,c⟩ := S.core_mul small (hX hx) m
    rw [eq] at v
    apply h _ (S.mem_core.mpr ⟨u,v⟩)
    intro j
    rw [c,e,Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,one_div]
    have pos : 0 < bins n M := Nat.mul_pos
      (show 0 < gain n M by unfold gain; positivity) (Flat.denom_pos n)
    exact Spectral.bin_dist pos (hx := b x j) (hy := b y j) (congrFun (same x hx y hy) j)
  apply size.trans
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) le)

end Spectrum
end BGT.CP
