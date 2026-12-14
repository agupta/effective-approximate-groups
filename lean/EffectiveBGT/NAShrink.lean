module
public import EffectiveBGT.NAScale
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import EffectiveBGT.NABalls
public import EffectiveBGT.NACount

@[expose] public noncomputable section
/-! An approximate group, still large, whose prescribed power
lies in the original bounded product set. -/
namespace BGT.NA
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U X : Finset G}
  {ε a b t : ℝ} {d n m k : ℕ}

theorem square_cover (one : (1:G) ∈ X) (sym : ∀ x ∈ X, x⁻¹ ∈ X)
    (le : (X^5).card ≤ k * X.card) :
    ∃ Z : Finset G, Z ⊆ (X^2)^3 ∧ (Z.card:ℝ) ≤ k ∧ (X^2)^2 ⊆ Z*(X^2) := by
  obtain ⟨Z,hz,sz,cov⟩ := ruzsa_covering_mul (A := X^4) (B := X) (K := ↑k)
    ⟨_,one⟩ (by rw [← pow_succ]; exact_mod_cast le)
  have f : X / X ⊆ X^2 := by
    intro z h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp h
    rw [sq,div_eq_mul_inv]
    exact mul_mem_mul hx (sym _ hy)
  refine ⟨Z,?_,sz,?_⟩
  · rw [← pow_mul]
    exact hz.trans (pow_subset_pow_right one (by decide))
  rw [← pow_mul]
  exact cov.trans (mul_subset_mul (Finset.Subset.refl Z) f)

namespace Spectrum
variable (S : Spectrum D U ε)

theorem power_ball (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (pe : 0 ≤ ε) (pa : 0 ≤ a) (le : (m:ℝ)*(a+ε) ≤ 1/10) :
    (S.ball a)^m ⊆ S.ball (m*(a+ε)) := by
  induction m with
  | zero => simp [one_ball S one]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at le ⊢
    rw [pow_succ,← add_assoc]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    exact S.combine sym pe (ih (by linarith) hy) hz (by linarith)

theorem radius (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (sub : U ⊆ D) (ne : U.Nonempty) (hd : 0 < d) (s : Scale (16*d) m ε a b t)
    (growth : (D^10).card ≤ 2^d * U.card) :
    ∃ u : ℝ, t ≤ u ∧ u ≤ a ∧ (S.ball (10*u)).card ≤ coverK (16*d)*(S.ball u).card := by
  obtain ⟨r,l,row,h⟩ := S.control one sym sub ne hd s.pe s.pos.le s.cube s.sm s.pb s.acc growth
  have hn : 0 < 16*d := by positivity
  have ta : t ≤ a := (le_mul_of_one_le_left s.pt.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n := 16*d))).trans_eq s.ultra
  have c := S.comparison one sym s.pos s.le (resolution_pos _) s.eq s.pb.le row h
    ((add_le_add_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) l)
      (by linarith [s.pb] : 0 ≤ b+2*b)) ε).trans s.cmp) (by linarith [s.le,s.pos])
  rw [← s.ultra] at c ⊢
  apply ten_scale (fun u => (S.ball u).card) _ (coverK_pos _) hn s.pt
  exact c.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (powers_bound hn) _).trans
    (Nat.pow_le_pow_right (coverK_pos _) l)))

theorem shrink (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (sub : U ⊆ D) (ne : U.Nonempty) (hd : 0 < d)
    (growth : (D^10).card ≤ 2^d * U.card) (pe : 0 ≤ ε)
    (le : ε ≤ 1/(precision (16*d) (2*m):ℝ)) :
    ∃ W : Finset G, (1:G) ∈ W ∧ (∀ x ∈ W, x⁻¹ ∈ W) ∧ W^m ⊆ D^8 ∧
      U.card ≤ price (16*d) (2*m) (Fintype.card S.I) * W.card ∧
      ∃ Z : Finset G, Z ⊆ W^3 ∧ (Z.card:ℝ) ≤ coverK (16*d) ∧ W^2 ⊆ Z*W := by
  obtain ⟨a,b,t,s⟩ := scale _ _ pe le
  obtain ⟨u,tu,ua,c⟩ := S.radius one sym sub ne hd s growth
  have pu := s.pt.le.trans tu
  have h := (mul_le_mul_of_nonneg_left (add_le_add_left ua ε)
    (by positivity : 0 ≤ ((2*m:ℕ):ℝ)+5)).trans s.horizon
  have y := S.one_ball one pu
  have z : ∀ x ∈ S.ball u, x⁻¹ ∈ S.ball u := fun _ hx => S.inv_ball sym hx
  refine ⟨(S.ball u)^2,one_mem_pow y,fun _ hx => CP.power_sym z hx,?_,?_,square_cover y z ?_⟩
  · rw [← pow_mul]
    exact (S.power_ball one sym pe pu (by nlinarith)).trans (filter_subset ..)
  · have pq : 0 < 10*fine (16*d) (2*m) := Nat.mul_pos (by decide) (fine_pos ..)
    have sm : ((10*fine (16*d) (2*m):ℕ):ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pq)
    exact (S.diff_ball one sym sub ne pq sm (s.fineErr.trans tu)).trans
      (Nat.mul_le_mul_left _ (card_le_card (fun _ hx => CP.mem_higher y (by decide) hx)))
  have eu : ε ≤ u := (le_add_of_nonneg_left (by positivity)).trans (s.fineErr.trans tu)
  have p := S.power_ball (m := 5) one sym pe pu (by
    norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) (2*m)])
  exact (card_le_card (p.trans (S.mono (by push_cast; linarith)))).trans c

end Spectrum
end BGT.NA
