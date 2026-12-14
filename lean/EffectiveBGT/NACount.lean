module
public import EffectiveBGT.NASpectrum
public import EffectiveBGT.NAPivot
public import EffectiveBGT.NARound

@[expose] public noncomputable section
/-! Detect a low-dimensional small-phase region from approximate
multiplicativity tested on just the sixteenth power. -/
namespace BGT.NA.Spectrum
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D U : Finset G} {ε a b : ℝ} {d n : ℕ}
    (S : NA.Spectrum D U ε)

theorem approx_expansion (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (sub : U ⊆ D) (ne : U.Nonempty) (hd : 0 < d) (pe : 0 ≤ ε) (pa : 0 ≤ a)
    (le : 70*((16*d:ℕ):ℝ)*(a+ε) ≤ 1/10) (sm : ε ≤ 1/5)
    (pb : 0 < b) (accuracy : (70*((16*d:ℕ):ℝ)+2)*ε ≤ b/5^(16*d))
    {row : Fin (16*d) → S.I} {col : Fin (16*d) → ↥(S.ball a)}
    (ind : Bound (fun x : ↥(S.ball a) => S.v x.val) row col b) :
    130^(16*d) * U.card ≤ 2*2^(10*d)*(73^(16*d)*(D^10).card) := by
  let c (x : G) (i : Fin (16*d)) := S.center (row i) x
  obtain ⟨X,hX,size,p⟩ := inexpensive hd ne c (fun _ _ => S.cap ..) (fun _ => S.avg _)
  obtain ⟨L,decode,stable⟩ := bound_inverse pb ind
  let P (x : G) := L (fun i => S.v x (row i))
  have card : 130^(16*d)*X.card ≤ 73^(16*d)*(D^10).card := by
    apply robust (fun x => L (c x)) P
    intro y hy e he
    obtain ⟨z,hz,sz,eq⟩ := S.pads one sym pe pa le col e he
    refine ⟨fun x => x*y⁻¹*z,fun _ _ _ _ h => mul_right_cancel (mul_right_cancel h),?_⟩
    intro x hx
    have h : x*y⁻¹ ∈ D^2 := by rw [sq]; exact mul_mem_mul (sub (hX hx)) (sym _ (sub (hX hy)))
    refine ⟨by rw [show (10:ℕ) = 2+8 by decide,pow_add]; exact mul_mem_mul h hz,?_⟩
    let u : Vec (16*d) := fun j => e j
    let v : Vec (16*d) := fun i => ∑ j, u j * S.v (col j).val (row i)
    let w : Vec (16*d) := fun i => S.v (x*y⁻¹*z) (row i)
    have hv : L v = u := decode u
    have good (i) : |(w-(c x-c y+v)) i| ≤ b/5^(16*d) := by
      have l := p x hx y hy i
      have r : |S.v (x*y⁻¹) (row i) - (c x i-c y i)| ≤ ε :=
        S.diff x (hX hx) y (hX hy) _ l
      have t : |S.v (x*y⁻¹) (row i) + S.v z (row i)| ≤ 3/2 := by
        rw [abs_le]
        constructor <;> linarith only [abs_le.mp (sz (row i)),abs_le.mp r,abs_le.mp l,sm]
      have g := S.add _ (pow_subset_pow_right one (by decide : 2 ≤ 8) h) _ hz _ t
      have f : |S.v z (row i)-v i| ≤ 70*((16*d:ℕ):ℝ)*ε := eq _
      apply le_trans _ accuracy
      change |S.v (x*y⁻¹*z) (row i) - (c x i-c y i+v i)| ≤ _
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp f,abs_le.mp g,abs_le.mp r]
    have close := stable _ good
    rw [map_sub,map_add,map_sub,hv] at close
    exact close
  apply (Nat.mul_le_mul_left _ size).trans
  rw [← mul_assoc,mul_comm (130^(16*d)),mul_assoc]
  exact Nat.mul_le_mul_left _ card

theorem control (one : (1:G) ∈ D) (sym : ∀ x ∈ D, x⁻¹ ∈ D)
    (sub : U ⊆ D) (ne : U.Nonempty) (hd : 0 < d) (pe : 0 ≤ ε) (pa : 0 ≤ a)
    (le : 70*((16*d:ℕ):ℝ)*(a+ε) ≤ 1/10) (sm : ε ≤ 1/5)
    (pb : 0 < b) (accuracy : (70*((16*d:ℕ):ℝ)+2)*ε ≤ b/5^(16*d))
    (growth : (D^10).card ≤ 2^d * U.card) :
    ∃ (r : ℕ) (_ : r ≤ 16*d) (row : Fin r → S.I),
      Near (fun x : ↥(S.ball a) => S.v x.val) row b := by
  rcases NA.pivot (fun x : ↥(S.ball a) => S.v x.val) (16*d) pb with ans|⟨row,col,h⟩
  · exact ans
  have l := S.approx_expansion one sym sub ne hd pe pa le sm pb accuracy h
  have f : 2*2^(10*d)*(73^(16*d)*(D^10).card) ≤
      (2^12 * 73^16)^d * U.card := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_self_pow₀ (by decide : 1 ≤ 2) hd.ne'))
      (Nat.mul_le_mul_left _ growth)).trans
    rw [_root_.mul_pow,pow_mul 73 16,pow_mul 2 10]
    rw [show (2:ℕ)^12=2*2^10*2 by decide,_root_.mul_pow,_root_.mul_pow]
    exact le_of_eq (by ring)
  have lt : (2^12 * 73^16)^d < (130:ℕ)^(16*d) := by
    rw [pow_mul 130]
    exact Nat.pow_lt_pow_left (by decide) hd.ne'
  exact (lt.not_ge (Nat.le_of_mul_le_mul_right (l.trans f) (card_pos.mpr ne))).elim

end BGT.NA.Spectrum
