module
public import EffectiveBGT.CPPivot

@[expose] public noncomputable section
/-! Quantitative elimination with a complete pivot at each step.
The sum of absolute coefficients is the convenient inverse bound. -/
namespace BGT.NA
open Classical Finset CP
open scoped BigOperators

variable {X I : Type} {n : ℕ} {b : ℝ}

def Bound (v : X → I → ℝ) (row : Fin n → I) (col : Fin n → X) (b : ℝ) :=
  ∀ (c : Vec n) (a : ℝ), 0 ≤ a →
    (∀ i, |∑ j, c j * v (col j) (row i)| ≤ a) →
    b * (∑ j, |c j|) ≤ 5^n * a

def Near (v : X → I → ℝ) (row : Fin n → I) (b : ℝ) :=
  ∀ x y a, 0 ≤ a → (∀ i, |v x (row i) - v y (row i)| ≤ a) →
    ∀ t, |v x t - v y t| ≤ 3^n * (a+2*b)

theorem bound_inverse {v : X → I → ℝ} {row : Fin n → I} {col : Fin n → X}
    (p : 0 < b) (h : Bound v row col b) :
    ∃ L : Vec n →ₗ[ℝ] Vec n, (∀ e : Vec n,
      L (fun i => ∑ j, e j * v (col j) (row i)) = e) ∧
      ∀ a : Vec n, (∀ i, |a i| ≤ b/5^n) → ∀ i, |L a i| ≤ 1 := by
  have ind : Independent v row col := by
    intro c e
    have le := h c 0 le_rfl (fun i => by rw [e,abs_zero])
    rw [mul_zero] at le
    funext j
    apply abs_nonpos_iff.mp
    apply le_of_mul_le_mul_left _ p
    rw [mul_zero]
    exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |c i|)
      (fun _ _ => abs_nonneg _) (mem_univ j)) p.le).trans le
  obtain ⟨L,decode⟩ := CP.inverse ind
  have onto : Function.Surjective L := fun e => ⟨_,decode e⟩
  have inj := LinearMap.injective_iff_surjective.mpr onto
  refine ⟨L,decode,?_⟩
  intro a ha i
  have eq := inj (decode (L a))
  have l := h (L a) _ (by positivity : 0 ≤ b/5^n) (fun i => by rw [congrFun eq i]; exact ha i)
  rw [mul_div_cancel₀ _ (by positivity)] at l
  apply le_of_mul_le_mul_left _ p
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |L a j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)) p.le).trans l

theorem pivot [Fintype I] [Fintype X] (v : X → I → ℝ) (n : ℕ) (pb : 0 < b) :
    (∃ (r : ℕ) (_ : r ≤ n) (row : Fin r → I), Near v row b) ∨
    (∃ (row : Fin n → I) (col : Fin n → X), Bound v row col b) := by
  induction n generalizing v with
  | zero =>
    exact Or.inr ⟨Fin.elim0,Fin.elim0,fun c a ha _ => by simpa using ha⟩
  | succ n ih =>
    by_cases zero : ∀ x i, |v x i| ≤ b
    · left
      refine ⟨0,Nat.zero_le _,Fin.elim0,?_⟩
      intro x y a ha _ j
      exact (abs_sub ..).trans (by rw [pow_zero,one_mul]; linarith [zero x j,zero y j])
    push Not at zero
    obtain ⟨x,i,h⟩ := zero
    obtain ⟨⟨p,q⟩,_,big⟩ := exists_max_image univ
      (fun z : X × I => |v z.1 z.2|) ⟨(x,i),mem_univ _⟩
    have mx (y : X) (j : I) : |v y j| ≤ |v p q| := big (y,j) (mem_univ _)
    have m := h.trans_le (mx x i)
    have pos := pb.trans m
    let ratio (t : I) := v p t / v p q
    have small (t : I) : |ratio t| ≤ 1 := by
      rw [show ratio t = _ / _ from rfl,abs_div,div_le_iff₀ pos,one_mul]
      exact mx p t
    let w (y : X) (t : I) := v y t - v y q * ratio t
    rcases ih w with ⟨r,lt,row,hc⟩|⟨row,col,hi⟩
    · left
      refine ⟨r+1,Nat.succ_le_succ lt,Fin.cons q row,?_⟩
      intro u y a ha f t
      have l (j : I) : |(v u q-v y q)*ratio j| ≤ a := by
        rw [abs_mul]
        exact (mul_le_mul (show |v u q-v y q| ≤ a from f 0) (small j)
          (abs_nonneg _) ha).trans_eq (mul_one _)
      have e (i) : w u i-w y i = (v u i-v y i)-(v u q-v y q)*ratio i := by unfold w; ring
      have d := hc u y (a+a) (by positivity) (fun j => by
        rw [e]
        exact (abs_sub ..).trans (add_le_add (by simpa using f j.succ) (l _))) t
      have z := abs_add_le (w u t-w y t) ((v u q-v y q)*ratio t)
      rw [e,sub_add_cancel] at z
      rw [e] at d
      apply z.trans ((add_le_add d (l t)).trans _)
      rw [pow_succ]
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := r)]
    right
    refine ⟨Fin.cons q row,Fin.cons p col,?_⟩
    intro c a ha f
    have top := f 0
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at top
    have rest : b*(∑ i : Fin n, |c i.succ|) ≤ 5^n*(a+a) := by
      apply hi _ _ (by positivity)
      intro i
      have bot := f i.succ
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at bot
      have eq : v p q * ratio (row i) = v p (row i) :=
        mul_div_cancel₀ _ (abs_pos.mp pos)
      have e : (∑ j : Fin n, c j.succ * w (col j) (row i)) =
          (c 0 * v p (row i) + ∑ j : Fin n, c j.succ * v (col j) (row i)) -
          (c 0 * v p q + ∑ j : Fin n, c j.succ * v (col j) q) * ratio (row i) := by
        simp only [w,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
        rw [add_mul,mul_assoc (c 0) (v p q),eq]
        ring
      rw [e]
      apply (abs_sub ..).trans (add_le_add bot _)
      rw [abs_mul]
      exact (mul_le_mul top (small _) (abs_nonneg _) ha).trans_eq (mul_one _)
    have head : b*|c 0| ≤ a + b*(∑ i : Fin n, |c i.succ|) := by
      have l := abs_sub (c 0 * v p q + ∑ j : Fin n, c j.succ * v (col j) q)
        (∑ j : Fin n, c j.succ * v (col j) q)
      rw [add_sub_cancel_right,abs_mul] at l
      have t : |∑ j : Fin n, c j.succ * v (col j) q| ≤
          (∑ i : Fin n, |c i.succ|)*|v p q| := by
        rw [sum_mul]
        exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mx _ _) (abs_nonneg _))
      have z := l.trans (add_le_add top t)
      apply le_of_mul_le_mul_left _ pos
      linarith only [mul_le_mul_of_nonneg_left z pb.le,mul_le_mul_of_nonneg_left m.le ha]
    rw [Fin.sum_univ_succ,pow_succ]
    nlinarith only [rest,head,
      le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := n))]

end BGT.NA
