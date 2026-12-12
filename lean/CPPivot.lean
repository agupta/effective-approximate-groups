module
public import CPPadding
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
/-! An elementary pivot argument. Either a square submatrix of a prescribed
size is nonsingular, or a smaller list of coordinates controls the sup norm. -/
noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators

variable {X I : Type} {n : ℕ}

def Independent (v : X → I → ℝ) (row : Fin n → I) (col : Fin n → X) :=
  ∀ c : Vec n, (∀ i, (∑ j, c j * v (col j) (row i)) = 0) → c = 0

def Controls (v : X → I → ℝ) (row : Fin n → I) :=
  ∀ x a, 0 ≤ a → (∀ i, |v x (row i)| ≤ a) → ∀ t, |v x t| ≤ 3^n * a

theorem inverse {v : X → I → ℝ} {row : Fin n → I} {col : Fin n → X}
    (h : Independent v row col) :
    ∃ L : Vec n →ₗ[ℝ] Vec n, ∀ e : Vec n,
      L (fun i => ∑ j, e j * v (col j) (row i)) = e := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v (col j) (row i)
  have eq (c : Vec n) : M.mulVecLin c = fun i => ∑ j, c j * v (col j) (row i) := by
    funext i
    change (∑ j, v (col j) (row i) * c j) = _
    exact sum_congr rfl fun j _ => mul_comm _ _
  have ker : M.mulVecLin.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    rw [eq] at hc
    exact h c (congrFun hc)
  obtain ⟨L,hl⟩ := M.mulVecLin.exists_leftInverse_of_injective ker
  exact ⟨L,fun c => by rw [← eq,← LinearMap.comp_apply,hl,LinearMap.id_apply]⟩

theorem pivot [Fintype I] (v : X → I → ℝ) (n : ℕ) :
    (∃ (r : ℕ) (_ : r < n) (row : Fin r → I), Controls v row) ∨
    (∃ (row : Fin n → I) (col : Fin n → X), Independent v row col) := by
  induction n generalizing v with
  | zero => exact Or.inr ⟨Fin.elim0,Fin.elim0,fun _ _ => Subsingleton.elim ..⟩
  | succ n ih =>
    by_cases zero : ∀ x i, v x i = 0
    · exact Or.inl ⟨0,Nat.succ_pos _,Fin.elim0,fun x a ha _ t => by simpa [zero] using ha⟩
    push Not at zero
    obtain ⟨p,i,h⟩ := zero
    obtain ⟨q,_,large⟩ := exists_max_image univ (fun j => |v p j|) ⟨i,mem_univ i⟩
    have pos : 0 < |v p q| := (abs_pos.mpr h).trans_le (large i (mem_univ i))
    have nz := abs_pos.mp pos
    let w (x : X) (j : I) := v x j - (v x q / v p q) * v p j
    rcases ih w with ⟨r,lt,row,hc⟩|⟨row,col,hi⟩
    · left
      refine ⟨r+1,Nat.succ_lt_succ lt,Fin.cons q row,?_⟩
      intro x a ha b t
      have small (j : I) : |v x q / v p q * v p j| ≤ a := by
        rw [abs_mul,abs_div]
        apply (mul_le_mul_of_nonneg_left (large j (mem_univ j)) (by positivity)).trans
        rw [div_mul_cancel₀ _ pos.ne']
        exact b 0
      have c : |w x t| ≤ 3^r*(a+a) :=
        hc x _ (by positivity) (fun j => (abs_sub ..).trans
          (add_le_add (by simpa using b j.succ) (small _))) _
      rw [show v x t = w x t + v x q / v p q * v p t from (sub_add_cancel ..).symm,pow_succ]
      exact (abs_add_le ..).trans ((add_le_add c (small t)).trans (by
        nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := r)]))
    right
    refine ⟨Fin.cons q row,Fin.cons p col,?_⟩
    intro c hc
    have a := hc 0
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at a
    have d : (fun j : Fin n => c j.succ) = 0 := by
      apply hi
      intro j
      have b := hc j.succ
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at b
      have id (i : Fin n) : c i.succ * w (col i) (row j) =
          c i.succ * v (col i) (row j) -
            c i.succ * v (col i) q * (v p (row j) / v p q) := by unfold w; ring
      simp_rw [id]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,eq_neg_of_add_eq_zero_right a,
        eq_neg_of_add_eq_zero_right b]
      field_simp
      ring
    funext j
    cases j using Fin.cases with
    | zero =>
      have e (i : Fin n) : c i.succ = 0 := congrFun d i
      simp only [e,zero_mul,sum_const_zero,add_zero] at a
      exact (mul_eq_zero.mp a).resolve_right nz
    | succ i => exact congrFun d i

end BGT.CP
