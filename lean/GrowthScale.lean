module
public import GrowthStatement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BGT.Balls
open Real
open scoped Pointwise

theorem log_five : log 5 ≤ 2 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  have t := pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1/2)) 4
  rw [← exp_nat_mul] at t
  norm_num at t
  linarith

theorem exp_quarter : 3 < exp (5/4) := by
  have t := pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1/4)) 5
  rw [← exp_nat_mul] at t
  norm_num at t
  linarith

/-- Symmetrization costs at most a factor of three. -/
theorem parameter {d : ℝ} (hd : 1/2 < d) :
    2 ≤ 2 * ⌊exp (5*d)⌋₊ + 1 ∧
    ((2 * ⌊exp (5*d)⌋₊ + 1 : ℕ):ℝ) ≤ exp (15*d/2) := by
  have e : 1 ≤ exp (5*d) := by
    exact (by linarith : 1 ≤ 5*d+1).trans (add_one_le_exp _)
  have f : 1 ≤ ⌊exp (5*d)⌋₊ := Nat.le_floor (by simpa using e)
  refine ⟨by omega,?_⟩
  push_cast
  have m : 3 ≤ exp (5*d/2) := exp_quarter.le.trans (exp_le_exp.mpr (by linarith))
  rw [show 15*d/2 = 5*d/2 + 5*d by ring,exp_add]
  exact le_trans (by linarith [Nat.floor_le (exp_pos (5*d)).le] :
    2 * (⌊exp (5*d)⌋₊:ℝ) + 1 ≤ 3 * exp (5*d))
    (mul_le_mul_of_nonneg_right m (exp_pos _).le)

/-- Bound the coset count without evaluating the large natural powers. -/
theorem few_cosets {k : ℕ} {d L : ℝ} (hd : 1/2 < d) (eq : exp (100000000*d) = L)
    (le : (k:ℝ) ≤ exp (15*d/2)) :
    (2:ℝ)^(k^10000000) < exp (L/2) := by
  have b : ((k^10000000 : ℕ):ℝ) ≤ exp (75000000*d) := by
    rw [Nat.cast_pow,show 75000000*d = (↑(10000000:ℕ):ℝ)*(15*d/2) by push_cast; ring,
      exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) le _
  have s : 2 < exp (25000000*d) :=
    lt_of_lt_of_le (by linarith : 2 < 25000000*d+1) (add_one_le_exp _)
  have t : 2 * ((k^10000000 : ℕ):ℝ) < L := by
    rw [← eq,show 100000000*d = 25000000*d+75000000*d by ring,exp_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_lt_mul_of_pos_right s (exp_pos _))
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_pow]
  have two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (Nat.cast_nonneg _) two)
  exact (lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr t

/-- Starting at the rounded square root, ceil(log R / 5) steps by factors
of five fit below R and suffice for the pigeonhole argument. -/
theorem scales {R : ℕ} (big : 16 ≤ R) {d : ℝ} (hd : 1/2 < d)
    (eq : 100000000*d = log (log R)) :
    ∃ n q : ℕ, 1 ≤ n ∧ 0 < q ∧ 5^q*n ≤ R ∧
      (R:ℝ)^d ≤ exp (5*d)^q ∧
      (2:ℕ)^((2*⌊exp (5*d)⌋₊+1)^10000000) < n := by
  let L := log R
  let n := ⌈exp (L/2)⌉₊
  let q := ⌈L/5⌉₊
  have r : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have rp : 0 < (R:ℝ) := zero_lt_one.trans r
  have lp : 0 < L := log_pos r
  have hl : exp (100000000*d) = L := by rw [eq]; exact exp_log lp
  have large : 30 ≤ L := by linarith [add_one_le_exp (100000000*d)]
  have nl : exp (L/2) ≤ (n:ℝ) := Nat.le_ceil _
  have qu : (q:ℝ) < L/5+1 := Nat.ceil_lt_add_one (by positivity)
  have ql : L/5 ≤ (q:ℝ) := Nat.le_ceil _
  have u : 1 ≤ exp (L/2) := by linarith [add_one_le_exp (L/2)]
  have np : 1 ≤ n := by exact_mod_cast u.trans nl
  have qp : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q:ℝ))
  refine ⟨n,q,np,qp,?_,?_,?_⟩
  · have a : (n:ℝ) ≤ exp (1 + L/2) := by
      rw [exp_add]
      have h := Nat.ceil_lt_add_one (exp_pos (L/2)).le
      change (n:ℝ) < _ at h
      exact le_trans (by linarith : (n:ℝ) ≤ 2*exp (L/2))
        (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le)
    have b : (5:ℝ)^q ≤ exp ((q:ℝ)*2) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp log_five) _
    have c := mul_le_mul b a (Nat.cast_nonneg _) (exp_pos _).le
    rw [← exp_add] at c
    have e : (5:ℝ)^q * n ≤ R := c.trans
      ((exp_le_exp.mpr (by linarith : (q:ℝ)*2+(1+L/2) ≤ L)).trans_eq (exp_log rp))
    exact_mod_cast e
  · rw [rpow_def_of_pos rp,← exp_nat_mul]
    apply exp_le_exp.mpr
    change L*d ≤ _
    linarith only [mul_le_mul_of_nonneg_right ql (by linarith : 0 ≤ d)]
  · have b := (few_cosets hd hl (parameter hd).2).trans_le nl
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact b

theorem pigeonhole {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    (one : (1:G) ∈ S) {K : ℝ} (pos : 0 ≤ K) {n q R : ℕ} (np : 1 ≤ n) (qp : 0 < q)
    (room : 5^q*n ≤ R) (bound : ((S^R).card:ℝ) ≤ K^q * S.card) :
    ∃ t ≥ n, ((S^(5*t)).card:ℝ) ≤ K * (S^t).card := by
  by_contra! h
  have step (i : ℕ) :
      K * (S^(5^i*n)).card < ((S^(5^(i+1)*n)).card:ℝ) := by
    rw [pow_succ' 5 i,mul_assoc]
    exact h _ (Nat.le_mul_of_pos_left _ (by positivity))
  have lower (i : ℕ) : K^i * S.card ≤ ((S^(5^i*n)).card:ℝ) := by
    induction i with
    | zero =>
      simp only [pow_zero,one_mul]
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      simpa using Finset.pow_subset_pow_right one np
    | succ i ih =>
      rw [pow_succ' K i,mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih pos).trans (step i).le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero qp.ne'
  have high := (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.pow_subset_pow_right one room))).trans bound
  rw [pow_succ' K i,mul_assoc] at high
  exact not_lt_of_ge (high.trans (mul_le_mul_of_nonneg_left (lower i) pos)) (step i)

end BGT.Balls
