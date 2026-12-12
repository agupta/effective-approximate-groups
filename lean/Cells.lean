module
public import Bounds

@[expose] public section
noncomputable section
namespace BGT.Spectral
open Matrix Finset Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cellCount (H D : ℕ) :=
  let l := H*D^2
  (2*H*(D*l)+1)^(l*l)

def retained {J : Matrix ι ι ℝ} (h : J.IsHermitian) (D : ℕ) :=
  univ.filter (fun i => (D:ℝ)⁻¹ < |h.eigenvalues i|)

theorem retained_card {J : Matrix ι ι ℝ} (h : J.IsHermitian)
    {H D : ℕ} (bound : mass J ≤ (H:ℝ)) (hd : 0 < D) :
    (retained h D).card ≤ H*D^2 := by
  let S := retained h D
  have b : (S.card:ℝ) * ((D:ℝ)⁻¹)^2 ≤ H := by
    calc
      _ = ∑ _ ∈ S, ((D:ℝ)⁻¹)^2 := by simp
      _ ≤ ∑ i ∈ S, h.eigenvalues i ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs (h.eigenvalues i)]
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.le _
      _ ≤ ∑ i, h.eigenvalues i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := (spectral_mass h).le.trans bound
  field_simp at b
  rw [mul_comm H]
  exact_mod_cast b

omit [DecidableEq ι] in
theorem entry_bound {M : Matrix ι ι ℝ} {H : ℕ} (hh : 0 < H)
    (bound : mass M ≤ (H:ℝ)) (i j : ι) : |M i j| ≤ H := by
  have b : M i j ^ 2 ≤ H := by
    refine le_trans (single_le_sum (f := fun k => M i k ^ 2) (by intros; positivity)
      (mem_univ j)) ?_
    exact (single_le_sum (f := fun k => ∑ l, M k l ^ 2) (by intros; positivity)
      (mem_univ i)).trans bound
  have one : (1:ℝ) ≤ H := by exact_mod_cast hh
  exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)

def bin (H m : ℕ) (x : ℝ) (hx : |x| ≤ H) : Fin (2*H*m+1) :=
  ⟨⌊(x+H)*m⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (by positivity)))⟩

theorem bin_dist {H m : ℕ} (hm : 0 < m) {x y : ℝ} {hx : |x| ≤ H} {hy : |y| ≤ H}
    (eq : bin H m x hx = bin H m y hy) : |x-y| ≤ (m:ℝ)⁻¹ := by
  have e : ⌊(x+H)*m⌋₊ = ⌊(y+H)*m⌋₊ := congrArg Fin.val eq
  have p := Nat.floor_le (mul_nonneg (show 0 ≤ x+H by linarith [(abs_le.mp hx).1])
    (Nat.cast_nonneg m))
  have q := Nat.floor_le (mul_nonneg (show 0 ≤ y+H by linarith [(abs_le.mp hy).1])
    (Nat.cast_nonneg m))
  have a := Nat.lt_floor_add_one ((x+H)*m)
  have b := Nat.lt_floor_add_one ((y+H)*m)
  rw [e] at p a
  rw [← one_div,le_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    ← abs_mul,abs_le]
  constructor <;> linarith

theorem compressed_dist {J M N : Matrix ι ι ℝ} (h : J.IsHermitian)
    {H D : ℕ} (hh : 0 < H) (hd : 0 < D) (bound : mass J ≤ (H:ℝ))
    (close : ∀ i ∈ retained h D, ∀ j ∈ retained h D,
      |change h.eigenvectorUnitary M i j - change h.eigenvectorUnitary N i j| ≤
        ((D:ℝ)*(H*D^2:ℕ))⁻¹) :
    let P := projection h (D:ℝ)⁻¹
    OpSq (P*M*P - P*N*P) (((D:ℝ)⁻¹)^2) := by
  let S := retained h D
  let l := H*D^2
  let U := h.eigenvectorUnitary
  let T := cut h.eigenvalues (D:ℝ)⁻¹
  let B := T*change U M*T - T*change U N*T
  have point (i j : ι) : B i j ^ 2 ≤
      if i ∈ S then if j ∈ S then (((D:ℝ)*l)⁻¹)^2 else 0 else 0 := by
    simp only [B,T,cut,Matrix.sub_apply,mul_diagonal,diagonal_mul]
    by_cases hi : i ∈ S
    · have a := (mem_filter.mp hi).2
      by_cases hj : j ∈ S
      · have b := (mem_filter.mp hj).2
        simp only [a,b,hi,hj,if_true,one_mul,mul_one]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (close i hi j hj) _
      have b : ¬ (D:ℝ)⁻¹ < |h.eigenvalues j| := fun z => hj (mem_filter.mpr ⟨mem_univ _,z⟩)
      simp [hi,hj,b]
    have a : ¬ (D:ℝ)⁻¹ < |h.eigenvalues i| := fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)
    simp [hi,a]
  dsimp only
  apply op_of_mass
  rw [← mass_change U]
  simp only [projection,change_sub,change_mul,U,change_back]
  change mass B ≤ _
  calc
    _ ≤ _ := sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => point i j))
    _ = (S.card:ℝ)*((S.card:ℝ)*(((D:ℝ)*l)⁻¹)^2) := by
      simp only [sum_ite_irrel,sum_const_zero]
      simp only [← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ (l:ℝ)*(l*(((D:ℝ)*l)⁻¹)^2) := by
      have sl : S.card ≤ l := retained_card h bound hd
      gcongr
    _ = _ := by
      have hl : 0 < l := by unfold l; positivity
      field_simp

variable {α : Type}

theorem large_fiber {β : Type} [Fintype β] [DecidableEq β] (A : Finset α)
    (ha : A.Nonempty) (f : α → β) :
    ∃ F ⊆ A, A.card ≤ Fintype.card β * F.card ∧ ∀ s ∈ F, ∀ t ∈ F, f s = f t := by
  let B := fun i => A.filter (fun a => f a = i)
  obtain ⟨x,hx⟩ := ha
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset β) (fun j => (B j).card)
    ⟨f x,mem_univ _⟩
  refine ⟨B i,filter_subset _ _,?_,fun _ hs _ ht =>
    (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm⟩
  have e : ∑ j, (B j).card = A.card := by
    simpa [B] using sum_card_fiberwise_eq_card_filter A univ f
  simpa only [e,sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (f := fun j => (B j).card) (g := fun _ => (B i).card) hi

/-- Bin the matrix coefficients of a family in the retained basis of a
single kernel. The number of colors is independent of the window size. -/
theorem spectral_cell {J : Matrix ι ι ℝ} (h : J.IsHermitian) {H D : ℕ}
    (hh : 0 < H) (hd : 0 < D) (bound : mass J ≤ (H:ℝ))
    (A : Finset α) (ha : A.Nonempty) (M : α → Matrix ι ι ℝ)
    (energy : ∀ s, mass (M s) ≤ H) :
    let P := projection h (D:ℝ)⁻¹
    ∃ F ⊆ A, A.card ≤ cellCount H D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, OpSq (P*M s*P - P*M t*P) (((D:ℝ)⁻¹)^2) := by
  let S := retained h D
  let l := H*D^2
  let m := D*l
  let B := fun s => change h.eigenvectorUnitary (M s)
  have bd (s : α) : mass (B s) ≤ H := (mass_change _ _).le.trans (energy s)
  let color := fun s (i j : ↥S) => bin H m (B s i j) (entry_bound hh (bd s) i j)
  obtain ⟨F,sub,size,eq⟩ := large_fiber A ha color
  refine ⟨F,sub,size.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_mul]
    have sl : S.card ≤ l := retained_card h bound hd
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul sl sl)
  intro s hs t ht
  apply compressed_dist h hh hd bound
  intro i hi j hj
  have e := congrFun (congrFun (eq s hs t ht) ⟨i,hi⟩) ⟨j,hj⟩
  have hm : 0 < m := by unfold m l; positivity
  simpa only [m,Nat.cast_mul,l] using bin_dist hm e

end BGT.Spectral
