module
public import Prices

@[expose] public section
noncomputable section
namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : ℝ} {A : Finset G}
variable (h : L.Approximate K A)
include h

/-- If translated A² intersects A², cancel on the 200-fold window. -/
theorem overlap {x y g : G} (hx : x ∈ L.power A 2) (hy : y ∈ L.power A 2)
    (m : L.mul g x y) : g ∈ L.power A 4 := by
  obtain ⟨b,hb,t⟩ := join h hy (inverse_power h hx (by decide)) (by decide)
  rwa [← L.assoc m (L.rightInv x) t (L.right g)]

variable [Fintype (Window L A)] (u : Window L A → ℝ)
  (one : ∀ x : Window L A, x.val ∈ L.power A 4 → u x = 1)

include one in
theorem row_full (x : Window L A) (hx : x.val ∈ A) :
    ∑ y, weighted u x y = 1 := by
  have hx4 := pad h (letter hx h) (n := 4) (by decide) (by decide)
  rw [← Paths.smooth_one (V := ∅) (w := fun _ => 1) (cap := 1) h x hx4]
  unfold Paths.smooth mulVec dotProduct
  apply sum_congr rfl
  intro y _
  simp only [weighted,of_apply,one x hx4,one_mul]
  by_cases e : L.Edge A x y
  · obtain ⟨a,ha,m⟩ := e
    have hy := joined h (letter hx h) (letter ha h) (by decide) m
    rw [one y (pad h hy (by decide) (by decide)),
        Paths.weight_one h (pad h hy (by decide) (by decide))]
  · simp [kernel,e]

omit h in
def indicator (L : Local G) (A : Finset G) (x : Window L A) : ℝ :=
  if x.val ∈ A then 1 else 0

theorem test_support {x : Window L A} (nonzero : (weighted u *ᵥ L.indicator A) x ≠ 0) :
    x.val ∈ L.power A 2 := by
  by_contra bad
  apply nonzero
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro y _
  by_cases hy : y.val ∈ A
  · have no : ¬ L.Edge A x y := by
      intro e
      obtain ⟨a,ha,m⟩ := reverse_edge h (x := x) (y := y) e
      exact bad (joined h (letter hy h) (letter ha h) (by decide) m)
    simp [weighted,kernel,no]
  · simp [indicator,hy]

theorem test_mass :
    ∑ x : Window L A, L.indicator A x = (A.card:ℝ) := by
  let S := univ.filter fun x : Window L A => x.val ∈ A
  have e : S.image Subtype.val = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x,pad h (letter hx h) (by decide) (by decide)⟩,
        mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have card : S.card = A.card := by
    have t := congrArg Finset.card e
    rwa [card_image_of_injective _ Subtype.val_injective] at t
  unfold indicator
  rw [← sum_filter,sum_const,nsmul_eq_mul,card,mul_one]

include one in
theorem output_mass :
    ∑ x, (weighted u *ᵥ L.indicator A) x = (A.card:ℝ) := by
  rw [← test_mass h]
  unfold mulVec dotProduct
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : y.val ∈ A
  · have eq : ∀ x, weighted u x y = weighted u y x := by
      intro x
      have e := congrArg (fun M : Matrix (Window L A) (Window L A) ℝ => M y x)
        (hermitian h u).eq
      simpa using e
    simp_rw [eq]
    rw [← sum_mul,row_full h u one y hy,one_mul]
  · simp [indicator,hy]

include one in
theorem test_lower (hK : 1 ≤ K) :
    (A.card:ℝ) ≤ (H K:ℝ) * normSq (weighted u *ᵥ L.indicator A) := by
  let f := weighted u *ᵥ L.indicator A
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Window L A => (1:ℝ)) f
  have mass : ∑ i, f i = (A.card:ℝ) := output_mass h u one
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,mass] at cs
  have b := (window_size h).trans (mul_le_mul_of_nonneg_right (bound_H hK) (Nat.cast_nonneg _))
  have c := cs.trans (mul_le_mul_of_nonneg_right b (by positivity))
  apply le_of_mul_le_mul_left _ (card_pos h)
  change (A.card:ℝ)*A.card ≤ (A.card:ℝ)*((H K:ℝ)*(∑ i, f i ^ 2))
  exact (pow_two _).ge.trans (c.trans_eq (by ring))

end BGT.Local

namespace BGT.Local
open Matrix Finset Classical Spectral
variable {G : Type} {L : Local G} {K : ℝ} {A : Finset G}
variable [Fintype (Window L A)]

/-- The first detection step. A displacement with squared operator
norm strictly below 1/H forces membership in A⁴. -/
theorem detect (hK : 1 ≤ K) (h : L.Approximate K A)
    (u : Window L A → ℝ) (one : ∀ x : Window L A, x.val ∈ L.power A 4 → u x = 1)
    {g : G} {σ : Equiv.Perm (Window L A)} (ext : Extends g σ) {c : ℝ}
    (small : (H K:ℝ)*c < 1) (op : OpSq ((1-shift σ)*weighted u) c) :
    g ∈ L.power A 4 := by
  by_contra bad
  let a := L.indicator A
  let f := weighted u *ᵥ a
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq ((1-shift σ) *ᵥ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => ((1-shift σ) *ᵥ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    have e : (shift σ *ᵥ f) (σ i) = f i := by simp [shift,mulVec,dotProduct]
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, disjoint i hi, e]
    simp
  have norm : normSq a = (A.card:ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a,indicator])
  have r := op a
  rw [← Matrix.mulVec_mulVec,norm] at r
  have lo := (test_lower h u one hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans r) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)
end BGT.Local

namespace BGT.Local.Paths
open Spectral Classical
variable {G : Type} {L : Local G} {K : ℝ} {A : Finset G}

/-- Any strict saving forces a *specific* large-displacement endpoint
in A¹². The displacement lower bound applies to every allowed extension. -/
theorem exit_obstruction (hK : 1 ≤ K) (h : L.Approximate K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    let V := shifts L A K
    let w := price L V N
    let R := radius L A V w N.factorial
    let u := smooth L A V w N.factorial
    R = N.factorial ∨
      ∃ g ∈ L.power A 12, L.Walk A V w L.e g R ∧ g ∉ L.power A 8 ∧
        (∃ σ : Equiv.Perm (Window L A), Extends g σ) ∧
        ∀ σ : Equiv.Perm (Window L A), Extends g σ →
          ∀ c : ℝ, OpSq ((1-shift σ)*weighted u) c → 1 ≤ (H K:ℝ)*c := by
  letI : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  obtain ⟨_,choice,_,one,_⟩ := capped h N pos
  rcases choice with full | ⟨g,p,bad⟩
  · exact .inl full
  have hg : g ∈ L.power A 12 := by
    have ends : ∀ x n, L.Walk A V w L.e x n → n = radius L A V w N.factorial →
        x ∈ L.power A 12 := by
      intro x n path eq
      cases path with
      | nil => exact identity_mem h 12 (by decide) (by decide)
      | @step a b v k prev hv m _ =>
        have pv : 0 < w v := (price_spec L pos v hv).2.2
        have short := safe (cap := N.factorial) prev (by omega)
        exact joined h (show v ∈ L.power A 4 from hv.1) short (by decide) m
    exact ends _ _ p rfl
  refine .inr ⟨g,hg,p,bad,extend_shift h hg,?_⟩
  intro σ ext c op
  exact le_of_not_gt fun lt => bad (pad h (detect hK h _ one ext lt op) (by decide) (by decide))
end BGT.Local.Paths
