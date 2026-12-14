module
public import EffectiveBGT.CPSparse
public import EffectiveBGT.CPPhases
public import EffectiveBGT.CPPivot

@[expose] public noncomputable section
/-! Effective rank of a short set of locally additive phases. This part
only uses multiplicativity on the subgroup and a relative growth bound. -/
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} {n d k : ℕ} {a : ℝ}

theorem mem_higher (one : (1:G) ∈ A) {m : ℕ} (p : 0 < m) : A ⊆ A^m := by
  simpa using (pow_subset_pow_right one p : A^1 ⊆ A^m)

namespace Spectrum
variable (S : Spectrum A U)

def core (a : ℝ) := (A^4).filter (S.small a)

theorem mem_core {x : G} : x ∈ S.core a ↔ x ∈ A^4 ∧ S.small a x := mem_filter

theorem core_one (one : (1:G) ∈ A) (ha : 0 ≤ a) : 1 ∈ S.core a :=
  S.mem_core.mpr ⟨mem_higher one (by decide) one,fun i => by simpa [S.phase_one] using ha⟩

theorem cube (one : (1:G) ∈ A) (ha : 0 ≤ a) (le : n*a ≤ 1/10)
    (col : Fin n → ↥(S.core a)) {e : Vec n} (ve : Vertex e) :
    ∃ z ∈ A^4, S.small (1/10) z ∧
      ∀ i, S.phase z i = ∑ j, e j * S.phase (col j).val i := by
  suffices ∀ F : Finset (Fin n), ∃ z ∈ A^4, S.small (F.card*a) z ∧
      ∀ i, S.phase z i = ∑ j ∈ F, e j * S.phase (col j).val i by
    obtain ⟨z,mz,sz,eq⟩ := this univ
    rw [card_univ,Fintype.card_fin] at sz
    exact ⟨z,mz,fun i => (sz i).trans le,eq⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨1,mem_higher one (by decide) one,fun i => by simp [S.phase_one],
      fun i => by simp [S.phase_one]⟩
  | @insert j F hj ih =>
    obtain ⟨z,mz,sz,eq⟩ := ih
    rw [card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,mul_comm (F.card:ℝ),
      add_comm,mul_comm a]
    rcases ve j with t|t
    · exact ⟨z,mz,fun i => (sz i).trans (le_add_of_nonneg_left ha),
        fun i => by rw [sum_insert hj,t,zero_mul,zero_add,eq]⟩
    have size : a+F.card*a ≤ 1/10 := by
      have l : F.card+1 ≤ n := by
        simpa [card_insert_of_notMem hj] using card_le_univ (insert j F)
      have r : (F.card:ℝ)+1 ≤ n := by exact_mod_cast l
      nlinarith
    obtain ⟨m,s⟩ := S.mem_core.mp (col j).property
    obtain ⟨w,u,b⟩ := S.closed m mz s sz size
    exact ⟨_,w,u,fun i => by rw [sum_insert hj,t,one_mul,b,Pi.add_apply,eq]⟩

theorem select (sub : U ⊆ A) (ne : U.Nonempty) (hd : 0 < d)
    (row : Fin (16*d) → S.I) :
    ∃ (X : Finset G) (b : G → Vec (16*d)), X ⊆ U ∧ U.card ≤ 2*2^(10*d)*X.card ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ i,
        S.phase (x*y⁻¹) (row i) = b x i - b y i ∧ |b x i-b y i| ≤ 1 := by
  have good (i : Fin (16*d)) : ∃ t ∈ U,
      (𝔼 x ∈ U, ‖S.char (row i) t - S.char (row i) x‖^2) ≤ 1/1000 := by
    obtain ⟨t,mt,lt⟩ := attain (f := fun t =>
      𝔼 x ∈ U, ‖S.char (row i) t - S.char (row i) x‖^2) ne
    exact ⟨t,mt,lt.trans (S.bias _)⟩
  choose t mt ht using good
  let b (x : G) (i : Fin (16*d)) := S.phase (x*(t i)⁻¹) (row i)
  have bound (x : G) (i) : |b x i| ≤ 4 := (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  have avg (i) : (𝔼 x ∈ U, b x i ^ 2) ≤ 4/1000 := by
    apply le_trans _ (show (𝔼 x ∈ U, 4*‖S.char (row i) (t i)-S.char (row i) x‖^2) ≤
        4/1000 by rw [← mul_expect]; linarith [ht i])
    apply expect_le_expect
    intro x hx
    rw [norm_sub_rev]
    have l : |b x i| ≤ 2*‖S.char (row i) x-S.char (row i) (t i)‖ :=
      S.phase_bound (S.inc _ (sub hx)) (S.inc _ (sub (mt i))) _
    nlinarith only [sq_abs (b x i),pow_le_pow_left₀ (abs_nonneg _) l 2]
  obtain ⟨X,hX,size,p⟩ := inexpensive hd ne b bound avg
  refine ⟨X,b,hX,size,?_⟩
  intro x hx y hy i
  have r := p x hx y hy i
  refine ⟨?_,r⟩
  have q {z} (mz : z ∈ X) : z*(t i)⁻¹ ∈ S.H :=
    S.H.mul_mem (S.inc _ (sub (hX mz))) (S.H.inv_mem (S.inc _ (sub (mt i))))
  have e := S.phase_sub (q hx) (q hy) (row i) (r.trans (by norm_num))
  rwa [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at e

theorem expands (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (sub : U ⊆ A) (ne : U.Nonempty) (hd : 0 < d) (ha : 0 ≤ a)
    (le : ((16*d:ℕ):ℝ)*a ≤ 1/10) {row : Fin (16*d) → S.I}
    {col : Fin (16*d) → ↥(S.core a)}
    (ind : Independent (fun x : ↥(S.core a) => S.phase x.val) row col) :
    2^(16*d) * U.card ≤ 2*2^(10*d)*(A^6).card := by
  obtain ⟨X,b,hX,size,p⟩ := S.select sub ne hd row
  obtain ⟨L,decode⟩ := inverse ind
  let P (x : G) := L (fun i => S.phase x (row i))
  have card : 2^(16*d)*X.card ≤ (A^6).card := by
    apply padded_fibres (fun x => L (b x)) P
    intro y hy e ve
    obtain ⟨z,hz,sz,eq⟩ := S.cube one ha le col ve
    refine ⟨fun x => x*y⁻¹*z,fun _ _ _ _ h => mul_right_cancel (mul_right_cancel h),?_⟩
    intro x hx
    have h : x*y⁻¹ ∈ A^2 := by rw [sq]; exact mul_mem_mul (sub (hX hx)) (inv _ (sub (hX hy)))
    refine ⟨by rw [show (6:ℕ) = 2+4 by decide,pow_add]; exact mul_mem_mul h hz,?_⟩
    have val : (fun i => S.phase (x*y⁻¹*z) (row i)) =
        b x - b y + fun i => ∑ j, e j * S.phase (col j).val (row i) := by
      funext i
      obtain ⟨r,l⟩ := p x hx y hy i
      have v : |S.phase (x*y⁻¹) (row i) + S.phase z (row i)| ≤ 3/2 :=
        (abs_add_le ..).trans (by rw [r]; linarith [sz (row i)])
      rw [S.phase_mul (S.member h) (S.member hz) _ v,r,eq]
      rfl
    unfold P
    rw [val,map_add,map_sub,decode]
  apply (Nat.mul_le_mul_left _ size).trans
  rw [← mul_assoc,mul_comm (2^(16*d)),mul_assoc]
  exact Nat.mul_le_mul_left _ card

theorem control (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (sub : U ⊆ A) (ne : U.Nonempty) (hd : 0 < d) (ha : 0 ≤ a)
    (le : ((16*d:ℕ):ℝ)*a ≤ 1/10)
    (growth : (A^6).card ≤ 2^d * U.card) :
    ∃ (r : ℕ) (_ : r < 16*d) (row : Fin r → S.I),
      Controls (fun x : ↥(S.core a) => S.phase x.val) row := by
  rcases pivot (fun x : ↥(S.core a) => S.phase x.val) (16*d) with ans|⟨row,col,h⟩
  · exact ans
  have l := (S.expands one inv sub ne hd ha le h).trans (Nat.mul_le_mul_left _ growth)
  rw [← mul_assoc,← pow_succ',← pow_add] at l
  have lt : 2^(10*d+1+d) < (2:ℕ)^(16*d) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (lt.not_ge (Nat.le_of_mul_le_mul_right l (card_pos.mpr ne))).elim

end Spectrum
end BGT.CP
