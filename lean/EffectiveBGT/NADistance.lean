module
public import EffectiveBGT.CPModel
public import EffectiveBGT.NASignal

@[expose] public noncomputable section
namespace BGT.NA
open Classical Finset CP
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {D E : Finset G}
  {m T k : ℕ}

def layers (k T : ℕ) := 2*k*T*blocks k

theorem layers_pos (p : 0 < k) (t : 0 < T) : 0 < layers k T :=
  Nat.mul_pos (by positivity) (blocks_pos _)

theorem layer_bound (p : 0 < k) (t : 0 < T) :
    2*(k:ℝ)*(blocks k/(layers k T:ℝ))^2 ≤ 1/T := by
  have b := blocks_pos k
  unfold layers
  push_cast
  field_simp
  have x : (1:ℝ) ≤ k := by exact_mod_cast p
  have y : (1:ℝ) ≤ T := by exact_mod_cast t
  nlinarith

namespace Cutoff
variable (C : Cutoff D E m)

theorem tri (k : ℕ) (X : Finset G) (r s t v : G) :
    C.sep k X r v ≤ 3*C.sep k X r s + 3*C.sep k X s t + 3*C.sep k X t v := by
  unfold sep
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simpa only [Real.norm_eq_abs,sq_abs] using tri3 (C.f k (x*r)) (C.f k (x*s))
    (C.f k (x*t)) (C.f k (x*v))

theorem flip (k : ℕ) (X : Finset G) (s t : G) : C.sep k X s t = C.sep k X t s :=
  sum_congr rfl (fun _ _ => by rw [sub_sq_comm])

theorem common (k : ℕ) (X : Finset G) (w s t : G) :
    C.sep k X (w*s) (w*t) = C.sep k (X.image (· * w)) s t := by
  simp only [sep,sum_image (show Set.InjOn (· * w) (↑X : Set G) from
    fun _ _ _ _ h => mul_right_cancel h),mul_assoc]

theorem outside (one : (1:G) ∈ D) (sym : ∀ a ∈ D, a⁻¹ ∈ D) (k : ℕ) (X : Finset G) (v g : G)
    (miss : g ∉ D^8) (l : ∀ x ∈ D^4, x*(v*g)⁻¹ ∈ X) (r : ∀ x ∈ D^4, x*v⁻¹ ∈ X) :
    C.sep k X (v*g) v = 2*C.energy k := by
  have e (x : G) : (C.f k (x*(v*g))-C.f k (x*v))^2 =
      C.f k (x*(v*g))^2 + C.f k (x*v)^2 := by
    by_cases h : x*v ∈ D^4
    · have f : x*(v*g) ∉ D^4 := fun hx => miss (by
        have u : (x*v)⁻¹*(x*(v*g)) ∈ D^8 := into_power one (by decide)
          (power_sym sym h) hx
        simpa [← mul_assoc] using u)
      rw [C.f_zero k f]; ring
    rw [C.f_zero k h]; ring
  simp only [sep,e,sum_add_distrib,C.translated_eq k X _ l,C.translated_eq k X _ r,two_mul]

def charge (D : Finset G) (v : ℝ) (x : G) := if x ∈ D^4 then v else 0

theorem charge_le (D X : Finset G) (s : G) {v : ℝ} (p : 0 ≤ v) :
    ∑ x ∈ X, charge D v (x*s) ≤ (D^4).card*v := by
  have nn (x : G) : 0 ≤ charge D v x := by unfold charge; split <;> first | exact p | exact le_rfl
  apply (sum_local (S := D^4) nn (fun _ h => ite_eq_right h) X (fun x => x*s)
    (fun _ _ h => mul_right_cancel h)).trans
  exact (sum_le_sum (s := D^4) (fun _ h => (ite_eq_left h).le)).trans_eq (by simp)

theorem smooth (C : Cutoff D E (layers k T)) (one : (1:G) ∈ D)
    (sym : ∀ a ∈ D, a⁻¹ ∈ D) (p : 0 < k) (t : 0 < T)
    (growth : (D^4).card ≤ k*D.card) (X : Finset G) (s u : G)
    (small : ∀ a ∈ D, (s*a⁻¹)⁻¹*(u*a⁻¹) ∈ E) :
    C.sep k X s u ≤ C.energy k/T := by
  let v : ℝ := (blocks k/(layers k T:ℝ))^2
  have pv : 0 ≤ v := sq_nonneg _
  have pt (x : G) : (C.f k (x*s)-C.f k (x*u))^2 ≤ charge D v (x*s) + charge D v (x*u) := by
    have e : (C.f k (x*s)-C.f k (x*u))^2 ≤ v := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) (C.lip_f one k _) 2
      intro a ha
      rw [mul_assoc,mul_assoc x u,mul_inv_rev, mul_assoc,inv_mul_cancel_left]
      exact small a ha
    unfold charge
    split_ifs with h i j <;> try linarith
    rw [C.f_zero k h,C.f_zero k j]
    norm_num
  apply (sum_le_sum (s := X) (fun x _ => pt x)).trans
  rw [sum_add_distrib]
  apply (add_le_add (charge_le D X s pv) (charge_le D X u pv)).trans
  have d := (Nat.cast_le (α := ℝ)).mpr growth
  rw [Nat.cast_mul] at d
  calc
    _ ≤ 2*(k:ℝ)*v*D.card := by linarith [mul_le_mul_of_nonneg_right d pv]
    _ ≤ 1/(T:ℝ)*C.energy k := mul_le_mul (layer_bound p t) (C.lower one sym k)
      (by positivity) (by positivity)
    _ = _ := by ring

end Cutoff
end BGT.NA
