module

public import EntropyProduct
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing an additive loss by direct products

The subgroup in the product is arbitrary. Conditioning on the first
coordinate leaves a law invariant under the kernel on the right, which is
exactly the orientation used by the distance to a uniform subgroup.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
variable {G F : Type*} [Group G] [Group F] [Fintype G] [Fintype F]

theorem conditional_entropy (P : Law G) (Q : Law F) (H : Subgroup (G × F))
    (x : G) (hx : 0 < P x) :
    let R := (P.prod Q).rdiv (haar H)
    let T := P.rdiv (haar (proj H))
    T.info x + (Q.rdiv (haar (fibre H))).entropy ≤ Q.avg (fun y => R.info (x,y)) := by
  intro R T
  let J := fibre H
  let V := Q.rdiv (haar J)
  have ht : 0 < T x := rdiv_haar_pos P _ hx
  have he : R.first = T := by unfold R T; rw [first_prod_rdiv, first_haar]
  have hsum : ∑ y, R (x,y) = T x := congrArg (fun U : Law G => U x) he
  have hr (y u : F) (hu : u ∈ J) : R (x,y*u) = R (x,y) := by
    have hu' : (1,u) ∈ H := hu
    simpa only [Prod.mk_mul_mk, mul_one] using rdiv_haar_mul (P.prod Q) H (x,y) hu'
  have hp (y : F) (hy : 0 < V y) : 0 < R (x,y) := by
    obtain ⟨z, hz, u, hu, rfl⟩ := rdiv_support hy
    rw [div_eq_mul_inv, hr z u⁻¹ (J.inv_mem ((haar_pos J).mp hu))]
    exact rdiv_haar_pos (P.prod Q) H (mul_pos hx hz)
  let w (y : F) := R (x,y) / T x
  have hw : ∑ y, w y = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ ht.ne']
  have hg := V.gibbs w (fun _ => div_nonneg (R.nonneg _) ht.le)
    (fun y hy => div_pos (hp y hy) ht)
  rw [hw, add_sub_cancel_right] at hg
  have hv : V.avg (fun y => -Real.log (w y)) =
      Q.avg (fun y => R.info (x,y)) - T.info x := by
    calc
      _ = V.avg (fun y => R.info (x,y) - T.info x) := by
        apply avg_congr
        intro y hy
        unfold w info
        rw [Real.log_div (hp y hy).ne' ht.ne']
        ring
      _ = _ := by
        rw [avg_sub, avg_const]
        unfold V
        rw [rdiv_haar_avg Q J (fun y => R.info (x,y))
          (fun y u hu => by simp only [info, hr _ _ hu])]
  change T.info x + V.entropy ≤ _
  linarith only [hg, hv]

theorem projection_entropy (P : Law G) (Q : Law F) (H : Subgroup (G × F)) :
    (P.rdiv (haar (proj H))).entropy + (Q.rdiv (haar (fibre H))).entropy ≤
      ((P.prod Q).rdiv (haar H)).entropy := by
  rw [rdiv_haar_entropy P, rdiv_haar_entropy (P.prod Q), prod_avg,
    ← P.avg_const (Q.rdiv (haar (fibre H))).entropy, ← avg_add]
  exact P.avg_mono (fun x hx => conditional_entropy P Q H x hx)

theorem projection (P : Law G) (Q : Law F) (H : Subgroup (G × F)) :
    P.dist (haar (proj H)) + Q.dist (haar (fibre H)) ≤ (P.prod Q).dist (haar H) := by
  rw [dist, dist, dist, prod_entropy, haar_entropy_product]
  linarith only [projection_entropy P Q H]

def Bound (G : Type*) [Group G] [Fintype G] (c e : ℝ) : Prop :=
  ∀ P Q : Law G, ∃ H : Subgroup G, P.dist (haar H) + Q.dist (haar H) ≤ c * P.dist Q + e

theorem Bound.halve {c e : ℝ} (h : Bound (G × G) c e) : Bound G c (e / 2) := by
  intro P Q
  obtain ⟨H, hh⟩ := h (P.prod P) (Q.prod Q)
  rw [dist_prod] at hh
  by_cases hp : P.dist (haar (proj H)) + Q.dist (haar (proj H)) ≤ c * P.dist Q + e / 2
  · exact ⟨proj H, hp⟩
  refine ⟨fibre H, ?_⟩
  linarith only [hp, hh, projection P P H, projection Q Q H]

theorem Bound.exact_of_powers {c e : ℝ} (he : 0 < e)
    (h : ∀ n : ℕ, Bound G c (e * (1/2)^n)) : Bound G c 0 := by
  classical
  intro P Q
  let f (H : Subgroup G) := P.dist (haar H) + Q.dist (haar H)
  letI : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨H, _, hH⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨H, ?_⟩
  rw [add_zero]
  change f H ≤ _
  by_contra! hgt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hgt) he)
    (by norm_num : (1 : ℝ)/2 < 1)
  have hs := (lt_div_iff₀ he).mp hn
  obtain ⟨J, hj⟩ := h n P Q
  have hd := (hH J (Finset.mem_univ _)).trans hj
  linarith only [hd, hs]

end BGT.Law
