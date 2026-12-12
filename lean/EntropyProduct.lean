module

public import EntropyCover
import Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy projection for subgroups of a direct product

The subgroup in a product need not split. Use its first projection and
the kernel of that projection viewed inside the second factor.
-/

@[expose] public section
noncomputable section

namespace BGT.Law
variable {G F : Type*} [Group G] [Group F] [Fintype G] [Fintype F]

omit [Group G] in
theorem ext {P Q : Law G} (h : ∀ x, P x = Q x) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

theorem rdiv_prod (P R : Law G) (Q S : Law F) :
    (P.prod Q).rdiv (R.prod S) = (P.rdiv R).prod (Q.rdiv S) := by
  apply ext
  rintro ⟨x, y⟩
  rw [rdiv_apply, Fintype.sum_prod_type]
  change _ = (P.rdiv R x) * (Q.rdiv S y)
  rw [rdiv_apply, rdiv_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change P (x*u) * Q (y*v) * (R u * S v) = _
  ring

theorem dist_prod (P R : Law G) (Q S : Law F) :
    (P.prod Q).dist (R.prod S) = P.dist R + Q.dist S := by
  rw [dist, rdiv_prod, prod_entropy, prod_entropy, prod_entropy, dist, dist]
  ring

theorem haar_mul_left (H : Subgroup G) {x : G} (hx : x ∈ H) (u : G) :
    haar H (x * u) = haar H u := by
  classical
  unfold haar
  rw [uniform_apply, uniform_apply]
  simp only [SetLike.mem_coe, H.mul_mem_cancel_left hx]

theorem rdiv_haar_mul (P : Law G) (H : Subgroup G) (x : G) {u : G} (hu : u ∈ H) :
    P.rdiv (haar H) (x * u) = P.rdiv (haar H) x := by
  rw [rdiv_apply, rdiv_apply]
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro v
  change P (x*u*v) * haar H v = P (x*(u*v)) * haar H (u*v)
  rw [mul_assoc, haar_mul_left H hu]

theorem rdiv_haar_pos (P : Law G) (H : Subgroup G) {x : G} (hx : 0 < P x) :
    0 < P.rdiv (haar H) x := by
  have := rdiv_pos hx ((haar_pos H).mpr H.one_mem)
  rwa [div_one] at this

theorem rdiv_haar_avg (P : Law G) (H : Subgroup G) (f : G → ℝ)
    (hf : ∀ x u, u ∈ H → f (x * u) = f x) : (P.rdiv (haar H)).avg f = P.avg f := by
  rw [rdiv_avg]
  apply avg_congr
  intro x _
  refine Eq.trans ?_ ((haar H).avg_const (f x))
  apply avg_congr
  intro u hu
  rw [div_eq_mul_inv, hf _ _ (H.inv_mem ((haar_pos H).mp hu))]

theorem rdiv_haar_entropy (P : Law G) (H : Subgroup G) :
    (P.rdiv (haar H)).entropy = P.avg (P.rdiv (haar H)).info :=
  rdiv_haar_avg _ _ _ (fun x _ hu => by rw [info, info, rdiv_haar_mul P H x hu])

def proj (H : Subgroup (G × F)) : Subgroup G := H.map (MonoidHom.fst G F)
def fibre (H : Subgroup (G × F)) : Subgroup F := H.comap (MonoidHom.inr G F)

omit [Fintype G] [Fintype F] in
theorem card_proj_fibre (H : Subgroup (G × F)) :
    Nat.card (proj H) * Nat.card (fibre H) = Nat.card H := by
  let f := (MonoidHom.fst G F).comp H.subtype
  have he : f.range = proj H := by
    unfold f proj
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let e : fibre H ≃ f.ker :=
    { toFun := fun x => ⟨⟨(1, x.val), x.property⟩, MonoidHom.mem_ker.mpr rfl⟩
      invFun := fun y => ⟨y.val.val.2, by
        change (1, y.val.val.2) ∈ H
        have h : y.val.val.1 = 1 := MonoidHom.mem_ker.mp y.property
        rw [← h, Prod.mk.eta]
        exact y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Subtype.ext
        (Prod.ext (MonoidHom.mem_ker.mp y.property).symm rfl)) }
  rw [← he, Nat.card_congr e, Poly.card_range_mul_ker]

theorem haar_entropy_product (H : Subgroup (G × F)) :
    (haar H).entropy = (haar (proj H)).entropy + (haar (fibre H)).entropy := by
  rw [haar_entropy, haar_entropy, haar_entropy, ← card_proj_fibre, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (Nat.card_pos (α := proj H)).ne')
      (by exact_mod_cast (Nat.card_pos (α := fibre H)).ne')]

def first (P : Law (G × F)) : Law G where
  mass x := ∑ y, P (x,y)
  nonneg _ := Finset.sum_nonneg fun _ _ => P.nonneg _
  total := (Fintype.sum_prod_type P).symm.trans P.total

theorem first_haar (H : Subgroup (G × F)) : (haar H).first = haar (proj H) := by
  classical
  apply ext
  intro x
  change ∑ y, haar H (x,y) = haar (proj H) x
  by_cases hx : x ∈ proj H
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    change ∑ y, haar H (a,y) = haar (proj H) a
    have hu : a ∈ proj H := ⟨(a,b), hab, rfl⟩
    have hp : (Nat.card (fibre H) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α := fibre H)).ne'
    have h₀ (z : F) : haar H (a, b*z) = haar H (1,z) := by
      simpa only [Prod.mk_mul_mk, mul_one] using haar_mul_left H hab (1,z)
    rw [← Equiv.sum_comp (Equiv.mulLeft b) (fun y => haar H (a,y))]
    change ∑ z, haar H (a, b*z) = _
    simp only [h₀]
    let J := (fibre H : Set F)
    have h₁ (z : F) : haar H (1,z) = if z ∈ J then (Nat.card H : ℝ)⁻¹ else 0 := by
      unfold haar
      rw [uniform_apply]
      exact if_congr Iff.rfl rfl rfl
    simp only [h₁, ← Set.mem_toFinset, Fintype.sum_ite_mem, Finset.sum_const,
      nsmul_eq_mul, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    unfold haar
    rw [uniform_apply, if_pos (show a ∈ (proj H : Set G) from hu)]
    change (Nat.card (fibre H) : ℝ) * (Nat.card H : ℝ)⁻¹ = (Nat.card (proj H) : ℝ)⁻¹
    rw [← card_proj_fibre, Nat.cast_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  · have hh (y : F) : haar H (x,y) = 0 := by
      apply le_antisymm _ ((haar H).nonneg _)
      exact le_of_not_gt (fun h => hx ⟨(x,y), (haar_pos _).mp h, rfl⟩)
    have hy : haar (proj H) x = 0 :=
      le_antisymm (le_of_not_gt fun h => hx ((haar_pos _).mp h)) ((haar _).nonneg _)
    simp only [hh, hy, Finset.sum_const_zero]

theorem first_prod_rdiv (P : Law G) (Q : Law F) (R : Law (G × F)) :
    ((P.prod Q).rdiv R).first = P.rdiv R.first := by
  apply ext
  intro x
  change ∑ y, (P.prod Q).rdiv R (x,y) = ∑ u, P (x*u) * (∑ v, R (u,v))
  simp only [rdiv_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  change ∑ y, P (x*u) * Q (y*v) * R (u,v) = P (x*u) * R (u,v)
  have he : ∑ y, Q (y*v) = 1 := (Equiv.sum_comp (Equiv.mulRight v) Q).trans Q.total
  rw [← Finset.sum_mul, ← Finset.mul_sum, he, mul_one]

end BGT.Law
