import Explicit
import GlobalSeries

namespace BGT.Global
open scoped Pointwise
open Classical Local.Paths Local.Chart
variable {G : Type} [Group G] [DecidableEq G] {A X P : Finset G}

theorem growth_bound (cover : A^2 ⊆ X*A) (n : ℕ) :
    (A^(n+1)).card ≤ X.card^n * A.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : A^(n+1+1) ⊆ X*A^(n+1) := by
      rw [show n+1+1 = 2+n by omega,pow_add,pow_succ' A n,← mul_assoc]
      exact Finset.mul_subset_mul cover (Finset.Subset.refl _)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_mul_le.trans
    rw [pow_succ' X.card n,mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem cosets_times_progression (U : Subgroup G) (sub : P ⊆ A^4)
    (inside : (P:Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A^5).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    Finset.mem_image.mp x.property
  choose v hv eq using reps
  have into (x : ↥T × ↥P) : v x.1 * x.2.val ∈ A^5 := by
    rw [pow_succ' A 4]
    exact Finset.mem_mul.mpr ⟨_,hv _,_,sub x.2.property,rfl⟩
  let f : ↥T × ↥P → ↥(A^5) := fun x => ⟨_,into x⟩
  have inj : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,w⟩ h
    have e : v x * u.val = v y * w.val := congrArg Subtype.val h
    have q : x = y := by
      apply Subtype.ext
      rw [← eq,← eq,← QuotientGroup.mk_mul_of_mem (v x) (inside u.property),e,
        QuotientGroup.mk_mul_of_mem _ (inside w.property)]
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem extra_factor {k F : ℕ} (hk : 2 ≤ k) (cost : F ≤ 2^(k^291011)) :
    k^4 * F ≤ 2^(k^10000000) := by
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have a : 4*k ≤ k^291011 := by
    have b : 4 ≤ k^2 := Nat.pow_le_pow_left hk 2
    apply (Nat.mul_le_mul_right k b).trans
    rw [← pow_succ]
    apply pow_le_pow_right₀ (show 1 ≤ k from kp)
    decide
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : k ≤ 2^k) 4) cost).trans
  rw [← pow_mul,← pow_add,mul_comm k 4]
  apply pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2)
  apply (Nat.add_le_add_right a _).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ hk).trans
  rw [← pow_succ']
  apply pow_le_pow_right₀ (show 1 ≤ k from kp)
  decide

theorem coset_bound {k F : ℕ} (hk : 2 ≤ k) (cx : X.card ≤ k) (cover : A^2 ⊆ X*A)
    (ne : P.Nonempty) (sub : P ⊆ A^4) (large : A.card ≤ F * P.card)
    (cost : F ≤ 2^(k^291011)) :
    (A.image (QuotientGroup.mk (s := Subgroup.closure (P:Set G)))).card ≤ 2^(k^10000000) := by
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
  apply (cosets_times_progression _ sub Subgroup.subset_closure).trans
  apply (growth_bound cover 4).trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left cx 4) large).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (extra_factor hk cost)

end BGT.Global

namespace BGT
open Classical Global Local.Paths Local.Chart
open scoped Pointwise

/-- Global structure, retaining the numerical slack from the chart construction. -/
theorem corollary12 : Corollary12 := by
  intro K hK k G inst dec A one inv cover
  have h := approx one inv cover (K := K)
  obtain ⟨X,_,_,_,cx,cov⟩ := cover
  have hk : 2 ≤ k := le_max_left _ _
  have kp : 1 ≤ k := (by decide : 1 ≤ 2).trans hk
  have xle : X.card ≤ k := (Nat.cast_le.mp (cx.trans (Nat.le_ceil K))).trans
    (le_max_right _ _)
  let p := packingCount K
  let E := Nat.clog 2 p
  let a := cutoff E p / growth E
  have pos : 0 < a := div_pos (cutoff_pos _ _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (cutoff_pos E p).le (growth_one E)).trans
    ((min_le_left _ _).trans ((limit_small E p).trans (by norm_num)))
  have hp : p ≤ 2^E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r,hr,u,m,S,T⟩ := Tower.construct (packingCount_pos K)
    ((R.chart h).dyadic_clog half) (show cutoff E p ≤ limit E p from min_le_left _ _)
  have budget := cutoff_budget p hr
  let D := R.quotientData h
  let B := (R.chart h).progression u (sides (cutoff E p) m)
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset]
  have sub : R.inner (a/10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q,T.contains_ball budget (R.ball_size_le h le q)⟩
  have ne : P.Nonempty := ⟨1,sub (R.unit h (by positivity))⟩
  have large := R.covered_density h half (halvings E) (scale_reached hp) sub
  have inside : P ⊆ A^4 := by
    intro x hx
    have t := ((mem x).mp hx).1.1.1
    rwa [power] at t
  let U := Subgroup.closure (P:Set G)
  have dm (x : G) : x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ (B:Set R.Class) := mem x
  obtain ⟨I,hn,fin,sm,series,g,gen⟩ := Global.Window.structure_of_box
    (show Subgroup.closure (P:Set G) = U from rfl) dm (T.main_box budget) T.side_one (T.triangular budget)
  letI : Group.IsNilpotent (U ⧸ I) := ⟨r,series⟩
  have rank := packing_exponent K
  rw [show max 2 ⌈K⌉₊ = k from rfl] at rank
  have bound : r ≤ k^1300000 := by
    apply (hr.trans rank).trans
    apply pow_le_pow_right₀ kp
    decide
  have cost := (costs hp (density_le_packing K) (total_exponent hk rank)).2
  refine ⟨U,I,hn,fin,virtually I inferInstance,fun _ hx => inside (sm hx),⟨P,inside,rfl⟩,
    ⟨inferInstance,(upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series).trans bound⟩,
    ⟨Finset.univ.image g,?_,?_⟩,coset_bound hk xle cov ne inside large cost⟩
  · exact Finset.card_image_le.trans (by simpa using bound)
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using gen

end BGT
