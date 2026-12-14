module
public import EffectiveBGT.CPExtract
public import EffectiveBGT.CPModel
public import EffectiveBGT.CPRank

@[expose] public noncomputable section
namespace BGT.CP
open Classical Finset
open scoped BigOperators Pointwise

variable {G : Type} [Group G] [DecidableEq G] {A U : Finset G} {r n M : ℕ}


namespace Spectrum
variable (S : Spectrum A U) {a : ℝ}

theorem core_inv (inv : ∀ a ∈ A, a⁻¹ ∈ A) (sm : a+a ≤ 1/10) {x : G}
    (m : x ∈ S.core a) :
    x⁻¹ ∈ S.core a ∧ S.phase x⁻¹ = -S.phase x := by
  obtain ⟨h,p⟩ := S.mem_core.mp m
  have e : S.phase x⁻¹ = -S.phase x :=
    funext fun i => S.phase_inv (S.member h) i ((p i).trans (by linarith))
  exact ⟨S.mem_core.mpr ⟨power_sym inv h,fun i => by simpa [e] using p i⟩,e⟩

theorem core_mul (sm : a+a ≤ 1/10) {x y : G} (mx : x ∈ S.core a) (my : y ∈ S.core a) :
    x*y ∈ A^4 ∧ S.small (a+a) (x*y) ∧ S.phase (x*y) = S.phase x + S.phase y :=
  S.closed (S.mem_core.mp mx).1 (S.mem_core.mp my).1
    (S.mem_core.mp mx).2 (S.mem_core.mp my).2 sm

def flat (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A) (pa : 0 ≤ a)
    (sm : a+a ≤ 1/10) : Flat G S.I where
  W := S.core a
  v := S.phase
  one := S.core_one one pa
  unit := S.phase_one
  inv := fun _ h => S.core_inv inv sm h
  add := fun _ h _ g => (S.core_mul sm h g).2.2
  lift := by
    intro x hx y hy z hz e
    obtain ⟨m,_,b⟩ := S.core_mul sm hx hy
    exact S.mem_core.mpr ⟨m,fun i => by rw [b,e]; exact (S.mem_core.mp hz).2 i⟩

theorem short_box (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A) (pM : 0 < M)
    (sm : 1/(M:ℝ)+1/M ≤ 1/10) (row : Fin r → S.I) (le : r ≤ n)
    (control : Controls (fun x : ↥(S.core (1/M)) => S.phase x.val) row) :
    ∃ (P : Finset G) (s : ℕ), P ⊆ S.core (1/M) ∧ s ≤ 10*n ∧
      CosetNormal (Global.total G) P s 1 1 ∧
      ∀ x ∈ S.core (1/M), (∀ j, |S.phase x (row j)| ≤ 1/(bins n M:ℝ)) → x ∈ P := by
  let F := S.flat one inv (by positivity) sm
  let c : ℝ := gain n M
  have pc : 0 < c := by unfold c gain; positivity
  have bound (x : F.Q) : ∀ i, |x.val i| ≤ 3^n * (‖F.projected row c x‖ / c) := by
    obtain ⟨y,my,e⟩ := F.onto x
    have a (j) : |x.val (row j)| ≤ ‖F.projected row c x‖ / c := by
      rw [le_div_iff₀ pc,mul_comm,← abs_of_pos pc,← abs_mul]
      simpa [projected_eq,abs_of_pos pc] using norm_le_pi_norm (F.projected row c x) j
    have b : S.phase y = x.val := (F.val my).symm.trans (congrArg Subtype.val e)
    have h := control ⟨y,my⟩ _ (by positivity : 0 ≤ ‖F.projected row c x‖/c)
      (fun j => by simpa only [b] using a j)
    intro i
    rw [← b]
    exact (h i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) le) (by positivity))
  have inj (x : F.Q) (e : F.projected row c x = 0) : x = F.quot.e := by
    apply Subtype.ext
    rw [F.e_val]
    funext i
    simpa [e] using bound x i
  have combine (x y : F.Q) (l : ‖F.projected row c x‖+‖F.projected row c y‖ ≤ 5) :
      ∃ z : F.Q, x.val+y.val = z.val := by
    have p : 0 < (M:ℝ) := by positivity
    have eq : c = 10*3^n*(M:ℝ) := by simp [c,gain]
    have close (i : S.I) : |x.val i+y.val i| ≤ 1/M := by
      apply (abs_add_le ..).trans ((add_le_add (bound x i) (bound y i)).trans _)
      rw [← mul_add,← add_div]
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l pc.le)
        (by positivity : 0 ≤ (3:ℝ)^n)).trans
      rw [eq]
      field_simp
      norm_num
    obtain ⟨u,hu,eu⟩ := F.onto x
    obtain ⟨v,hv,ev⟩ := F.onto y
    have b : S.phase (u*v) = x.val + y.val := by
      change F.v (u*v) = _
      rw [F.add _ hu _ hv,← F.val hu,← F.val hv,eu,ev]
    have m : u*v ∈ F.W := S.mem_core.mpr
      ⟨(S.core_mul sm hu hv).1,fun i => by rw [b]; exact close i⟩
    exact ⟨F.π (u*v),b.symm.trans (F.val m).symm⟩
  obtain ⟨P,s,sub,rk,norm,h⟩ := F.extract row c inj combine le
  refine ⟨P,s,sub,rk,norm,?_⟩
  intro x mx bx
  apply h _ mx
  have pd := Flat.denom_pos n
  apply (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))).mpr
  intro j
  change ‖c*(F.π x).val (row j)‖ ≤ _
  rw [F.val mx,Real.norm_eq_abs,abs_mul,abs_of_pos pc]
  apply (mul_le_mul_of_nonneg_left (bx j) pc.le).trans
  rw [bins,Nat.cast_mul]
  change c * (1/(c * _)) ≤ _
  exact le_of_eq (by field_simp)
where
  projected_eq (F : Flat G S.I) (c : ℝ) (x : F.Q) (i : Fin r) :
      F.projected row c x i = c*x.val (row i) := rfl
end Spectrum
end BGT.CP
