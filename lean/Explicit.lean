import ExplicitStatement
import Proof
import Halving
import Counting
import Radii

/-! Explicit bounds for Theorem 1.1. The packing exponent E counts the
possible central quotients. The logarithm of the cost of the covering is
at most (E+1)(1+128(E+1)²). -/

namespace BGT
open Classical Local Local.Paths Local.Chart

namespace Local.Chart

theorem total_exponent {k E : ℕ} (hk : 2 ≤ k) (le : E ≤ k^97000) :
    (E+1) * (halvings E + 1) ≤ k^291011 := by
  have p : 0 < k := by omega
  have a : E+1 ≤ k^97001 := by
    have u : 1 ≤ k^97000 := one_le_pow₀ (show 1 ≤ k from p)
    have t : E+1 ≤ 2*k^97000 := by rw [two_mul]; exact Nat.add_le_add le u
    apply t.trans
    have b := Nat.mul_le_mul_right (k^97000) hk
    rw [← pow_succ',show 97000 + 1 = 97001 from rfl] at b
    exact b
  have b : 256 ≤ k ^ 8 := (show 256 ≤ (2:ℕ)^8 from le_rfl).trans (Nat.pow_le_pow_left hk _)
  have f : halvings E + 1 ≤ 256 * (E+1)^2 := by
    unfold halvings
    have h : 0 < (E+1)^2 := by positivity
    omega
  calc
    _ ≤ (E+1) * (256 * (E+1)^2) := Nat.mul_le_mul_left _ f
    _ = 256 * (E+1)^3 := by ring
    _ ≤ k^8 * (k^97001)^3 := Nat.mul_le_mul b (Nat.pow_le_pow_left a 3)
    _ = _ := by rw [← pow_mul,← pow_add]

theorem costs {E n P F : ℕ} (hp : P ≤ 2^E) (hf : F ≤ P)
    (le : (E+1)*(halvings E + 1) ≤ n) :
    normalC E ≤ (2:ℝ)^n ∧ F * P^(halvings E) ≤ 2^n := by
  constructor
  · apply (normalC_le_pow E).trans
    apply two_pow_mono
    apply le_trans _ le
    have e : (3+35*E)*E ≤ halvings E := by unfold halvings; nlinarith
    exact (e.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  calc
    _ ≤ 2^E * (2^E)^(halvings E) :=
      Nat.mul_le_mul (hf.trans hp) (Nat.pow_le_pow_left hp _)
    _ = 2^(E*(halvings E+1)) := by rw [pow_mul,pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right _ (Nat.le_succ E)).trans le)

end Local.Chart

namespace Local.Paths

theorem density_le_packing (K : ℝ) : densityCount K (1/1000) ≤ packingCount K :=
  Nat.le_mul_of_pos_left _ (H_pos K)

theorem Regular.explicit_preimage {G : Type} {L : Local G} {K : ℝ} {A : Finset G}
    (h : L.Approximate K A) (R : Regular L A K)
    {r j p : ℕ} {c a : ℝ} (pos : 0 < a) (le : a ≤ 1) {B : Finset R.Class}
    (norm : (R.quotient h).Normal B r r c)
    (ball : ∀ q, (R.chart h).d q ≤ a → q ∈ B)
    (pack : (R.chart h).HalfPacking p) (scale : (1/1000:ℝ)/2^j ≤ a) :
    ∃ P : Finset G, P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      A.card ≤ densityCount K (1/1000) * p^j * P.card ∧ CosetNormal L P r r c := by
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset]
  have sub : R.inner (a/10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q,ball _ (R.ball_size_le h le q)⟩
  exact ⟨P,⟨L.e,sub (R.unit h (by positivity))⟩,
    fun x hx => ((mem x).mp hx).1.1.1,R.covered_density h pack j scale sub,
    R.Class,R.quotientData h,B,norm,mem⟩

end Local.Paths

/-- Theorem 1.1 with the explicit rank, step, size and normality bounds. -/
theorem theorem11 : BGT.Theorem11 := by
  intro K hK k G L A h
  let p := packingCount K
  let E := Nat.clog 2 p
  let a := cutoff E p / growth E
  have pos : 0 < a := div_pos (cutoff_pos _ _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (cutoff_pos E p).le (growth_one E)).trans
    ((min_le_left _ _).trans ((limit_small E p).trans (by norm_num)))
  have hp : p ≤ 2^E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r,hr,B,norm,ball⟩ :=
    normal_exists (packingCount_pos K) ((R.chart h).dyadic_clog half)
  obtain ⟨P,ne,sub,size,coset⟩ :=
    R.explicit_preimage h pos le norm ball half (scale_reached hp)
  have hk : 2 ≤ k := le_max_left _ _
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have rank := packing_exponent K
  rw [show max 2 ⌈K⌉₊ = k from rfl] at rank
  have bound : r ≤ k^1300000 := by
    apply (hr.trans rank).trans
    apply pow_le_pow_right₀ (show 1 ≤ k from kp)
    decide
  have exp := total_exponent hk rank
  have total : (E+1)*(halvings E+1) ≤ k^10000000 := by
    apply exp.trans
    apply pow_le_pow_right₀ (show 1 ≤ k from kp)
    decide
  obtain ⟨normal,size_le⟩ := costs hp (density_le_packing K) total
  refine ⟨P,r,r,normalC E,ne,sub,?_,bound,bound,normal,coset⟩
  exact_mod_cast size.trans (Nat.mul_le_mul_right P.card size_le)

end BGT
