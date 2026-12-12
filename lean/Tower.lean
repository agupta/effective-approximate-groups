module
public import Words

@[expose] public section
noncomputable section
namespace BGT.Local.Chart
open Classical Finset
variable {G : Type} {L : Local G} {C : Chart L} {r : ℕ}

def Direction.pull (U : C.Direction) (r : ℕ) (S : ℕ → U.Q → Prop) (k : ℕ) (x : G) :=
  if k ≤ r then S k (U.pi x) else x = L.e

/-- Directions are numbered in the order used in the progression,
with the central direction last. S k consists of elements killed
after removing the directions with indices at least k. -/
inductive Tower (δ : ℝ) :
    {G : Type} → {L : Local G} → (C : Chart L) → {r : ℕ} →
      (Fin r → G) → (Fin r → ℝ) → (ℕ → G → Prop) → Prop
  | stop {G : Type} {L : Local G} (C : Chart L) (done : ∀ x, C.d x ≤ δ → x = L.e) :
    Tower δ C (Fin.elim0 : Fin 0 → G) Fin.elim0 (fun _ x => x = L.e)
  | step {G : Type} {L : Local G} {C : Chart L} (U : C.Direction)
      (small : C.d U.u ≤ δ) {r : ℕ} {g : Fin r → U.Q} {m : Fin r → ℝ}
      {S : ℕ → U.Q → Prop} (prev : Tower δ U.nextChart g m S) :
    Tower δ C (U.liftGen g) (snoc m (C.d U.u)) (U.pull r S)

def limit : ℕ → ℕ → ℝ
  | 0, P => min (1/10000) (1/(100*((P:ℝ)+1)))
  | D+1, P => min (1/10000) (limit D (P*(2^8)^(D+1)))

theorem limit_pos (D P : ℕ) : 0 < limit D P := by
  induction D generalizing P with
  | zero => rw [limit]; positivity
  | succ D ih => rw [limit]; exact lt_min (by norm_num) (ih _)

theorem limit_small (D P : ℕ) : limit D P ≤ 1/10000 := by
  cases D <;> rw [limit] <;> exact min_le_left _ _

def growth (r : ℕ) : ℝ := 10000000000^r

theorem growth_succ (n : ℕ) : growth (n+1) = 10000000000 * growth n := pow_succ' _ _
theorem growth_one (n : ℕ) : 1 ≤ growth n := one_le_pow₀ (by norm_num)
theorem growth_pos (n : ℕ) : 0 < growth n := zero_lt_one.trans_le (growth_one _)
theorem growth_mono {n k : ℕ} (le : k ≤ n) : growth k ≤ growth n :=
  pow_le_pow_right₀ (by norm_num) le

namespace Tower
variable {δ : ℝ} {g : Fin r → G} {m : Fin r → ℝ} {S : ℕ → G → Prop}

theorem construct {D P : ℕ} (hp : 0 < P) (pack : C.Packing D P) (le : δ ≤ limit D P) :
    ∃ r ≤ D, ∃ g : Fin r → G, ∃ m S, Tower δ C g m S := by
  induction D generalizing G P with
  | zero =>
    refine ⟨0,le_rfl,_,_,_,Tower.stop C ?_⟩
    intro x hx
    by_contra ne
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    have e := (le_div_iff₀ (by positivity)).mp le.2
    have b := mul_le_mul_of_nonneg_left (hu.trans hx) (Nat.cast_nonneg (α := ℝ) P)
    linarith only [e,b,U.base pack,U.pos,hu,hx]
  | succ D ih =>
    by_cases done : ∀ x, C.d x ≤ δ → x = L.e
    · exact ⟨0,by omega,_,_,_,Tower.stop C done⟩
    push Not at done
    obtain ⟨x,hx,ne⟩ := done
    obtain ⟨U,hu⟩ := direction_of_small C ne (hx.trans (le.trans (limit_small _ _)))
    rw [limit,le_min_iff] at le
    obtain ⟨r,hr,g,m,S,t⟩ := ih (by positivity) (U.drop hp pack) le.2
    exact ⟨r+1,by omega,_,_,_,Tower.step U (hu.trans hx) t⟩

theorem weights (T : Tower δ C g m S) :
    ∀ i, 0 < m i ∧ m i ≤ δ ∧ C.d (g i) ≤ m i := by
  induction T with
  | stop => exact fun i => Fin.elim0 i
  | @step G L C U small r g m S prev ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [snoc,U.pos,small]
    simp only [snoc,Fin.snoc_castSucc,U.lift_cast]
    exact ⟨(ih j).1,(ih j).2.1,(U.lift_length g j).trans (ih j).2.2⟩

theorem pos (T : Tower δ C g m S) (i : Fin r) : 0 < m i := (T.weights i).1
theorem le (T : Tower δ C g m S) (i : Fin r) : m i ≤ δ := (T.weights i).2.1
theorem gen (T : Tower δ C g m S) (i : Fin r) : C.d (g i) ≤ m i := (T.weights i).2.2

theorem unit (T : Tower δ C g m S) : ∀ k, S k L.e := by
  induction T with
  | stop => exact fun _ => rfl
  | step U _ _ ih =>
    intro k
    unfold Direction.pull
    split
    · exact ih k
    rfl

theorem tiny (T : Tower δ C g m S) (cut : δ ≤ 1/10000) :
    ∀ x, growth r * C.d x ≤ δ → S 0 x := by
  induction T with
  | stop C done =>
    intro x hx
    exact done x (by simpa [growth] using hx)
  | @step G L C U small r g m S prev ih =>
    intro x hx
    rw [Direction.pull,if_pos (Nat.zero_le _)]
    have nx := C.nn x
    have b := le_mul_of_one_le_left nx (growth_one (r+1))
    have p : C.d x ≤ 1/10000 := b.trans (hx.trans cut)
    apply ih
    rw [growth_succ] at hx
    change growth r * U.norm (U.pi x) ≤ _
    exact (mul_le_mul_of_nonneg_left (U.norm_pi p) (growth_pos _).le).trans
      (by linarith only [hx,mul_nonneg (growth_pos r).le nx])

end Tower
end BGT.Local.Chart
