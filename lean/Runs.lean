module
public import Probe

@[expose] public section
noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Classical
variable {G : Type} {L : Local G} {A : Finset G} {K : ℝ} {S : Set G}

theorem product_val {w : List G} {z : G} (p : L.Product w z) : L.val w = z := by
  induction w generalizing z with
  | nil => exact (p.nil L).symm
  | cons a w ih =>
    obtain ⟨b,c,hb,hc,m⟩ := p.cut L [a] w rfl
    rw [hb.single L,← ih hc] at m
    exact L.total_eq m

variable (h : L.Approximate K A)
include h

theorem total_mul {x y : G} {i j : ℕ} (hx : x ∈ L.power A i)
    (hy : y ∈ L.power A j) (len : i+j ≤ 200) : L.mul x y (L.total x y) := by
  obtain ⟨z,_,p⟩ := join h hx hy len
  rwa [L.total_eq p]

/-- A bound for the right fold on short words supplies all interval
products and all their splits, regardless of the number of letters. -/
theorem controlled_product {n : ℕ}
    (small : ∀ w : List G, w.length ≤ n → (∀ a ∈ w, a ∈ S) → L.val w ∈ L.power A 4)
    {w : List G} (len : w.length ≤ n) (mem : ∀ a ∈ w, a ∈ S) :
    L.Product w (L.val w) := by
  have split (b c : List G) (l : b.length+c.length ≤ n)
      (mb : ∀ a ∈ b, a ∈ S) (mc : ∀ a ∈ c, a ∈ S) :
      L.mul (L.val b) (L.val c) (L.val (b++c)) := by
    induction b with
    | nil => exact L.left _
    | cons x b ih =>
      rw [List.length_cons] at l
      have mx := mb x (by simp)
      have mt := fun a (ha : a ∈ b) => mb a (by simp [ha])
      have hx := small [x] (by simp; omega) (by simpa using mx)
      rw [show L.val [x] = x from L.total_eq (L.right _)] at hx
      have hb := small b (by omega) mt
      have hc := small c (by omega) mc
      have xb := total_mul h hx hb (by decide)
      have hxb := small (x::b) (by simp; omega) mb
      have hbc := small (b++c) (by rw [List.length_append]; omega)
        (fun a ha => (List.mem_append.mp ha).elim (mt a) (mc a))
      have q := total_mul h hxb hc (by decide)
      have r := total_mul h hx hbc (by decide)
      have e := L.assoc xb (ih (by omega) mt) q r
      rw [e] at q
      exact q
  refine ⟨L.val,rfl,fun x => L.total_eq (L.right _),rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [List.length_append] at len
  exact split b c (by omega) (fun x hx => mem x (by simp [hx]))
    (fun x hx => mem x (by simp [hx]))

theorem run_of_values {g : G} {j : ℕ} (small : S ⊆ L.power A 4)
    (p : ∀ i, 1 ≤ i → i ≤ j → L.val (List.replicate i g) ∈ S) :
    Run L S g j := by
  intro i hi le
  refine ⟨_,p i hi le,controlled_product h (S := {g}) (n := j) ?_ (by simpa) ?_⟩
  · intro w len mem
    by_cases hw : w = []
    · subst w
      exact identity_mem h 4 (by decide) (by decide)
    have e : w = List.replicate w.length g := by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using mem w[k] (List.getElem_mem hk)
    rw [e]
    exact small (p _ (List.length_pos_of_ne_nil hw) len)
  · intro a ha
    exact (List.mem_replicate.mp ha).2

variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

/-- Telescope a single probe along the right folds. Detection at each
stage keeps every intermediate point in the fourfold domain. -/
theorem probe_run (hK : 1 ≤ K) (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {c : ℝ} (hc : 0 ≤ c) (p : Probe σ c)
    {j : ℕ} (cost : (j:ℝ)*c ≤ ((H K:ℝ)^20)⁻¹) : Run L (shifts L A K) g j := by
  apply run_of_values h (fun _ hz => hz.1)
  have aux (i : ℕ) (le : i ≤ j) :
      let z := L.val (List.replicate i g)
      z ∈ shifts L A K ∧ ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧ Probe τ (i*c) := by
    induction i with
    | zero =>
      have e : Extends (L.e) (1 : Equiv.Perm (Window L A)) := fun _ _ => L.left _
      have b : Probe (1 : Equiv.Perm (Window L A)) (0*c) := by
        intro x _
        simp [normSq,delta]
      simp only [List.replicate_zero,Nat.cast_zero]
      exact ⟨probe_shift h hK e (by positivity) (by rw [zero_mul]; positivity) b,1,e,b⟩
    | succ i ih =>
      obtain ⟨hz,τ,et,q⟩ := ih (by omega)
      have m := total_mul h hg hz.1 (by decide)
      have sy := joined h hg hz.1 (by decide) m
      obtain ⟨π,ep⟩ := extend_shift h (pad h sy (n := 12) (by decide) (by decide))
      have r := probe_mul h (pad h hz.1 (by decide) (by decide)) ext et ep m hc
        (by positivity) p q
      rw [show c+(i:ℝ)*c = (↑(i+1:ℕ):ℝ)*c by push_cast; ring] at r
      have b : (↑(i+1:ℕ):ℝ)*c ≤ ((H K:ℝ)^20)⁻¹ :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hc).trans cost
      rw [List.replicate_succ]
      exact ⟨probe_shift h hK ep (by positivity) b r,π,ep,r⟩
  exact fun i _ le => (aux i le).1

theorem cell_runs (hK : 1 ≤ K) {D j : ℕ} (hd : 0 < D)
    (cost : (j:ℝ)*(5*(D:ℝ)⁻¹) ≤ ((H K:ℝ)^20)⁻¹) :
    ∃ F ⊆ A, A.card ≤ cellCount (H K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        Run L (shifts L A K) g j ∧
        ∀ π : Equiv.Perm (Window L A), Extends g π →
        ∀ x, Supported 36 x →
          normSq (delta π (L.kernel A *ᵥ x)) ≤ (5*(D:ℝ)⁻¹)^2 * normSq x := by
  obtain ⟨F,sub,size,close⟩ := kernel_cell h hK hd
  refine ⟨F,sub,size,?_⟩
  intro s hs t ht v m
  have hv := pad h (joined h (letter (sub hs) h) (letter (h.1.2 t (sub ht)) h)
    (by decide) m) (n := 4) (by decide) (by decide)
  obtain ⟨τ,et⟩ := extend_shift h (pad h hv (n := 12) (by decide) (by decide))
  have b := close s hs t ht v m
  exact ⟨probe_run h hK hv et (by positivity) (fun x sx => b τ et x
    (fun i nz => pad h (sx i nz) (by decide) (by decide))) cost,b⟩

end BGT.Local.Paths
