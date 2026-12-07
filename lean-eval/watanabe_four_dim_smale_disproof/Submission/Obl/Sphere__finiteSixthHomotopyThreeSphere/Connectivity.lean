import Mathlib

open Set Metric Module
open scoped Topology unitInterval ContDiff

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Remove zero from the image of a map in positive codimension while keeping all values
of norm at least one. -/
theorem exists_nonvanishing_eqOn (hdim : finrank ℝ E < finrank ℝ F)
    (f : E → F) (hf : Continuous f) :
    ∃ g : E → F, Continuous g ∧ (∀ x, g x ≠ 0) ∧ ∀ x, 1 ≤ ‖f x‖ → g x = f x := by
  obtain ⟨a, ha, ha_dist, _⟩ := hf.exists_contDiff_approx 1
    (ε := fun _ ↦ (1/4 : ℝ)) continuous_const (fun _ ↦ by norm_num)
  have hd := (ha.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank hdim
  obtain ⟨z, hz, hz'⟩ := hd.exists_dist_lt (0 : F) (by norm_num : (0 : ℝ) < 1/4)
  let w (x : E) : ℝ := max 0 (min 1 (2 - 2 * ‖f x‖))
  have hw (x : E) : 0 ≤ w x ∧ w x ≤ 1 :=
    ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  refine ⟨fun x ↦ f x + w x • (a x - z - f x), ?_, ?_, ?_⟩
  · dsimp [w]
    fun_prop (disch := first | exact ha.continuous | assumption)
  · intro x he
    change f x + w x • (a x - z - f x) = 0 at he
    by_cases hx : ‖f x‖ ≤ 1/2
    · have hw1 : w x = 1 := by
        simp [w, min_eq_left (show 1 ≤ 2 - 2 * ‖f x‖ by linarith)]
      rw [hw1, one_smul, add_sub_cancel] at he
      exact hz ⟨x, sub_eq_zero.mp he⟩
    · have hn : ‖w x • (a x - z - f x)‖ < 1/2 := calc
        _ = w x * ‖(a x - f x) - z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hw x).1, sub_right_comm]
        _ ≤ 1 * (‖a x - f x‖ + ‖z‖) :=
          mul_le_mul (hw x).2 (norm_sub_le ..) (norm_nonneg _) zero_le_one
        _ < 1/2 := by
          have h₁ := ha_dist x
          rw [dist_eq_norm] at h₁
          rw [dist_zero_left] at hz'
          linarith
      have hzero : w x • (a x - z - f x) = -f x := eq_neg_of_add_eq_zero_right he
      rw [hzero, norm_neg] at hn
      exact hx hn.le
  · intro x hx
    have hw0 : w x = 0 := by
      exact max_eq_left <| (min_le_right ..).trans (by linarith)
    simp [hw0]

/-- A map from a lower-dimensional parameter space into a vector space extends its
unit-norm locus to a map into the unit sphere. -/
theorem exists_sphere_extension (hdim : finrank ℝ E < finrank ℝ F)
    (f : E → F) (hf : Continuous f) :
    ∃ g : C(E, sphere (0 : F) 1), ∀ x, ‖f x‖ = 1 → (g x).val = f x := by
  obtain ⟨a, ha, hne, hagree⟩ := exists_nonvanishing_eqOn hdim f hf
  refine ⟨⟨fun x ↦ ⟨NormedSpace.normalize (a x), mem_sphere_zero_iff_norm.2
    (NormedSpace.norm_normalize (hne x))⟩, ?_⟩, ?_⟩
  · exact ((ha.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul ha).subtype_mk _
  · intro x hx
    change NormedSpace.normalize (a x) = f x
    rw [hagree x hx.ge, NormedSpace.normalize_eq_self_of_norm_eq_one hx]

/-- Homotopy groups below the dimension of a unit sphere vanish. -/
theorem subsingleton_pi_sphere_of_lt {m : ℕ} (hm : m + 1 < finrank ℝ F)
    (b : sphere (0 : F) 1) : Subsingleton (HomotopyGroup.Pi m (sphere (0 : F) 1) b) := by
  suffices h : ∀ p : GenLoop (Fin m) (sphere (0 : F) 1) b, GenLoop.Homotopic p GenLoop.const by
    refine ⟨fun a₁ a₂ ↦ Quotient.inductionOn₂ a₁ a₂ fun p q ↦ Quotient.sound ?_⟩
    exact GenLoop.Homotopic.trans (h p) (GenLoop.Homotopic.symm (h q))
  intro p
  let v (u : ℝ × (Fin m → ℝ)) : F :=
    (1 - u.1) • (p (fun i ↦ projIcc 0 1 zero_le_one (u.2 i))).val + u.1 • b.val
  have hv : Continuous v := by
    dsimp [v]
    fun_prop
  have hdim : finrank ℝ (ℝ × (Fin m → ℝ)) < finrank ℝ F := by
    simpa [finrank_prod, Nat.add_comm] using hm
  obtain ⟨g, hg⟩ := exists_sphere_extension hdim v hv
  let incl (u : I × (Fin m → I)) : ℝ × (Fin m → ℝ) := (u.1.val, fun i ↦ (u.2 i).val)
  have hv_incl (t : I) (s : Fin m → I) :
      v (incl (t, s)) = (1 - t.val) • (p s).val + t.val • b.val := by simp [v, incl]
  refine ⟨{
    toFun := fun u ↦ g (incl u)
    continuous_toFun := g.continuous.comp (by dsimp [incl]; fun_prop)
    map_zero_left := fun s ↦ Subtype.ext ?_
    map_one_left := fun s ↦ Subtype.ext ?_
    prop' := fun t s hs ↦ Subtype.ext ?_ }⟩
  · have h : v (incl (0, s)) = (p s).val := by simp [hv_incl]
    exact (hg _ (h ▸ norm_eq_of_mem_sphere (p s))).trans h
  · have h : v (incl (1, s)) = b.val := by simp [hv_incl]
    exact (hg _ (h ▸ norm_eq_of_mem_sphere b)).trans h
  · have h : v (incl (t, s)) = b.val := by
      rw [hv_incl, GenLoop.boundary p s hs, ← add_smul]
      simp
    change (g (incl (t, s))).val = (p s).val
    rw [GenLoop.boundary p s hs]
    exact (hg _ (h ▸ norm_eq_of_mem_sphere b)).trans h

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
