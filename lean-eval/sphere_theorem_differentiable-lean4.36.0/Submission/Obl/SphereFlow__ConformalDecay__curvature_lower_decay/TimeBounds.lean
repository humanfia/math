import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Trajectory

/-!
# Bounds for the conformal factor from its time derivative

The one-sided exponential estimate gives a uniform lower bound for `w`.
Curvature positivity gives the upper bound `w(t,x) ≤ kt` on finite intervals.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

/-- Integration of an exponentially decaying lower derivative bound, allowing
only continuity at the left endpoint. -/
theorem lower_bound_of_deriv_exp {f : ℝ → ℝ} {A r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ -(A * Real.exp (-(r * s))) ≤ d) :
    -(|A| / r) ≤ f t := by
  let F : ℝ → ℝ := fun s => f s + (|A| / r) * (1 - Real.exp (-(r * s)))
  have hFc : ContinuousOn F (Icc 0 t) := hf.add
    (continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).continuousOn
  have hFd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt F d s ∧ 0 ≤ d := by
    intro s hs
    obtain ⟨d, hds, hbound⟩ := hd s hs
    have he := (((hasDerivAt_id s).const_mul r).neg.exp.const_sub 1).const_mul (|A| / r)
    have hsum : HasDerivAt F (d + |A| * Real.exp (-(r * s))) s := by
      convert hds.add he using 1
      · ext z; rfl
      · dsimp
        field_simp
    refine ⟨_, hsum, ?_⟩
    have habs := mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos (-(r * s))).le
    linarith
  have hmono : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hFc
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, -⟩ := hFd s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, hd0⟩ := hFd s hs
      simpa [hd.deriv] using hd0
  have h0t := hmono (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩) ⟨ht, le_rfl⟩ ht
  have hF0 : F 0 = 0 := by simp [F, hf0]
  rw [hF0] at h0t
  have hpos : 0 ≤ (|A| / r) * Real.exp (-(r * t)) := by positivity
  dsimp [F] at h0t
  linarith

/-- Integration of a constant upper derivative bound. -/
theorem upper_bound_of_deriv_const {f : ℝ → ℝ} {k t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ d ≤ k) : f t ≤ k * t := by
  let F : ℝ → ℝ := fun s => f s - k * s
  have hFc : ContinuousOn F (Icc 0 t) := hf.sub (continuous_const.mul continuous_id).continuousOn
  have hFd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt F d s ∧ d ≤ 0 := by
    intro s hs
    obtain ⟨d, hds, hbound⟩ := hd s hs
    refine ⟨d - k, ?_, by linarith⟩
    convert hds.sub ((hasDerivAt_id s).const_mul k) using 1
    · ext z; rfl
    · simp
  have hanti : AntitoneOn F (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hFc
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, -⟩ := hFd s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, hd0⟩ := hFd s hs
      simpa [hd.deriv] using hd0
  have h0t := hanti (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩) ⟨ht, le_rfl⟩ ht
  simpa [F, hf0, sub_nonpos] using h0t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]
  {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {k : ℝ} {T : WithTop ℝ} {w : ℝ → M → ℝ}

/-- A trajectory with the upper curvature bound has a uniformly bounded below
conformal factor; its upper bound on a finite time interval is linear in time. -/
theorem SmoothTrajectory.conformal_factor_bounds (hw : SmoothTrajectory g₀ cov k T w)
    (hdim : Module.finrank ℝ E = 2) (hK : PositiveInitialCurvature g₀ cov)
    {A r : ℝ} (hr : 0 < r)
    (hneg : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ x d,
      HasDerivAt (fun s => w s x) d t → -(A * Real.exp (-(r * t))) ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (htT : (t : WithTop ℝ) < T) (x : M) :
    -(|A| / r) ≤ w t x ∧ w t x ≤ k * t := by
  have hct : ContinuousOn (fun s => w s x) (Icc 0 t) :=
    hw.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt htT⟩)
  have hsT : ∀ s ∈ Ioo 0 t, (s : WithTop ℝ) < T :=
    fun s hs => (WithTop.coe_lt_coe.mpr hs.2).trans htT
  refine ⟨lower_bound_of_deriv_exp hr ht hct (hw.initial x) ?_,
    upper_bound_of_deriv_const ht hct (hw.initial x) ?_⟩
  · intro s hs
    have hd := hw.hasDerivAt hdim hs.1 (hsT s hs) x
    exact ⟨_, hd, hneg s hs.1 (hsT s hs) x _ hd⟩
  · intro s hs
    have hd := hw.hasDerivAt hdim hs.1 (hsT s hs) x
    exact ⟨_, hd, (deriv_lt_of_flow g₀ hdim cov k hK T w hw.smooth hw.initial hw.evolution
      s hs.1 (hsT s hs) x _ hd).le⟩

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
