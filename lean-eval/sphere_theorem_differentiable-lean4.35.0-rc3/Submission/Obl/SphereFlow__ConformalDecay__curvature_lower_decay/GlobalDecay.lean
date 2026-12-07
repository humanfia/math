import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.SpatialControl
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Assembly

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Exponential upper decay of the time derivative on a global trajectory. -/
theorem SmoothTrajectory.global_upper_decay
    {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {k : ℝ} {w : ℝ → M → ℝ}
    (hw : SmoothTrajectory g₀ cov k ⊤ w) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (hk : 0 < k) (hK : PositiveInitialCurvature g₀ cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hnorm : PoissonNormalization g₀ cov v k)
    {A r : ℝ} (hr : 0 < r) (hneg : OneSidedDecay A r ⊤ w) :
    ∃ B q : ℝ, 0 < q ∧ ∀ t : ℝ, 0 < t → ∀ x d,
      HasDerivAt (fun s => w s x) d t → d ≤ B * Real.exp (-(q * t)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, hfin, hne, hμ, hdensity⟩ :=
    exists_geometric_laplacian_measure g₀ hdim hg cov hcov htor hmet
  have := hfin
  have hbound := hw.uniform_conformal_bound hdim hg hcov htor hmet hk.le hK μ hμ hdensity hv hnorm hr hneg
  obtain ⟨L, c, hL, hc, hspatial⟩ := hw.late_spatial_control hdim hg hcov htor hmet μ hdensity hbound
  let B₀ := max 1 (8 * (L + k + 1) ^ 2 * (|A| * μ.real univ) / c)
  let B := max B₀ (k * Real.exp (r / 3))
  refine ⟨B, r / 3, by positivity, ?_⟩
  intro t ht x d hd
  have htop : (t : WithTop ℝ) < (⊤ : WithTop ℝ) := WithTop.coe_lt_top _
  by_cases ht1 : 1 ≤ t
  · obtain ⟨hρ, huρ, hmass, hmean⟩ := hw.conservation hdim μ hμ hv hnorm ht htop
    have hub : ∀ y, Dw w t y ≤ k := fun y =>
      (deriv_lt_of_flow g₀ hdim cov k hK ⊤ w hw.smooth hw.initial hw.evolution
        t ht htop y _ (hw.hasDerivAt hdim ht htop y)).le
    have hh := pointwise_decay_of_weighted_bounds hρ huρ (fun y => (Real.exp_pos _).le)
      hL hk.le hc hub (hspatial t ht1) hmass hmean
      (fun y => hneg t ht htop y _ (hw.hasDerivAt hdim ht htop y)) x
    rw [← hd.unique (hw.hasDerivAt hdim ht htop x)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hdk := (deriv_lt_of_flow g₀ hdim cov k hK ⊤ w hw.smooth hw.initial hw.evolution
      t ht htop x d hd).le
    have he : 1 ≤ Real.exp ((r / 3) * (1 - t)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by linarith))
    calc
      d ≤ k := hdk
      _ ≤ k * Real.exp ((r / 3) * (1 - t)) := le_mul_of_one_le_right hk.le he
      _ = (k * Real.exp (r / 3)) * Real.exp (-((r / 3) * t)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ B * Real.exp (-((r / 3) * t)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
