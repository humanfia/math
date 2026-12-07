import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowScalar
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.SpatialComparison
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarComparison

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Small scalar gradients and positive sectional curvature give a uniform spatial ratio
near the finite maximal time. -/
theorem pinched_flow_spatial_ratio
    (hclose : StaticClosing I M) (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B) :
    ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x y,
      scalarTrace (g t) (R t) x ≤ 2 * scalarTrace (g t) (R t) y := by
  let S : ℝ → M → ℝ := fun t x => scalarTrace (g t) (R t) x
  let G : ℝ → M → ℝ := fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x
  have hS : ∀ t ∈ Ico 0 T, ∀ x, 1 ≤ S t x :=
    fun t ht x => (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht) x).1
  have hSpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x := fun t ht x => lt_of_lt_of_le zero_lt_one (hS t ht x)
  have hcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) :=
    continuousOn_scalarTrace hF
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  let cmax : ℝ := 2 / Module.finrank ℝ E + 2 * Module.finrank ℝ E * ε ^ 2
  have hcmax : 0 < cmax := by dsimp [cmax]; positivity
  have hmax : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ d ≤ cmax * S t x ^ 2 := by
    intro t ht x hx
    obtain ⟨d, hd, hb⟩ := pinched_scalar_maximum_coarse hn hF hpinch ht x hx
    exact ⟨d, hd.hasDerivWithinAt, hb⟩
  have hlarge := scalar_maxima_eventually_large S hF.pos hcmax
    (fun t ht x hx => scalar_maximum_lower_rate S hcmax hcont hSpos hmax hblow ht x hx)
  obtain ⟨C, hC, hG⟩ := powerPinching_flow_gradient hn hε (by linarith) hsmall hF hpinch
  have hp := pinchingExponent_bounds hn
  let c : ℝ := 1 / (2 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)))
  have hc : 0 < c := by dsimp [c]; exact one_div_pos.mpr (mul_pos (by norm_num) (round_denominator_pos (by omega)))
  obtain ⟨η, hη, hstatic⟩ := hclose (c / 2) (1 / 2) (by positivity) (by norm_num)
  obtain ⟨a, ha, hgrad⟩ := power_gradient_eventually_relative S G hC.le
    (by linarith : 0 ≤ 3 - 3 * (2 - pinchingExponent (Module.finrank ℝ E)) / 4)
    (by linarith : 3 - 3 * (2 - pinchingExponent (Module.finrank ℝ E)) / 4 < 3) hS hlarge hG η hη
  refine ⟨a, ha, ?_⟩
  intro t ht x y
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hsm := flow_scalar_slice_smooth hF ht0
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hsm.continuous.continuousOn
  have hmax₀ : ∀ z, S t z ≤ S t x₀ := fun z => hx₀ (mem_univ z)
  have hlow : (1 - 1 / 2 : ℝ) * S t x₀ ≤ S t y := by
    apply hstatic (g t) (D t) (S t) (flow_metric_pairing_smooth hF ht0)
      (hF.flow t ht0).2.1 (hF.flow t ht0).2.2.1 hsm (hSpos t ht0) x₀ hmax₀
    · intro z hz X Y hX hY hXX hYY hXY
      have hs := (pointPowerPinching_sectional_estimates hn hε hε1 (g t) (R t)
        (hpinch t ht0) z (X z) (Y z) hXX hYY hXY).2.1
      have hcs : c * S t z ≤ (g t).inner z (R t z (X z) (Y z) (Y z)) (X z) := by
        simpa only [c, S, one_div_mul_eq_div] using hs
      have hm := mul_le_mul_of_nonneg_left hz hc.le
      rw [(hF.flow t ht0).2.2.2.1 X Y Y hX hY hY z] at hcs
      nlinarith only [hcs, hm]
    · intro z v hv
      exact (scalar_direction_sq_le_gradientSq (g t) (S t) z v hv).trans
        (hgrad t ht x₀ hmax₀ z)
  have hx := hmax₀ x
  change S t x ≤ 2 * S t y
  nlinarith only [hlow, hx]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
