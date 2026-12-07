import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowSpatial
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ExtinctionAlgebra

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

/-- The preserved curvature region gives two-sided scalar Type-I bounds. -/
theorem pinched_flow_typeI
    (hclose : StaticClosing I M) (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B) :
    ∃ a ∈ Ico 0 T, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ t ∈ Ico a T, ∀ x, A ≤ (T - t) * scalarTrace (g t) (R t) x ∧
        (T - t) * scalarTrace (g t) (R t) x ≤ B := by
  obtain ⟨a, ha, hratio⟩ := pinched_flow_spatial_ratio hclose hn hε hε1 hsmall hF hpinch hblow
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  let c : ℝ := 2 / Module.finrank ℝ E
  let C : ℝ := c + 2 * Module.finrank ℝ E * ε ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨a, ha, 1 / (2 * C), 2 / c, by positivity, by positivity, ?_⟩
  apply scalar_typeI_of_comparison (fun t x => scalarTrace (g t) (R t) x) hc hC ha
    (continuousOn_scalarTrace hF) ?_ ?_ ?_ hblow hratio
  · intro t ht x
    exact lt_of_lt_of_le zero_lt_one (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht) x).1
  · intro t ht x hx
    obtain ⟨d, hd, hb⟩ := scalar_minimum_lower hF (by omega) ht x hx
    exact ⟨d, hd.hasDerivWithinAt, hb⟩
  · intro t ht x hx
    obtain ⟨d, hd, hb⟩ := pinched_scalar_maximum_coarse hn hF hpinch ht x hx
    exact ⟨d, hd.hasDerivWithinAt, hb⟩

/-- Quantitative scalar oscillation from the gradient power and the Type-I scale. -/
theorem pinched_flow_scaled_oscillation
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    {a A B C q : ℝ} (ha : a ∈ Ico 0 T) (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (hq : 0 ≤ q)
    (htype : ∀ t ∈ Ico a T, ∀ x, A ≤ (T - t) * scalarTrace (g t) (R t) x ∧
      (T - t) * scalarTrace (g t) (R t) x ≤ B)
    (hgrad : ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        C * scalarTrace (g t) (R t) x ^ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico a T, ∀ x y,
      |(T - t) * (scalarTrace (g t) (R t) x - scalarTrace (g t) (R t) y)| ≤
        K * (T - t) ^ ((3 - q) / 2) := by
  let c : ℝ := 2 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))
  have hc : 0 < c := mul_pos (by norm_num) (round_denominator_pos (by omega))
  let k : ℝ := A / c
  have hk : 0 < k := div_pos hA hc
  refine ⟨Real.sqrt ((C * Real.pi ^ 2) * B ^ q / k), Real.sqrt_nonneg _, ?_⟩
  intro t ht x y
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hS : ∀ z, 0 < scalarTrace (g t) (R t) z := fun z =>
    lt_of_lt_of_le zero_lt_one (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht0) z).1
  have hosc := sectional_gradient_oscillation h121 h122 (by omega) (g t) (D t)
    (scalarTrace (g t) (R t)) (div_pos hk hr)
    (show 0 ≤ C * (B / (T - t)) ^ q by positivity)
    (flow_metric_pairing_smooth hF ht0) (hF.flow t ht0).2.1 (hF.flow t ht0).2.2.1
    (flow_scalar_slice_smooth hF ht0)
    (by
      intro X Y hX hY z hXX hYY hXY
      have hs := (pointPowerPinching_sectional_estimates hn hε hε1 (g t) (R t)
        (hpinch t ht0) z (X z) (Y z) hXX hYY hXY).2.1
      have hlo : A / (T - t) ≤ scalarTrace (g t) (R t) z :=
        (div_le_iff₀ hr).mpr (by simpa [mul_comm] using (htype t ht z).1)
      have hdiv := div_le_div_of_nonneg_right hlo hc.le
      have hks : k / (T - t) ≤ scalarTrace (g t) (R t) z / c := by
        simpa only [k, div_div, mul_comm] using hdiv
      rw [(hF.flow t ht0).2.2.2.1 X Y Y hX hY hY z] at hs
      exact hks.trans hs)
    (by
      intro z v hv
      have hup : scalarTrace (g t) (R t) z ≤ B / (T - t) :=
        (le_div_iff₀ hr).mpr (by simpa [mul_comm] using (htype t ht z).2)
      exact (scalar_direction_sq_le_gradientSq (g t) (scalarTrace (g t) (R t)) z v hv).trans
        ((hgrad t ht0 z).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hS z).le hup hq) hC))) y x
  apply scaled_oscillation_bound hr hk (mul_nonneg hC (sq_nonneg Real.pi)) hB.le
  nlinarith only [hosc]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
