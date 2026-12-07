import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowScalarProfile
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ProfileReduction

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

/-- Transfer the scalar rate to any sectional quantity with the preserved sublinear defect. -/
theorem sectional_rate_of_scalar_rate {r S K c d ε B P p γ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (hp : 0 ≤ p) (hγp : γ ≤ 1 - p)
    (hupper : r * S ≤ B) (hscalar : |r * S - 1 / c| ≤ P * r ^ γ)
    (hdefect : |K - S / d| ≤ ε * S ^ p) :
    |r * K - (1 / c) / d| ≤ (ε * B ^ p + P / d) * r ^ γ := by
  have herror := sublinear_sectional_rate hr hB hS hε hp hupper
  have hpw := Real.rpow_le_rpow_of_exponent_ge hr hr1 hγp
  have herror' : r * |K - S / d| ≤ ε * B ^ p * r ^ γ := by
    calc
      _ ≤ r * (ε * S ^ p) := mul_le_mul_of_nonneg_left hdefect hr.le
      _ ≤ (ε * B ^ p) * r ^ (1 - p) := herror
      _ ≤ (ε * B ^ p) * r ^ γ := mul_le_mul_of_nonneg_left hpw (by positivity)
  have hs := div_le_div_of_nonneg_right hscalar hd.le
  have heq : r * K - (1 / c) / d = r * (K - S / d) + (r * S - 1 / c) / d := by ring
  calc
    _ = |r * (K - S / d) + (r * S - 1 / c) / d| := congrArg abs heq
    _ ≤ |r * (K - S / d)| + |(r * S - 1 / c) / d| := abs_add_le _ _
    _ = r * |K - S / d| + |r * S - 1 / c| / d := by
      rw [abs_mul, abs_of_pos hr, abs_div, abs_of_pos hd]
    _ ≤ (ε * B ^ p) * r ^ γ + (P * r ^ γ) / d := add_le_add herror' hs
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The sectional curvature has the canonical extinction profile on a final time interval. -/
theorem pinched_flow_sectional_tail
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B) :
    ∃ a ∈ Ico 0 T, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
      ∀ t ∈ Ico a T, ∀ x (u v : TangentSpace I x),
        (g t).inner x u u = 1 → (g t).inner x v v = 1 → (g t).inner x u v = 0 →
        |(T - t) * (g t).inner x (R t x u v v) u - 1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))| ≤
          P * (T - t) ^ γ := by
  obtain ⟨a, ha, ha1, γ, hγ, hγp, B, P, hB, hP, hprofile⟩ :=
    pinched_flow_scalar_profile h121 h122 hn hε hε1 hsmall hF hpinch hblow
  let n : ℝ := Module.finrank ℝ E
  have hnR : 3 ≤ n := by
    change (3 : ℝ) ≤ Module.finrank ℝ E
    exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  let d := n * (n - 1)
  have hd : 0 < d := mul_pos hn0 hn1
  let p := pinchingExponent (Module.finrank ℝ E) / 2
  have hp : 0 ≤ p := by dsimp [p]; exact div_nonneg (pinchingExponent_bounds hn).1.le (by norm_num)
  have hconst : (1 / (2 / n)) / d = 1 / (2 * (n - 1)) := by
    dsimp [d]
    field_simp
  refine ⟨a, ha, ε * B ^ p + P / d + 1, γ, by positivity, hγ, ?_⟩
  intro t ht x u v huu hvv huv
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hS := (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t ht0) x).1
  have hsec := (pointPowerPinching_sectional_estimates hn hε hε1 (g t) (R t)
    (hpinch t ht0) x u v huu hvv huv).1
  have hrate := sectional_rate_of_scalar_rate hr (by linarith [ht.1]) hd hε hB.le
    (zero_le_one.trans hS) hp hγp (hprofile t ht x).1 (hprofile t ht x).2 hsec
  rw [hconst] at hrate
  exact hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le γ))

variable [ConnectedSpace M]

/-- Extend the terminal estimate across the compact initial part of the flow. -/
theorem pinched_flow_canonical_profile
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B) :
    CanonicalExtinctionProfile T g D := by
  obtain ⟨a, ha, P, γ, hP, hγ, htail⟩ :=
    pinched_flow_sectional_tail h121 h122 hn hε hε1 hsmall hF hpinch hblow
  obtain ⟨B, hB⟩ := scalar_bounded_on_initial_intervals (fun t x => scalarTrace (g t) (R t) x)
    (continuousOn_scalarTrace hF) a ha.2
  let c : ℝ := 1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))
  have hnR : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
  have hT : 0 < T := hF.pos
  have hc : 0 < c := by dsimp [c]; positivity
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let Q := (T * B' + c) / (T - a) ^ γ
  have hgap : 0 < (T - a) ^ γ := Real.rpow_pos_of_pos (sub_pos.mpr ha.2) γ
  have hQ : 0 < Q := div_pos (by positivity) hgap
  refine ⟨max P Q, γ, hP.trans_le (le_max_left _ _), hγ, ?_⟩
  intro t ht X Y hX hY x hXX hYY hXY
  rw [← (hF.flow t ht).2.2.2.1 X Y Y hX hY hY x]
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hrpow : 0 ≤ (T - t) ^ γ := Real.rpow_nonneg hr.le γ
  by_cases hta : a ≤ t
  · exact (htail t ⟨hta, ht.2⟩ x (X x) (Y x) hXX hYY hXY).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow)
  have hta : t < a := lt_of_not_ge hta
  have hsec := (pointPowerPinching_sectional_estimates hn hε hε1 (g t) (R t)
    (hpinch t ht) x (X x) (Y x) hXX hYY hXY).2.2
  have hbound : |(g t).inner x (R t x (X x) (Y x) (Y x)) (X x)| ≤ B' :=
    hsec.trans ((hB t ⟨ht.1, hta⟩ x).trans (le_max_left _ _))
  have hnum : |(T - t) * (g t).inner x (R t x (X x) (Y x) (Y x)) (X x) - c| ≤ T * B' + c := by
    calc
      _ ≤ |(T - t) * (g t).inner x (R t x (X x) (Y x) (Y x)) (X x)| + |c| := abs_sub _ _
      _ = (T - t) * |(g t).inner x (R t x (X x) (Y x) (Y x)) (X x)| + c := by
        rw [abs_mul, abs_of_pos hr, abs_of_pos hc]
      _ ≤ (T - t) * B' + c := by
        nlinarith only [mul_le_mul_of_nonneg_left hbound hr.le]
      _ ≤ T * B' + c := by nlinarith only [mul_nonneg ht.1 hB']
  have hpw := Real.rpow_le_rpow (sub_nonneg.mpr ha.2.le) (by linarith : T - a ≤ T - t) hγ.le
  have hQeq : Q * (T - a) ^ γ = T * B' + c := div_mul_cancel₀ _ hgap.ne'
  calc
    _ ≤ T * B' + c := hnum
    _ = Q * (T - a) ^ γ := hQeq.symm
    _ ≤ Q * (T - t) ^ γ := mul_le_mul_of_nonneg_left hpw hQ.le
    _ ≤ max P Q * (T - t) ^ γ := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow

/-- Canonical extinction for every finite maximal flow in a sufficiently small preserved region. -/
theorem profile_of_power_pinching_of_geodesics
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1) :
    ProfileOfPowerPinching (I := I) (M := M) ε := by
  intro T g D R hT hF hmax hpinch
  have F := classical_FlowHyp hT hF
  have hpoint := pointPowerPinching_of_fields F hpinch
  exact pinched_flow_canonical_profile h121 h122 hn hε hε1 hsmall F hpoint
    (maximal_pinched_scalar_unbounded hn hε hε1 hT hF hmax hpoint)

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
