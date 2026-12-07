import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.PinchingSectional
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarExtrema
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.Singularity

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

set_option maxHeartbeats 800000

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching
open Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The scalar maximum has a subquadratic error over the round Riccati equation. -/
theorem pinched_scalar_maximum_power
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) :
    ∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      d ≤ (2 / Module.finrank ℝ E : ℝ) * scalarTrace (g t) (R t) x ^ 2 +
        (2 * Module.finrank ℝ E * ε ^ 2) *
          scalarTrace (g t) (R t) x ^ pinchingExponent (Module.finrank ℝ E) := by
  obtain ⟨d, hd, hb⟩ := scalar_maximum_upper hF (by omega) ht x hmax
  have hU := (pointPowerPinching_scalar_ricci hn (g t) (R t)
    (hpinch t (Ioo_subset_Ico_self ht)) x).2
  exact ⟨d, hd, by nlinarith only [hb, hU]⟩

/-- A fixed quadratic upper inequality suffices for the first blow-up comparison. -/
theorem pinched_scalar_maximum_coarse
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) :
    ∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      d ≤ (2 / Module.finrank ℝ E + 2 * Module.finrank ℝ E * ε ^ 2 : ℝ) *
        scalarTrace (g t) (R t) x ^ 2 := by
  obtain ⟨d, hd, hb⟩ := pinched_scalar_maximum_power hn hF hpinch ht x hmax
  have hS := (pointPowerPinching_scalar_ricci hn (g t) (R t)
    (hpinch t (Ioo_subset_Ico_self ht)) x).1
  have hp := pinchingExponent_bounds hn
  have hpw : scalarTrace (g t) (R t) x ^ pinchingExponent (Module.finrank ℝ E) ≤
      scalarTrace (g t) (R t) x ^ (2 : ℕ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hS hp.2.le
  have hm := mul_le_mul_of_nonneg_left hpw
    (show 0 ≤ (2 * Module.finrank ℝ E * ε ^ 2 : ℝ) by positivity)
  exact ⟨d, hd, by nlinarith only [hb, hm]⟩

/-- Smooth pairings on each metric slice of the flow. -/
theorem flow_metric_pairing_smooth (hF : FlowHyp T g D R) {t : ℝ} (ht : t ∈ Ico 0 T)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => (g t).inner x (X x) (Y x)) := by
  have h := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_pairing_smooth
    g (Ico 0 T) hF.smooth X Y hX hY
  have hm : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp (h.comp hm.contMDiffOn
    (s := univ) (fun x _ => ⟨ht, mem_univ x⟩))

variable [CompactSpace M] [Nonempty M]

/-- Joint smoothness of scalar curvature for the supplied finite flow. -/
theorem flow_scalar_smooth (hF : FlowHyp T g D R) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => scalarTrace (g p.1) (R p.1) p.2) (Ico 0 T ×ˢ univ) := by
  have F : FlowGeometry T g D R :=
    ⟨hF.smooth, fun t ht => ⟨(hF.flow t ht).1, (hF.flow t ht).2.1,
      (hF.flow t ht).2.2.1, (hF.flow t ht).2.2.2.1⟩⟩
  exact F.scalar_smooth hF.pos

set_option maxHeartbeats 2400000 in
/-- Each scalar-curvature slice is smooth, including the initial slice. -/
theorem flow_scalar_slice_smooth (hF : FlowHyp T g D R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (scalarTrace (g t) (R t)) := by
  have hm : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) ∞ (fun x : M => (t, x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hs := flow_scalar_smooth (I := I) hF
  have hc := hs.comp hm.contMDiffOn
    (s := (univ : Set M)) (fun x _ => ⟨ht, mem_univ x⟩)
  exact contMDiffOn_univ.mp hc

variable [ConnectedSpace M]

/-- Maximality forces unbounded scalar curvature in the preserved region. -/
theorem maximal_pinched_scalar_unbounded
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hT : 0 < T) (hF : Flow I M (T : WithTop ℝ) g D R)
    (hmax : ∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (D' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      (T : WithTop ℝ) < L' → Flow I M L' g' D' R' →
      (∀ t ∈ Dom (T : WithTop ℝ), g' t = g t) → False)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε) :
    ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B := by
  rintro ⟨B, hB⟩
  have F := classical_FlowHyp hT hF
  apply maximal_flow_sectional_unbounded T hT g D R hF hmax
  refine ⟨B, ?_⟩
  intro t ht X Y hX hY x hXX hYY hXY
  rw [← (F.flow t ht).2.2.2.1 X Y Y hX hY hY x]
  exact ((pointPowerPinching_sectional_estimates hn hε hε1 (g t) (R t)
    (hpinch t ht) x (X x) (Y x) hXX hYY hXY).2.2).trans (hB t ht x)

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
