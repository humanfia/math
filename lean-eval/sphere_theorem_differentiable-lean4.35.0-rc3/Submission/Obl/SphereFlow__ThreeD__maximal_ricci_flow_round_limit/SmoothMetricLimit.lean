import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.LimitMetric
import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.SmoothLimits
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Seed.SphereBridge

/-!
# Smooth limiting metrics from chartwise derivative convergence

This module performs the metric-existence and regularity part of limit
identification. Curvature convergence is a separate assertion.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Restrict a jointly smooth time-dependent metric section to one time. -/
theorem metric_slice_contMDiff
    {T : ℝ} (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) := by
  exact hjoint.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨ht, mem_univ x⟩)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Pairings of smooth vector fields with a smooth metric are smooth scalar
functions, with the metric passed explicitly. -/
theorem metric_pairing_contMDiff
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (X x) (Y x)) := by
  intro x
  have h : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => @TotalSpace.mk' M (Bundle.Trivial M ℝ) ℝ y (g.inner y (X y) (Y y))) x := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact hg x
    · exact hX x
    · exact hY x
  simp only [contMDiffAt_totalSpace] at h
  exact h.2

/-- Chartwise convergence of all spatial derivatives, together with a positive
lower metric bound, produces a smooth positive limit metric. -/
theorem exists_smooth_metric_limit_of_chartwise_convergence
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (hT : 0 < T)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hlower : ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v)
    (hchart : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ,
        ∃ p : E → E [×k]→L[ℝ] ℝ, TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ k (fun y =>
            (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x).symm y)
              (X ((extChartAt I x).symm y)) (Y ((extChartAt I x).symm y))))
          p (nhdsWithin T (Iio T)) U) :
    ∃ gLimit : RiemannianMetric (TangentSpace I : M → Type _),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (gLimit.inner x)) ∧
      ∀ x (u v : TangentSpace I x),
        Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x u v)
          (nhdsWithin T (Iio T)) (𝓝 (gLimit.inner x u v)) := by
  classical
  obtain ⟨κ, hκ, hbound⟩ := hlower
  have hdiag : ∀ x (v : TangentSpace I x), v ≠ 0 →
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x v v)
        (nhdsWithin T (Iio T)) (𝓝 L) := by
    intro x v hv
    obtain ⟨X, hX, hXv⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v
    obtain ⟨U, hU, hconv⟩ := hchart X X hX hX x
    obtain ⟨p, hp⟩ := hconv 0
    let L := (p (extChartAt I x x)).curry0
    have hraw := ((continuousMultilinearCurryFin0 ℝ E ℝ).continuous.tendsto
      (p (extChartAt I x x))).comp (hp.tendsto_at (mem_of_mem_nhds hU))
    change Tendsto (fun t => (4 * (T - t))⁻¹ *
      (g t).inner ((extChartAt I x).symm (extChartAt I x x))
        (X ((extChartAt I x).symm (extChartAt I x x)))
        (X ((extChartAt I x).symm (extChartAt I x x))))
      (nhdsWithin T (Iio T)) (𝓝 L) at hraw
    have hlim : Tendsto (fun t => (4 * (T - t))⁻¹ * (g t).inner x v v)
        (nhdsWithin T (Iio T)) (𝓝 L) := by
      apply hraw.congr'
      exact Filter.Eventually.of_forall fun t => by
        calc
          _ = (4 * (T - t))⁻¹ * (g t).inner x (X x) (X x) :=
            congrArg (fun y : M => (4 * (T - t))⁻¹ * (g t).inner y (X y) (X y))
              ((extChartAt I x).left_inv (mem_extChartAt_source x))
          _ = (4 * (T - t))⁻¹ * (g t).inner x v v :=
            congrArg (fun w : TangentSpace I x => (4 * (T - t))⁻¹ * (g t).inner x w w) hXv
    have hLb : κ * (g 0).inner x v v ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [Ico_mem_nhdsLT hT] with t ht
      exact hbound t ht x v
    exact ⟨L, (mul_pos hκ ((g 0).pos x v hv)).trans_le hLb, hlim⟩
  let : (x : M) → NormedAddCommGroup (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup E)
  let : (x : M) → NormedSpace ℝ (TangentSpace I x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ E)
  let : (x : M) → FiniteDimensional ℝ (TangentSpace I x) :=
    fun _ => inferInstanceAs (FiniteDimensional ℝ E)
  have hsymm : ∀ t x (u v : TangentSpace I x),
      ((4 * (T - t))⁻¹ • (g t).inner x) u v =
        ((4 * (T - t))⁻¹ • (g t).inner x) v u := by
    intro t x u v
    simp only [smul_apply, smul_eq_mul, (g t).symm x u v]
  obtain ⟨gLimit, hlimit⟩ := exists_metric_of_pos_diagonal_limits
    (l := nhdsWithin T (Iio T)) (fun t x => (4 * (T - t))⁻¹ • (g t).inner x) hsymm hdiag
  refine ⟨gLimit, ?_, hlimit⟩
  apply Submission.SphereFlow.metric_regularity gLimit
  intro X Y hX hY
  apply contMDiff_of_chartwise_uniform_derivative_limits
    (l := nhdsWithin T (Iio T))
    (fun t x => (4 * (T - t))⁻¹ * (g t).inner x (X x) (Y x))
    (fun x => gLimit.inner x (X x) (Y x))
  · filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact contMDiff_const.mul
      (metric_pairing_contMDiff (g t) (metric_slice_contMDiff g hjoint ht) X Y hX hY)
  · exact hchart X Y hX hY
  · intro x
    exact hlimit x (X x) (Y x)

omit [I.Boundaryless] [CompactSpace M] in
/-- A smooth metric admits a torsion-free connection compatible with the
challenge's predicate. -/
theorem connection_for_smooth_metric
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) :
    ∃ c : CovariantDerivative I E (TangentSpace I : M → Type _), c.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g) c := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  exact ⟨CovariantDerivative.leviCivitaConnection I M,
    Submission.Seed.SphereBridge.torsion_leviCivitaConnection,
    Submission.Seed.SphereBridge.isMetricCompatible_leviCivitaConnection⟩

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
