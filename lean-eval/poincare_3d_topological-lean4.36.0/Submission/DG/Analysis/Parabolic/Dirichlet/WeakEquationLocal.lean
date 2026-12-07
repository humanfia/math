-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeH1IntegrationByParts.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakFormIntegration.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationTimeTest.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationChart.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeH1Energy
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakFormIntegration
import Submission.DG.Analysis.Parabolic.Dirichlet.WeakEvolution
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletSmoothMul
import Submission.DG.Analysis.Integration.Measure.VolumeDensity
import Submission.DG.Analysis.Integration.Lp.Pairing
import Submission.DG.Analysis.Parabolic.Dirichlet.SmoothTimeTest
import Submission.DG.Analysis.Parabolic.TimeSobolev.Steklov
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakFormChart
import Submission.DG.Analysis.Integration.Lp.Product

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeH1IntegrationByParts.lean ======
section


open MeasureTheory Set
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {T : ℝ}

theorem integration_by_parts (u v : timeH1 X T) (hT : 0 ≤ T) :
    inner ℝ (u.toFun T) (v.toFun T) - inner ℝ (u.toFun 0) (v.toFun 0) =
      inner ℝ u.toFunL2 v.deriv + inner ℝ v.toFunL2 u.deriv := by
  have hu := u.norm_sq_sub_norm_sq_eq_two_inner hT
  have hv := v.norm_sq_sub_norm_sq_eq_two_inner hT
  have huv := (u + v).norm_sq_sub_norm_sq_eq_two_inner hT
  have hadd : (u + v).toFunL2 = u.toFunL2 + v.toFunL2 :=
    (toTimeL2 X T).map_add u v
  rw [toFun_add u v ⟨hT, le_rfl⟩, toFun_add u v ⟨le_rfl, hT⟩,
    hadd, deriv_add] at huv
  simp only [norm_add_sq_real, inner_add_left, inner_add_right] at huv
  linarith

theorem integration_by_parts_integral (u v : timeH1 X T) (hT : 0 ≤ T) :
    inner ℝ (u.toFun T) (v.toFun T) - inner ℝ (u.toFun 0) (v.toFun 0) =
      (∫ t, inner ℝ (u.toFun t) (v.deriv t) ∂timeMeasure T) +
        ∫ t, inner ℝ (v.toFun t) (u.deriv t) ∂timeMeasure T := by
  rw [u.integration_by_parts v hT, TimeSobolev.inner_def, TimeSobolev.inner_def]
  have hu : (u.toFunL2 : ℝ → X) =ᵐ[timeMeasure T] u.toFun :=
    TimeSobolev.coeFn_ofContinuousOn u.continuousOn_toFun
  have hv : (v.toFunL2 : ℝ → X) =ᵐ[timeMeasure T] v.toFun :=
    TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hu] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht]

theorem integral_mul_deriv_add_deriv_mul
    (u : timeH1 ℝ T) (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc (0 : ℝ) T)) :
    u.toFun T * η T - u.toFun 0 * η 0 =
      (∫ t, u.toFun t * _root_.deriv η t ∂timeMeasure T) +
        ∫ t, η t * u.deriv t ∂timeMeasure T := by
  let v := ofContDiffOn hT η hη
  have hv : EqOn v.toFun η (Icc (0 : ℝ) T) := toFun_ofContDiffOn hT η hη
  have h := u.integration_by_parts_integral v hT
  rw [hv ⟨hT, le_rfl⟩, hv ⟨le_rfl, hT⟩] at h
  simp only [Real.inner_apply] at h
  rw [h]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [deriv_ofContDiffOn hT η hη] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hv ht]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/TimeH1IntegrationByParts.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakFormIntegration.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

omit [T2Space M] [CompactSpace M] in
private theorem traceTimeDerivMetric_continuous
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_half n) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_half n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) :
    Continuous (fun x : M => traceTimeDerivMetric (I := I_half n) G.metric t x) := by
  have hj : ContinuousOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I_half n) G.metric p.1 p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
    apply continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := I_half n) (M := M) (g := G.metric) D.regular_isOpen
    intro α i j
    exact hG.chartGramMatrix_contDiffOn (Set.Subset.rfl) α i j
  simpa only [Function.comp_def] using hj.comp_continuous
    (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, Set.mem_univ x⟩)

private theorem dirichletMassVariationTest_memLp
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_half n) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_half n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (v : SmoothScalarDirichlet q) :
    MemLp (fun x => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_half n) G.metric t x * v.toFun x)
      2 (riemannianVolumeMeasure (I := I_half n) (M := M) q) := by
  let _ : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I_half n) (M := M) q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I_half n) (M := M) q
  exact (((traceTimeDerivMetric_continuous hG ht).const_mul (1 / 2 : ℝ)).mul
    v.smooth.continuous).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dirichletMassVariationCompl_apply_eq_integral
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_half n) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_half n) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (B : ℝ)
    (htrace : ∀ x : M, |traceTimeDerivMetric (I := I_half n) G.metric t x| ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (I_half n) x,
      Cg⁻¹ * q.inner x w w ≤ (G.metric t).inner x w w ∧
        (G.metric t).inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t) ≤
      Cv • riemannianVolumeMeasure (I := I_half n) (M := M) q)
    (u : H1ComplDirichlet q) (v : SmoothScalarDirichlet q) :
    dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
        u (smoothToH1ComplDirichlet q v) =
      ∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_half n) G.metric t x *
        (H1ComplDirichletToLp q u x * v.toFun x)
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t)) := by
  let F := (dirichletMassVariationTest_memLp hG ht v).toLp
    (fun x => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_half n) G.metric t x * v.toFun x)
  have hac : riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t) ≪
      riemannianVolumeMeasure (I := I_half n) (M := M) q :=
    Measure.absolutelyContinuous_of_le_smul hvol
  have hF : (F : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t)]
      fun x => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_half n) G.metric t x * v.toFun x :=
    hac.ae_eq (MemLp.coeFn_toLp (dirichletMassVariationTest_memLp hG ht v))
  have heq : ∀ w : H1ComplDirichlet q,
      dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
          w (smoothToH1ComplDirichlet q v) =
        dirichletMassLp (G.metric t) Cv hCvtop hvol (H1ComplDirichletToLp q w) F := by
    intro w
    refine UniformSpace.Completion.induction_on (α := SmoothScalarDirichlet q) w
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro w
    change dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol
        (smoothToH1ComplDirichlet q w) (smoothToH1ComplDirichlet q v) =
      dirichletMassLp (G.metric t) Cv hCvtop hvol
        (H1ComplDirichletToLp q (smoothToH1ComplDirichlet q w)) F
    rw [dirichletMassVariationCompl_apply_smooth, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      dirichletMassLp_apply_eq_integral]
    have hw : (smoothToLpDirichlet q w : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I_half n) (M := M) q] w.toFun :=
      MemLp.coeFn_toLp w.memLp_two
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hw, hF] with x hwx hFx
    rw [hwx, hFx]
    ring
  rw [heq u, dirichletMassLp_apply_eq_integral]
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  rw [hx]
  ring

theorem IsWeakEvolutionSolution.exists_timeH1_integral
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_half n) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_half n) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_half n) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (v : SmoothScalarDirichlet q) :
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ x, f₀ x * v.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric 0)) ∧
      (fun t => ∫ x, H1ComplDirichletToLp q (u t) x * v.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t))) =ᵐ[
          timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_half n) G.metric t x *
          (H1ComplDirichletToLp q (u t) x * v.toFun x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t))) +
        ∫ x, H1ComplDirichletToLp q (u t) x *
          (ΔGWithBoundary (I := I_half n) (G.metric t) v.smooth v.interior_support x -
            tangentSectionAction (I := I_half n) (X t) v.toFun x -
            divergence (I := I_half n)
              (leviCivitaConnectionOfMetric (I := I_half n) (G.metric t)) (X t) x *
                v.toFun x - a t * v.toFun x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t)) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, hsol⟩ := hu
  obtain ⟨w, hwinit, hwmass, hwderiv⟩ := hsol (smoothToH1ComplDirichlet q v)
  have hv : (smoothToLpDirichlet q v : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I_half n) (M := M) q] v.toFun :=
    MemLp.coeFn_toLp v.memLp_two
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Ico (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hwinit, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
      dirichletMassLp_apply_eq_integral]
    have hac : riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric 0) ≪
        riemannianVolumeMeasure (I := I_half n) (M := M) q :=
      Measure.absolutelyContinuous_of_le_smul (hvol 0 ⟨le_rfl, hT⟩)
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hv] with x hx
    rw [hx]
  · filter_upwards [hwmass, hmem] with t ht htc
    rw [dirichletMassComplOnIcc, dite_eq_left ⟨htc.1, htc.2.le⟩,
      dirichletMassCompl_apply_eq_integral,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet] at ht
    refine Eq.trans ?_ ht
    have hac : riemannianVolumeMeasure (I := I_half n) (M := M) (G.metric t) ≪
        riemannianVolumeMeasure (I := I_half n) (M := M) q :=
      Measure.absolutelyContinuous_of_le_smul (hvol t ⟨htc.1, htc.2.le⟩)
    apply integral_congr_ae
    filter_upwards [hac.ae_eq hv] with x hx
    rw [hx]
  · filter_upwards [hwderiv, hmem] with t ht htc
    rw [ht, dirichletMassVariationComplOnIco, dite_eq_left htc,
      dirichletMassVariationCompl_apply_eq_integral,
      dirichletWeakFormComplOnIco, dite_eq_left htc,
      dirichletWeakFormCompl_apply_eq_integral_adjoint]

theorem dirichletMassVariationCompl_apply_eq_integral_volumeDensity
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := (I_half n)) (M := M) D}
    (hG : MetricFamilySmoothOn (I := (I_half n)) (M := M) D G.metric)
    {t : ℝ} (ht : t ∈ D.regular) (B : ℝ)
    (htrace : ∀ x : M, |traceTimeDerivMetric (I := (I_half n)) G.metric t x| ≤ B)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ x : M, ∀ w : TangentSpace (I_half n) x,
      Cg⁻¹ * q.inner x w w ≤ (G.metric t).inner x w w ∧
        (G.metric t).inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := (I_half n)) (M := M) (G.metric t) ≤
      Cv • riemannianVolumeMeasure (I := (I_half n)) (M := M) q)
    (u v : H1ComplDirichlet q) :
    dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol u v =
      ∫ x, H1ComplDirichletToLp q u x *
        (riemannianVolumeDensity q (G.metric t) x * ((1 / 2) *
          traceTimeDerivMetric (I := (I_half n)) G.metric t x)) * H1ComplDirichletToLp q v x
        ∂(riemannianVolumeMeasure (I := (I_half n)) (M := M) q) := by
  have htracej := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen (fun α i j => hG.chartGramMatrix_contDiffOn Subset.rfl α i j)
  have htracec : Continuous (fun x : M => traceTimeDerivMetric (I := (I_half n)) G.metric t x) := by
    simpa only [Function.comp_def] using htracej.comp_continuous
      (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  let c : M → ℝ := fun x => riemannianVolumeDensity q (G.metric t) x *
    ((1 / 2) * traceTimeDerivMetric (I := (I_half n)) G.metric t x)
  have hc : MemLp c ∞ (riemannianVolumeMeasure (I := (I_half n)) (M := M) q) :=
    ((riemannianVolumeDensitySmoothMap q (G.metric t)).contMDiff.continuous.mul
      ((continuous_const (y := (1 / 2 : ℝ))).mul htracec)).memLp_top_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (riemannianVolumeMeasure (I := (I_half n)) (M := M) q)
  refine (denseRange_smoothToH1ComplDirichlet q).induction_on v
    (isClosed_eq (dirichletMassVariationCompl hG ht B htrace hCg hequiv Cv hCv0 hCvtop hvol u).continuous
      ((continuous_integral_weight_mul_lp c hc (H1ComplDirichletToLp q u)).comp
        (H1ComplDirichletToLp q).continuous)) ?_
  intro v₀
  rw [dirichletMassVariationCompl_apply_eq_integral,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (G.metric t),
    H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  apply integral_congr_ae
  have hv₀ : (smoothToLpDirichlet q v₀ : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := (I_half n)) (M := M) q] v₀.toFun := MemLp.coeFn_toLp v₀.memLp_two
  filter_upwards [hv₀] with x hx
  rw [hx, smul_eq_mul]
  ring


end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakFormIntegration.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationTimeTest.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

theorem IsWeakEvolutionSolution.integral_timeH1_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u) :
    ∃ Cg : ℝ, ∃ Cv : ℝ≥0∞,
      ∃ hCg : 1 ≤ Cg,
      ∃ hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
        ∀ v : TangentSpace I_hs x,
          Cg⁻¹ * q.inner x v v ≤ (G.metric t).inner x v v ∧
            (G.metric t).inner x v v ≤ Cg * q.inner x v v,
      ∃ hCv0 : Cv ≠ 0, ∃ hCvtop : Cv ≠ ⊤,
      ∃ hvol : ∀ t ∈ Icc (0 : ℝ) T,
        riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≤
          Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q,
      ∀ v : timeH1 (H1ComplDirichlet q) T, v.toFun T = 0 →
        (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
          t (u t) (v.deriv t) ∂timeMeasure T) +
        (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
            hCg hequiv Cv hCv0 hCvtop hvol t (u t) (v.toFun t) +
          dirichletWeakFormComplOnIco G.metric X a Bx hX
            hCg hequiv Cv hCv0 hCvtop hvol t (u t) (v.toFun t) ∂timeMeasure T) =
        -dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
          f₀ (H1ComplDirichletToLp q v.initial) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, w, hwi, hwm, hwd⟩ :=
    hu.exists_mass_timeH1 hXcont hacont
  refine ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, ?_⟩
  intro v hv
  have h := w.integration_by_parts_integral v hT
  rw [hv, inner_zero_right, zero_sub, w.toFun_zero, v.toFun_zero, hwi,
    InnerProductSpace.toDual_symm_apply] at h
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hwm] with t ht
    rw [← ht]
    exact InnerProductSpace.toDual_symm_apply.symm
  · apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl

theorem IsWeakEvolutionSolution.integral_timeH1_test_eq_integral
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (w : timeH1 (H1ComplDirichlet q) T) (v : ℝ → SmoothScalarDirichlet q)
    (v' : ℝ → M → ℝ)
    (hwv : ∀ᵐ t ∂timeMeasure T,
      H1ComplDirichletToLp q (w.toFun t) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q] (v t).toFun)
    (hwd : ∀ᵐ t ∂timeMeasure T,
      H1ComplDirichletToLp q (w.deriv t) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q] v' t)
    (hwi : H1ComplDirichletToLp q w.initial =ᵐ[
      riemannianVolumeMeasure (I := I_hs) (M := M) q] (v 0).toFun)
    (hwT : w.toFun T = 0) :
    (∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * v' t x
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) +
    (∫ t, (∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t x *
        (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
      ∫ x, H1ComplDirichletToLp q (u t) x *
        (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
          tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
          divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) (G.metric t))
            (X t) x * (v t).toFun x - a t * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) =
      -(∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0))) := by
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, htest⟩ :=
    hu.integral_timeH1_test hXcont hacont
  have hac (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≪
        riemannianVolumeMeasure (I := I_hs) (M := M) q :=
    Measure.absolutelyContinuous_of_le_smul (hvol t ht)
  have hv : ∀ᵐ t ∂timeMeasure T,
      w.toFun t = smoothToH1ComplDirichlet q (v t) := by
    filter_upwards [hwv] with t ht
    apply H1ComplDirichletToLp_injective q
    apply Lp.ext
    exact ht.trans (by
      rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
      exact (MemLp.coeFn_toLp (v t).memLp_two).symm)
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ico (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  have hfirst :
      (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
        t (u t) (w.deriv t) ∂timeMeasure T) =
      ∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * v' t x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwd, hmem] with t ht htm
    have htc : t ∈ Icc (0 : ℝ) T := ⟨htm.1, htm.2.le⟩
    rw [dirichletMassComplOnIcc, dite_eq_left htc, dirichletMassCompl_apply_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hac t htc).ae_eq ht] with x hx
    rw [hx]
  have hsecond :
      (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (w.toFun t) +
        dirichletWeakFormComplOnIco G.metric X a Bx hX
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (w.toFun t) ∂timeMeasure T) =
      (∫ t, (∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t x *
          (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
          ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
        ∫ x, H1ComplDirichletToLp q (u t) x *
          (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
            tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
            divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) (G.metric t))
              (X t) x * (v t).toFun x - a t * (v t).toFun x)
          ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) := by
    apply integral_congr_ae
    filter_upwards [hv, hmem] with t ht htm
    rw [ht, dirichletMassVariationComplOnIco, dite_eq_left htm,
      dirichletWeakFormComplOnIco, dite_eq_left htm,
      dirichletMassVariationCompl_apply_eq_integral,
      dirichletWeakFormCompl_apply_eq_integral_adjoint]
  have hin : dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
      f₀ (H1ComplDirichletToLp q w.initial) =
      ∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0)) := by
    rw [dirichletMassLp_apply_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hac 0 ⟨le_rfl, hT⟩).ae_eq hwi] with x hx
    rw [hx]
  simpa only [hfirst, hsecond, hin] using htest w hwT

theorem IsWeakEvolutionSolution.integral_smooth_time_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K)
    (hTJ : Icc (0 : ℝ) T ⊆ J) (hvT : v T = 0) :
    (∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * (v' t).toFun x
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) +
    (∫ t, (∫ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t x *
        (H1ComplDirichletToLp q (u t) x * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) +
      ∫ x, H1ComplDirichletToLp q (u t) x *
        (ΔGWithBoundary (I := I_hs) (G.metric t) (v t).smooth (v t).interior_support x -
          tangentSectionAction (I := I_hs) (X t) (v t).toFun x -
          divergence (I := I_hs) (leviCivitaConnectionOfMetric (I := I_hs) (G.metric t))
            (X t) x * (v t).toFun x - a t * (v t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) =
      -(∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0))) := by
  obtain ⟨w, hwv, hwd, hwi, hwT⟩ :=
    exists_timeH1_smoothToH1ComplDirichlet q v v' hJ hv hv' hd hK hKi hv'K hT hTJ hvT
  apply hu.integral_timeH1_test_eq_integral hXcont hacont w v (fun t => (v' t).toFun)
    (hwT := hwT)
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    rw [hwv ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v t).memLp_two
  · filter_upwards [hwd] with t ht
    rw [ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v' t).memLp_two
  · rw [hwi, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v 0).memLp_two

theorem IsWeakEvolutionSolution.integral_steklovAverage_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (v : timeL2 (H1ComplDirichlet q) T) {h : ℝ} (hh : 0 ≤ h) :
    let V := (Icc (0 : ℝ) T).indicator (fun t => v t)
    ∃ Cg : ℝ, ∃ Cv : ℝ≥0∞,
      ∃ hCg : 1 ≤ Cg,
      ∃ hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
        ∀ v : TangentSpace I_hs x,
          Cg⁻¹ * q.inner x v v ≤ (G.metric t).inner x v v ∧
            (G.metric t).inner x v v ≤ Cg * q.inner x v v,
      ∃ hCv0 : Cv ≠ 0, ∃ hCvtop : Cv ≠ ⊤,
      ∃ hvol : ∀ t ∈ Icc (0 : ℝ) T,
        riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t) ≤
          Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q,
      (∫ t, dirichletMassComplOnIcc G.metric hCg hequiv Cv hCv0 hCvtop hvol
        t (u t) (h⁻¹ • (V (t + h) - V t)) ∂timeMeasure T) +
      (∫ t, dirichletMassVariationComplOnIco hG hreg Bv htrace
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (steklovAverage h V t) +
        dirichletWeakFormComplOnIco G.metric X a Bx hX
          hCg hequiv Cv hCv0 hCvtop hvol t (u t) (steklovAverage h V t) ∂timeMeasure T) =
      -dirichletMassLp (G.metric 0) Cv hCvtop (hvol 0 ⟨le_rfl, hT⟩)
        f₀ (H1ComplDirichletToLp q (steklovAverage h V 0)) := by
  obtain ⟨w, hw, hwd, hwT⟩ := exists_timeH1_steklovAverage_timeL2_terminal_zero hT v hh
  obtain ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, htest⟩ :=
    hu.integral_timeH1_test hXcont hacont
  refine ⟨Cg, Cv, hCg, hequiv, hCv0, hCvtop, hvol, ?_⟩
  have hid := htest w hwT
  have hinit : w.initial = steklovAverage h ((Icc (0 : ℝ) T).indicator v) 0 :=
    w.toFun_zero.symm.trans (hw 0 ⟨le_rfl, hT⟩)
  rw [hinit] at hid
  rw [← hid]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hw t ht]

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationTimeTest.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationChart.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem IsWeakEvolutionSolution.exists_timeH1_integral_chart
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) (v : SmoothScalarDirichlet q)
    (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) (G.metric 0) α y *
          (f₀ ((extChartAt I_hs α).symm y) * scalarOnE (I := I_hs) α v.toFun y)
        ∂(modelHaar (E := EuN)) ∧
      (fun t => ∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) (G.metric t) α y *
          (H1ComplDirichletToLp q (u t) ((extChartAt I_hs α).symm y) *
            scalarOnE (I := I_hs) α v.toFun y)
        ∂(modelHaar (E := EuN))) =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ y in interior (extChartAt I_hs α).target,
          chartDensityOnE (I := I_hs) (G.metric t) α y *
            ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t
                ((extChartAt I_hs α).symm y) *
              (H1ComplDirichletToLp q (u t) ((extChartAt I_hs α).symm y) *
                scalarOnE (I := I_hs) α v.toFun y)) ∂(modelHaar (E := EuN))) +
        ∫ y in interior (extChartAt I_hs α).target,
          chartDensityOnE (I := I_hs) (G.metric t) α y *
            H1ComplDirichletToLp q (u t) ((extChartAt I_hs α).symm y) *
            (chartVossWeylLaplacian (I := I_hs) (G.metric t) α v.toFun
                ((extChartAt I_hs α).symm y) -
              (∑ i : Fin (Module.finrank ℝ EuN), chartCoeffOnE (I := I_hs) α (X t) i y *
                Tensor.Coordinates.partialDeriv (E := EuN) i
                  (scalarOnE (I := I_hs) α v.toFun) y) -
              localDivergence (I := I_hs) (G.metric t) α (X t) ((extChartAt I_hs α).symm y) *
                scalarOnE (I := I_hs) α v.toFun y - a t * scalarOnE (I := I_hs) α v.toFun y)
          ∂(modelHaar (E := EuN)) := by
  obtain ⟨w, hwinit, hwmass, hwderiv⟩ := hu.exists_timeH1_integral v
  have hm (t : ℝ) (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)) :
      (∫ x, U x * v.toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) =
      ∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) (G.metric t) α y *
          (U ((extChartAt I_hs α).symm y) * scalarOnE (I := I_hs) α v.toFun y)
        ∂(modelHaar (E := EuN)) := by
    simpa only [one_mul] using integral_mul_smooth_test_eq_integral_chart
      (G.metric t) α U v hv (c := fun _ => 1) measurable_const
  have htr : ContinuousOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I_hs) G.metric p.1 p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
    apply continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := I_hs) (M := M) (g := G.metric) D.regular_isOpen
    intro β i j
    exact hG.chartGramMatrix_contDiffOn (Set.Subset.rfl) β i j
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Ico (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  refine ⟨w, hwinit.trans (hm 0 f₀), ?_, ?_⟩
  · filter_upwards [hwmass] with t ht
    exact (hm t (H1ComplDirichletToLp q (u t))).symm.trans ht
  · filter_upwards [hwderiv, hmem] with t ht htc
    rw [ht, integral_adjoint_test_eq_integral_chart (G.metric t) α (X t) (a t)
      (H1ComplDirichletToLp q (u t)) v hv]
    congr 1
    have hc : Measurable
        (fun x : M => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t x) := by
      have hct : Continuous (fun x : M => traceTimeDerivMetric (I := I_hs) G.metric t x) := by
        simpa only [Function.comp_def] using htr.comp_continuous
          (f := fun x : M => (t, x)) (continuous_const.prodMk continuous_id)
          (fun x => ⟨hreg ⟨htc.1, htc.2.le⟩, Set.mem_univ x⟩)
      exact (hct.const_mul (1 / 2 : ℝ)).measurable
    exact integral_mul_smooth_test_eq_integral_chart
      (G.metric t) α (H1ComplDirichletToLp q (u t)) v hv hc

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem IsWeakEvolutionSolution.exists_timeH1_integral_euclidean
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) (ψ : EuStd → ℝ)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆
      toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    let e := toEuclidean (E := EuN)
    let Ω := e '' interior (extChartAt I_hs α).target
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z) ∧
      (fun t => ∫ z in Ω, ρ t z * (H1ComplDirichletToLp q (u t) (x z) * ψ z))
        =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (H1ComplDirichletToLp q (u t) (x z) * ψ z))) +
        ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
          ((∑ i : Fin (Module.finrank ℝ EuN),
            fderiv ℝ (fun z' : EuStd =>
              (∑ j : Fin (Module.finrank ℝ EuN),
                A t i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ t z') z
                (EuclideanSpace.single i 1)) / ρ t z -
            (∑ i : Fin (Module.finrank ℝ EuN), B t i z *
              fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
            localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * ψ z - a t * ψ z) := by
  let e := toEuclidean (E := EuN)
  let Ω := e '' interior (extChartAt I_hs α).target
  let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
  let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
  let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
  let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
  have hs : tsupport ψ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I_hs) (M := M) α :=
    hψ_supp.trans (Set.image_mono interior_subset)
  let v : SmoothScalarDirichlet q :=
    ⟨DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback I_hs α ψ,
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPullback_contMDiff α hψ_smooth hψ_cpt hs,
      DifferentialGeometry.Analysis.Sobolev.Chart.tsupport_chartPullback_subset_interior
        α hψ_cpt hψ_supp⟩
  have hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source := by
    intro z hz
    obtain ⟨y, ⟨z', hz', rfl⟩, rfl⟩ :=
      DifferentialGeometry.Analysis.Sobolev.Chart.tsupport_chartPullback_subset α hψ_cpt hs hz
    have ht : e.symm z' ∈ (extChartAt I_hs α).target := by
      have hz's := hs hz'
      rwa [DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_eq_preimage_symm]
        at hz's
    have hm := (extChartAt I_hs α).map_target ht
    rwa [extChartAt_source] at hm
  have hm (t : ℝ) (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
      (c : M → ℝ) (hc : Measurable c) :
      (∫ x, c x * (U x * v.toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) =
      ∫ z in Ω, ρ t z * (c (x z) * (U (x z) * ψ z)) :=
    integral_mul_chartPullback_eq_integral_euclidean (G.metric t) α U v ψ hv rfl hc
  have hm₀ (t : ℝ) (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)) :
      (∫ x, U x * v.toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) =
      ∫ z in Ω, ρ t z * (U (x z) * ψ z) := by
    simpa only [one_mul] using hm t U (fun _ => 1) measurable_const
  obtain ⟨w, hwinit, hwmass, hwderiv⟩ := hu.exists_timeH1_integral v
  have htr : ContinuousOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I_hs) G.metric p.1 p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
    apply continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := I_hs) (M := M) (g := G.metric) D.regular_isOpen
    intro β i j
    exact hG.chartGramMatrix_contDiffOn (Set.Subset.rfl) β i j
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    self_mem_ae_restrict measurableSet_Icc
  refine ⟨w, hwinit.trans (hm₀ 0 f₀), ?_, ?_⟩
  · filter_upwards [hwmass] with t ht
    exact (hm₀ t (H1ComplDirichletToLp q (u t))).symm.trans ht
  · filter_upwards [hwderiv, hmem] with t ht htc
    rw [ht, integral_adjoint_chartPullback_eq_integral_euclidean
      (G.metric t) α (X t) (a t) (H1ComplDirichletToLp q (u t)) v ψ hv rfl]
    congr 1
    apply hm t (H1ComplDirichletToLp q (u t))
    exact (htr.comp_continuous (f := fun x : M => (t, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨hreg htc, mem_univ x⟩)).measurable.const_mul _

open DifferentialGeometry.Analysis.Sobolev.Chart

theorem IsWeakEvolutionSolution.integral_euclidean_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (α : M) {φ : ℝ × EuStd → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφi : tsupport φ ⊆ univ ×ˢ
      (toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target))
    (hφT : ∀ y, φ (T, y) = 0) :
    let e := toEuclidean (E := EuN)
    let Ω := e '' interior (extChartAt I_hs α).target
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    (∫ t, ∫ z in Ω, ρ t z *
      (H1ComplDirichletToLp q (u t) (x z) * fderiv ℝ φ (t, z) (1, 0)) ∂volume ∂timeMeasure T) +
    (∫ t, (∫ z in Ω, ρ t z *
        ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
          (H1ComplDirichletToLp q (u t) (x z) * φ (t, z)))) +
      ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
        ((∑ i : Fin (Module.finrank ℝ EuN),
          fderiv ℝ (fun z' : EuStd =>
            (∑ j : Fin (Module.finrank ℝ EuN), A t i j z' *
              fderiv ℝ (fun y => φ (t, y)) z' (EuclideanSpace.single j 1)) * ρ t z') z
              (EuclideanSpace.single i 1)) / ρ t z -
          (∑ i : Fin (Module.finrank ℝ EuN), B t i z *
            fderiv ℝ (fun y => φ (t, y)) z (EuclideanSpace.single i 1)) -
          localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * φ (t, z) - a t * φ (t, z))
      ∂volume ∂timeMeasure T) =
      -(∫ z in Ω, ρ 0 z * (f₀ (x z) * φ (0, z))) := by
  let e := toEuclidean (E := EuN)
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφc.image continuous_snd
  have hKi : K ⊆ e '' interior (extChartAt I_hs α).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (hφi hp).2
  have hKt : K ⊆ chartTargetEuclid (I := I_hs) (M := M) α :=
    hKi.trans (Set.image_mono interior_subset)
  have hs {ψ : ℝ × EuStd → ℝ} (hψ : tsupport ψ ⊆ tsupport φ) (t : ℝ) :
      tsupport (fun y => ψ (t, y)) ⊆ K := by
    have h := tsupport_comp_subset_preimage ψ (f := fun y : EuStd => (t, y))
      (continuous_const.prodMk continuous_id)
    exact h.trans fun y hy => ⟨(t, y), hψ hy, rfl⟩
  let pull (ψ : ℝ × EuStd → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hψs : tsupport ψ ⊆ tsupport φ) (t : ℝ) : SmoothScalarDirichlet q :=
    ⟨chartPullback I_hs α (fun y => ψ (t, y)),
      chartPullback_contMDiff α (hψ.comp (contDiff_const.prodMk contDiff_id))
        (hK.of_isClosed_subset (isClosed_tsupport _) (hs hψs t)) ((hs hψs t).trans hKt),
      tsupport_chartPullback_subset_interior α
        (hK.of_isClosed_subset (isClosed_tsupport _) (hs hψs t)) ((hs hψs t).trans hKi)⟩
  let φ' : ℝ × EuStd → ℝ := fun p => fderiv ℝ φ p (1, 0)
  have hφ' : ContDiff ℝ ∞ φ' :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ's : tsupport φ' ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (1, 0)
  let v := pull φ hφ Subset.rfl
  let v' := pull φ' hφ' hφ's
  let Ω := e '' interior (extChartAt I_hs α).target
  let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
  let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
  let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
  let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
  have hvsrc (ψ : ℝ × EuStd → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hψs : tsupport ψ ⊆ tsupport φ) (t : ℝ) :
      tsupport (pull ψ hψ hψs t).toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source := by
    intro z hz
    obtain ⟨y, ⟨z', hz', rfl⟩, rfl⟩ := tsupport_chartPullback_subset α
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs hψs t)) ((hs hψs t).trans hKt) hz
    have ht : e.symm z' ∈ (extChartAt I_hs α).target := by
      have hz's := hKt (hs hψs t hz')
      rwa [chartTargetEuclid_eq_preimage_symm] at hz's
    have hm := (extChartAt I_hs α).map_target ht
    rwa [extChartAt_source] at hm
  have hm (ψ : ℝ × EuStd → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hψs : tsupport ψ ⊆ tsupport φ) (t : ℝ)
      (U : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
      (c : M → ℝ) (hc : Measurable c) :
      (∫ x, c x * (U x * (pull ψ hψ hψs t).toFun x)
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t))) =
      ∫ z in Ω, ρ t z * (c (x z) * (U (x z) * ψ (t, z))) :=
    integral_mul_chartPullback_eq_integral_euclidean (G.metric t) α U
      (pull ψ hψ hψs t) (fun y => ψ (t, y)) (hvsrc ψ hψ hψs t) rfl hc
  obtain ⟨w, hw, hwd, hwi, hwT⟩ := exists_timeH1_chartPullback q α hφ hφc hφi hT hφT
  have hwv : ∀ᵐ t ∂timeMeasure T, H1ComplDirichletToLp q (w.toFun t) =ᵐ[
      riemannianVolumeMeasure (I := I_hs) (M := M) q] (v t).toFun := by
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    exact hw t ht
  have h := hu.integral_timeH1_test_eq_integral hXcont hacont w v (fun t => (v' t).toFun)
    hwv hwd hwi hwT
  have hfirst :
      (∫ t, ∫ x, H1ComplDirichletToLp q (u t) x * (v' t).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric t)) ∂timeMeasure T) =
      ∫ t, ∫ z in Ω, ρ t z *
        (H1ComplDirichletToLp q (u t) (x z) * fderiv ℝ φ (t, z) (1, 0)) ∂volume ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [] with t
    simpa only [one_mul] using hm φ' hφ' hφ's t (H1ComplDirichletToLp q (u t))
      (fun _ => 1) measurable_const
  have htr : ContinuousOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I_hs) G.metric p.1 p.2)
      (D.regular ×ˢ (Set.univ : Set M)) := by
    apply continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := I_hs) (M := M) (g := G.metric) D.regular_isOpen
    intro β i j
    exact hG.chartGramMatrix_contDiffOn (Set.Subset.rfl) β i j
  have hin :
      (∫ x, f₀ x * (v 0).toFun x
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) (G.metric 0))) =
      ∫ z in Ω, ρ 0 z * (f₀ (x z) * φ (0, z)) := by
    simpa only [one_mul] using hm φ hφ Subset.rfl 0 f₀ (fun _ => 1) measurable_const
  rw [hfirst, hin] at h
  refine (congrArg (fun b : ℝ => _ + b) ?_).trans h
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  rw [integral_adjoint_chartPullback_eq_integral_euclidean (G.metric t) α (X t) (a t)
    (H1ComplDirichletToLp q (u t)) (v t) (fun y => φ (t, y)) (hvsrc φ hφ Subset.rfl t) rfl]
  congr 1
  symm
  apply hm φ hφ Subset.rfl t (H1ComplDirichletToLp q (u t))
  exact (htr.comp_continuous (f := fun x : M => (t, x))
    (continuous_const.prodMk continuous_id) (fun x => ⟨hreg ht, mem_univ x⟩)).measurable.const_mul _

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationChart.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationLocal.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

def dirichletLocalSpacetimeLp
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) :
    Lp (H1ComplDirichlet q) 2 μ →L[ℝ] Lp ℝ 2 (μ.prod (volume.restrict Ω)) :=
  (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).toContinuousLinearMap.comp
    (((chartRestrictionLp q α hΩ hΩc hΩs 2).comp (H1ComplDirichletToLp q)).compLpL 2 μ)

def dirichletLocalSpacetimeWeakPartialLp
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (i : Fin (Module.finrank ℝ EuN)) :
    Lp (H1ComplDirichlet q) 2 μ →L[ℝ] Lp ℝ 2 (μ.prod (volume.restrict Ω)) :=
  (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).toContinuousLinearMap.comp
    ((dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i).compLpL 2 μ)

theorem dirichletLocalSpacetimeLp_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' (extChartAt I_hs α).target)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (u : Lp (H1ComplDirichlet q) 2 μ) :
    ∀ᵐ t ∂μ, (fun z => dirichletLocalSpacetimeLp q α hΩ hΩc hΩs μ u (t, z)) =ᵐ[volume.restrict Ω]
      fun z => H1ComplDirichletToLp q (u t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
  let R := (chartRestrictionLp q α hΩ hΩc hΩs 2).comp (H1ComplDirichletToLp q)
  filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) R u]
    with t ht
  exact ht.trans (chartRestrictionLp_coeFn q α hΩ hΩc hΩs 2 (H1ComplDirichletToLp q (u t)))

theorem dirichletLocalSpacetimeWeakPartialLp_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (i : Fin (Module.finrank ℝ EuN))
    (u : Lp (H1ComplDirichlet q) 2 μ) :
    ∀ᵐ t ∂μ,
      (fun z => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i u (t, z))
        =ᵐ[volume.restrict Ω] (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) : EuStd → ℝ) :=
  Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i) u

theorem hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (i : Fin (Module.finrank ℝ EuN))
    (u : Lp (H1ComplDirichlet q) 2 μ) :
    ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i u (t, z))
      (fun z => dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) μ u (t, z)) Ω := by
  filter_upwards [dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) μ u,
    dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs μ i u] with t ht₁ ht₂
  have hw := hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)
  intro ψ hψ hψc hψs
  have hv :
      (∫ z in Ω, dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
          (hΩs.trans (image_mono interior_subset)) μ u (t, z) *
        fderiv ℝ ψ z (EuclideanSpace.single i 1)) =
      ∫ z in Ω, H1ComplDirichletToLp q (u t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
          fderiv ℝ ψ z (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [ht₁] with z hz
    rw [hz]
  rw [hv, hw ψ hψ hψc hψs]
  congr 1
  apply integral_congr_ae
  filter_upwards [ht₂] with z hz
  rw [hz]

theorem IsWeakEvolutionSolution.exists_timeH1_integral_local_adjoint
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩs : Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (ψ : EuStd → ℝ)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z) ∧
      (fun t => ∫ z in Ω, ρ t z * (H1ComplDirichletToLp q (u t) (x z) * ψ z))
        =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (H1ComplDirichletToLp q (u t) (x z) * ψ z))) +
        ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
          ((∑ i : Fin (Module.finrank ℝ EuN),
            fderiv ℝ (fun z' : EuStd =>
              (∑ j : Fin (Module.finrank ℝ EuN),
                A t i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ t z') z
                (EuclideanSpace.single i 1)) / ρ t z -
            (∑ i : Fin (Module.finrank ℝ EuN), B t i z *
              fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
            localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * ψ z - a t * ψ z) := by
  intro e x ρ A B
  let S := e '' interior (extChartAt I_hs α).target
  have hS : IsOpen S := e.toHomeomorph.isOpenMap _ isOpen_interior
  have hrestrict (F : EuStd → ℝ) (hF : ∀ z, z ∉ tsupport ψ → F z = 0) :
      (∫ z in S, F z) = ∫ z in Ω, F z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hΩs
      (fun z hz => hF z (fun h => hz.2 (hψ_supp h)))
  have hm (t : ℝ) (F c : EuStd → ℝ) :
      (∫ z in S, ρ t z * (c z * (F z * ψ z))) =
        ∫ z in Ω, ρ t z * (c z * (F z * ψ z)) := by
    apply hrestrict
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz]
    ring
  have hm₀ (t : ℝ) (F : EuStd → ℝ) :
      (∫ z in S, ρ t z * (F z * ψ z)) = ∫ z in Ω, ρ t z * (F z * ψ z) := by
    simpa only [one_mul] using hm t F (fun _ => 1)
  have ha (t : ℝ) :
      (∫ z in S, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
        ((∑ i, fderiv ℝ (fun z' : EuStd =>
            (∑ j, A t i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ t z') z
            (EuclideanSpace.single i 1)) / ρ t z -
          (∑ i, B t i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
          localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * ψ z - a t * ψ z)) =
      ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
        ((∑ i, fderiv ℝ (fun z' : EuStd =>
            (∑ j, A t i j z' * fderiv ℝ ψ z' (EuclideanSpace.single j 1)) * ρ t z') z
            (EuclideanSpace.single i 1)) / ρ t z -
          (∑ i, B t i z * fderiv ℝ ψ z (EuclideanSpace.single i 1)) -
          localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * ψ z - a t * ψ z) :=
    Sobolev.Euclidean.integral_adjoint_eq_integral_of_tsupport_subset hS.measurableSet hΩs hψ_supp
      (fun z => H1ComplDirichletToLp q (u t) (x z)) (ρ t)
      (fun z => localDivergence (I := I_hs) (G.metric t) α (X t) (x z))
      (fun _ => a t) (A t) (B t)
  obtain ⟨w, hw₀, hwm, hwd⟩ := hu.exists_timeH1_integral_euclidean α ψ
    hψ_smooth hψ_cpt (hψ_supp.trans hΩs)
  refine ⟨w, hw₀.trans (hm₀ 0 (fun z => f₀ (x z))), ?_, ?_⟩
  · filter_upwards [hwm] with t ht
    exact (hm₀ t (fun z => H1ComplDirichletToLp q (u t) (x z))).symm.trans ht
  · filter_upwards [hwd] with t ht
    rw [ht, ha]
    congr 1
    exact hm t (fun z => H1ComplDirichletToLp q (u t) (x z))
      (fun z => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z))

theorem IsWeakEvolutionSolution.exists_timeH1_integral_local
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (ψ : EuStd → ℝ)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z) ∧
      (fun t => ∫ z in Ω, ρ t z * (H1ComplDirichletToLp q (u t) (x z) * ψ z))
        =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (H1ComplDirichletToLp q (u t) (x z) * ψ z))) -
        (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z *
            ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
              fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ t z - B t i z * ρ t z * ψ z)) -
        ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) * (a t * ψ z) := by
  intro e x ρ A B
  obtain ⟨w, hw₀, hwm, hwd⟩ := hu.exists_timeH1_integral_local_adjoint α
    (subset_closure.trans hΩs) ψ hψ_smooth hψ_cpt hψ_supp
  refine ⟨w, hw₀, hwm, ?_⟩
  filter_upwards [hwd] with t ht
  rw [ht, integral_chart_adjoint_sub_potential_eq_neg_sum_integral q (G.metric t) α
    hΩ hΩc hΩs (X t) (u t) continuousOn_const hψ_smooth hψ_cpt hψ_supp]
  ring

theorem IsWeakEvolutionSolution.exists_timeH1_integral_spacetime
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (ψ : EuStd → ℝ)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let DU := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    ∃ w : timeH1 ℝ T,
      w.initial = ∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z) ∧
      (fun t => ∫ z in Ω, ρ t z * (U (t, z) * ψ z))
        =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] fun t =>
        (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (U (t, z) * ψ z))) -
        (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω,
          DU i (t, z) *
            ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
              fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ t z - B t i z * ρ t z * ψ z)) -
        ∫ z in Ω, ρ t z * U (t, z) * (a t * ψ z) := by
  intro e x ρ A B U DU
  obtain ⟨w, hw₀, hwm, hwd⟩ := hu.exists_timeH1_integral_local α hΩ hΩc hΩs ψ
    hψ_smooth hψ_cpt hψ_supp
  have hv := dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
  have hD : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin (Module.finrank ℝ EuN),
      (fun z => DU i (t, z)) =ᵐ[volume.restrict Ω]
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) : EuStd → ℝ) :=
    ae_all_iff.mpr (fun i => dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs
      (timeMeasure T) i u)
  refine ⟨w, hw₀, ?_, ?_⟩
  · filter_upwards [hwm, hv] with t ht htval
    rw [← ht]
    apply integral_congr_ae
    filter_upwards [htval] with z hz
    rw [hz]
  · filter_upwards [hwd, hv, hD] with t ht htval htderiv
    rw [ht]
    apply congrArg₂ (fun a b : ℝ => a - b)
    · apply congrArg₂ (fun a b : ℝ => a - b)
      · apply integral_congr_ae
        filter_upwards [htval] with z hz
        rw [hz]
      · apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        filter_upwards [htderiv i] with z hz
        rw [hz]
    · apply integral_congr_ae
      filter_upwards [htval] with z hz
      rw [hz]

theorem IsWeakEvolutionSolution.integral_time_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuN, (TangentSpace I_hs : M → Type _)⟯}
    {a : ℝ → ℝ} {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (ψ : EuStd → ℝ)
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc (0 : ℝ) T)) (hηT : η T = 0) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let DU := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u;
    -(∫ t, _root_.deriv η t * (∫ z in Ω, ρ t z * (U (t, z) * ψ z)) ∂timeMeasure T) -
      η 0 * (∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z)) =
        ∫ t, η t * ((∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (U (t, z) * ψ z))) -
        (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω,
          DU i (t, z) *
            ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
              fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ t z - B t i z * ρ t z * ψ z)) -
        ∫ z in Ω, ρ t z * U (t, z) * (a t * ψ z)) ∂timeMeasure T := by
  intro e x ρ A B U DU
  obtain ⟨w, hw₀, hwm, hwd⟩ := hu.exists_timeH1_integral_spacetime α hΩ hΩc hΩs ψ
    hψ_smooth hψ_cpt hψ_supp
  let m := fun t => ∫ z in Ω, ρ t z * (U (t, z) * ψ z)
  let I₀ := ∫ z in Ω, ρ 0 z * (f₀ (x z) * ψ z)
  let F := fun t => (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (U (t, z) * ψ z))) -
        (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω,
          DU i (t, z) *
            ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
              fderiv ℝ ψ z (EuclideanSpace.single j 1)) * ρ t z - B t i z * ρ t z * ψ z)) -
        ∫ z in Ω, ρ t z * U (t, z) * (a t * ψ z)
  change -(∫ t, _root_.deriv η t * m t ∂timeMeasure T) - η 0 * I₀ =
    ∫ t, η t * F t ∂timeMeasure T
  have hm : (∫ t, w.toFun t * _root_.deriv η t ∂timeMeasure T) =
      ∫ t, _root_.deriv η t * m t ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwm] with t ht
    rw [← ht]
    exact mul_comm _ _
  have hd : (∫ t, η t * w.deriv t ∂timeMeasure T) =
      ∫ t, η t * F t ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hwd] with t ht
    rw [ht]
  have hzero : w.toFun 0 = I₀ := by
    rw [timeH1.toFun_apply, intervalIntegral.integral_same, add_zero]
    exact hw₀
  have hb : w.toFun T * η T - w.toFun 0 * η 0 = -η 0 * I₀ := by
    rw [hηT, hzero]
    ring
  have hi := w.integral_mul_deriv_add_deriv_mul hT hη
  rw [hb, hm, hd] at hi
  linarith

theorem IsWeakEvolutionSolution.integral_local_adjoint_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩs : Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {φ : ℝ × EuStd → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφi : tsupport φ ⊆ univ ×ˢ Ω)
    (hφT : ∀ y, φ (T, y) = 0) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    (∫ t, ∫ z in Ω, ρ t z *
      (H1ComplDirichletToLp q (u t) (x z) * fderiv ℝ φ (t, z) (1, 0)) ∂volume ∂timeMeasure T) +
    (∫ t, (∫ z in Ω, ρ t z *
        ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
          (H1ComplDirichletToLp q (u t) (x z) * φ (t, z)))) +
      ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) *
        ((∑ i : Fin (Module.finrank ℝ EuN),
          fderiv ℝ (fun z' : EuStd =>
            (∑ j : Fin (Module.finrank ℝ EuN), A t i j z' *
              fderiv ℝ (fun y => φ (t, y)) z' (EuclideanSpace.single j 1)) * ρ t z') z
              (EuclideanSpace.single i 1)) / ρ t z -
          (∑ i : Fin (Module.finrank ℝ EuN), B t i z *
            fderiv ℝ (fun y => φ (t, y)) z (EuclideanSpace.single i 1)) -
          localDivergence (I := I_hs) (G.metric t) α (X t) (x z) * φ (t, z) - a t * φ (t, z))
      ∂volume ∂timeMeasure T) =
      -(∫ z in Ω, ρ 0 z * (f₀ (x z) * φ (0, z))) := by
  intro e x ρ A B
  let S := e '' interior (extChartAt I_hs α).target
  have hS : IsOpen S := e.toHomeomorph.isOpenMap _ isOpen_interior
  have hs {ψ : ℝ × EuStd → ℝ} (hψ : tsupport ψ ⊆ tsupport φ) (t : ℝ) :
      tsupport (fun z => ψ (t, z)) ⊆ Ω := by
    have h := tsupport_comp_subset_preimage ψ (f := fun z : EuStd => (t, z))
      (continuous_const.prodMk continuous_id)
    exact h.trans fun z hz => (hφi (hψ hz)).2
  have hm (ψ : EuStd → ℝ) (hψ : tsupport ψ ⊆ Ω) (t : ℝ) (F c : EuStd → ℝ) :
      (∫ z in S, ρ t z * (c z * (F z * ψ z))) =
        ∫ z in Ω, ρ t z * (c z * (F z * ψ z)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hΩs
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hψ h))]
    ring
  have hm₀ (ψ : EuStd → ℝ) (hψ : tsupport ψ ⊆ Ω) (t : ℝ) (F : EuStd → ℝ) :
      (∫ z in S, ρ t z * (F z * ψ z)) = ∫ z in Ω, ρ t z * (F z * ψ z) := by
    simpa only [one_mul] using hm ψ hψ t F (fun _ => 1)
  have h := hu.integral_euclidean_test hXcont hacont α hφ hφc
    (hφi.trans (Set.prod_mono Subset.rfl hΩs)) hφT
  refine (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_).trans
    (h.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [] with t
    exact (hm₀ (fun z => fderiv ℝ φ (t, z) (1, 0))
      (hs (tsupport_fderiv_apply_subset ℝ (1, 0)) t) t
      (fun z => H1ComplDirichletToLp q (u t) (x z))).symm
  · apply integral_congr_ae
    filter_upwards [] with t
    apply congrArg₂ (fun a b : ℝ => a + b)
    · exact (hm (fun z => φ (t, z)) (hs Subset.rfl t) t
        (fun z => H1ComplDirichletToLp q (u t) (x z))
        (fun z => (1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z))).symm
    · exact (Sobolev.Euclidean.integral_adjoint_eq_integral_of_tsupport_subset hS.measurableSet hΩs (hs Subset.rfl t)
        (fun z => H1ComplDirichletToLp q (u t) (x z)) (ρ t)
        (fun z => localDivergence (I := I_hs) (G.metric t) α (X t) (x z))
        (fun _ => a t) (A t) (B t)).symm
  · exact hm₀ (fun z => φ (0, z)) (hs Subset.rfl 0) 0 (fun z => f₀ (x z))

theorem IsWeakEvolutionSolution.integral_local_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      hX htrace f₀ u)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {φ : ℝ × EuStd → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφi : tsupport φ ⊆ univ ×ˢ Ω)
    (hφT : ∀ y, φ (T, y) = 0) :
    let e := toEuclidean (E := EuN)
    let x := fun z : EuStd => (extChartAt I_hs α).symm (e.symm z)
    let ρ := fun t z => chartDensityOnE (I := I_hs) (G.metric t) α (e.symm z)
    let A := fun t i j z => chartInvGramOnE (I := I_hs) (G.metric t) α i j (e.symm z)
    let B := fun t i z => chartCoeffOnE (I := I_hs) α (X t) i (e.symm z)
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let DU := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    (∫ t, ∫ z in Ω, ρ t z * (U (t, z) * fderiv ℝ φ (t, z) (1, 0)) ∂volume ∂timeMeasure T) +
    (∫ t, (∫ z in Ω, ρ t z *
        ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
          (U (t, z) * φ (t, z)))) -
      (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω, DU i (t, z) *
        ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
          fderiv ℝ (fun y => φ (t, y)) z (EuclideanSpace.single j 1)) * ρ t z -
            B t i z * ρ t z * φ (t, z))) -
      (∫ z in Ω, ρ t z * U (t, z) * (a t * φ (t, z))) ∂timeMeasure T) =
      -(∫ z in Ω, ρ 0 z * (f₀ (x z) * φ (0, z))) := by
  intro e x ρ A B U DU
  have hs (t : ℝ) : tsupport (fun z => φ (t, z)) ⊆ Ω := by
    have h := tsupport_comp_subset_preimage φ (f := fun z : EuStd => (t, z))
      (continuous_const.prodMk continuous_id)
    exact h.trans fun z hz => (hφi hz).2
  have hsc (t : ℝ) : HasCompactSupport (fun z => φ (t, z)) :=
    hΩc.of_isClosed_subset (isClosed_tsupport _) ((hs t).trans subset_closure)
  have hss (t : ℝ) : ContDiff ℝ ∞ (fun z => φ (t, z)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have h := hu.integral_local_adjoint_test hXcont hacont α
    (subset_closure.trans hΩs) hφ hφc hφi hφT
  have hv := dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
  have hD : ∀ᵐ t ∂timeMeasure T, ∀ i : Fin (Module.finrank ℝ EuN),
      (fun z => DU i (t, z)) =ᵐ[volume.restrict Ω]
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) : EuStd → ℝ) :=
    ae_all_iff.mpr (fun i => dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs
      (timeMeasure T) i u)
  refine (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_).trans h
  · apply integral_congr_ae
    filter_upwards [hv] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    rw [hz]
  · apply integral_congr_ae
    filter_upwards [hv, hD] with t ht htD
    rw [integral_chart_adjoint_sub_potential_eq_neg_sum_integral q (G.metric t) α
      hΩ hΩc hΩs (X t) (u t) continuousOn_const (hss t) (hsc t) (hs t)]
    have hm :
        (∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (U (t, z) * φ (t, z)))) =
        ∫ z in Ω, ρ t z *
          ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I_hs) G.metric t (x z) *
            (H1ComplDirichletToLp q (u t) (x z) * φ (t, z))) := by
      apply integral_congr_ae
      filter_upwards [ht] with z hz
      rw [hz]
    have hp : (∫ z in Ω, ρ t z * U (t, z) * (a t * φ (t, z))) =
        ∫ z in Ω, ρ t z * H1ComplDirichletToLp q (u t) (x z) * (a t * φ (t, z)) := by
      apply integral_congr_ae
      filter_upwards [ht] with z hz
      rw [hz]
    have hflux :
        (∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω, DU i (t, z) *
          ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
            fderiv ℝ (fun y => φ (t, y)) z (EuclideanSpace.single j 1)) * ρ t z -
              B t i z * ρ t z * φ (t, z))) =
        ∑ i : Fin (Module.finrank ℝ EuN), ∫ z in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z *
            ((∑ j : Fin (Module.finrank ℝ EuN), A t i j z *
              fderiv ℝ (fun y => φ (t, y)) z (EuclideanSpace.single j 1)) * ρ t z -
                B t i z * ρ t z * φ (t, z)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [htD i] with z hz
      rw [hz]
    rw [hm, hp, hflux]
    ring

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakEquationLocal.lean ======
