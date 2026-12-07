-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientCurvatureRank.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientRankOne.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceShrinkerReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientProductExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientRankProduct.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplitting.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.ClosedRankTrichotomy
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Curvature.Flatness
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorEigenvalues
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorVanishing
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureRank
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Complete
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.UniversalCover
import Submission.DG.Geometry.Curvature.DimensionThree.UniversalCover
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CylinderPreservation
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.GlobalCurvatureSurface
import Submission.DG.Geometry.Curvature.RicciNonnegativeConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingFactor
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureTrichotomy
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ForwardFlatness
import Submission.DG.Geometry.Flow.RicciFlow.Solution.ProductFactor
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalSurfaceProductEuclidean
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Topology.Manifold.ULift
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.AncientProduct
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.AncientNullPlane

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientCurvatureRank.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_curvatureOperatorImageAt_finrank_eq_on_past_interval
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hR : ∀ t < T, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ t₀ < T, ∃ q : ℕ, (q = 0 ∨ q = 1 ∨ q = 3) ∧
      ∀ t ≤ t₀, ∀ x,
        Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q := by
  classical
  let rank (t : ℝ) (x : M) : ℕ :=
    Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
      ⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩)
  let values : Set ℕ := {q | ∃ t < T, ∃ x, rank t x = q}
  let x₀ : M := Classical.choice inferInstance
  have hvalues : values.Nonempty := ⟨rank (T-1) x₀, T-1, by linarith, x₀, rfl⟩
  obtain ⟨s, hs, x, hx⟩ : sInf values ∈ values := Nat.sInf_mem hvalues
  let t₀ := s - 1
  have ht₀ : t₀ < T := by dsimp [t₀]; linarith
  have hconstant : ∀ t ≤ t₀, ∀ y, rank t y = sInf values := by
    intro t ht y
    have hts : t < s := by dsimp [t₀] at ht; linarith
    have htT : t < T := hts.trans hs
    apply le_antisymm
    · rw [← hx]
      exact curvatureOperatorImageAt_finrank_le_at_later_time S hS hdim hts
        (fun r hr => hreg (hr.2.trans_lt hs))
        (fun r hr => hR r (hr.2.trans_lt hs)) y x
    · exact Nat.sInf_le ⟨t, htT, y, rfl⟩
  refine ⟨t₀, ht₀, sInf values, ?_, hconstant⟩
  have htri := curvatureOperatorImageAt_finrank_trichotomy_at_later_time S hS hdim
    (s := t₀-1) (t := t₀) (by linarith)
    (fun r hr => hreg (hr.2.trans_lt ht₀))
    (fun r hr => hR r (hr.2.trans_lt ht₀)) x₀
  change rank t₀ x₀ = 0 ∨ rank t₀ x₀ = 1 ∨ rank t₀ x₀ = 3 at htri
  rwa [hconstant t₀ le_rfl x₀] at htri

theorem exists_curvatureOperatorImageAt_finrank_eq_on_past_interval_of_complete_ancient
    [ConnectedSpace M] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {T : ℝ} (hreg : Iio T ⊆ D.regular)
    (hcomplete : ∀ t < T, RiemannianMetricComplete (I := I) (S.family.metric t)) :
    ∃ t₀ < T, ∃ q : ℕ, (q = 0 ∨ q = 1 ∨ q = 3) ∧
      ∀ t ≤ t₀, ∀ x,
        Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q := by
  apply exists_curvatureOperatorImageAt_finrank_eq_on_past_interval S hS hdim hreg
  intro t ht x
  exact curvatureOperator_nonnegative_of_complete_ancient S hS
    (fun r hr => D.regular_subset (hreg (hr.trans_lt ht)))
    (fun r hr => hreg (hr.trans ht))
    (fun r hr => hcomplete r (hr.trans_lt ht)) hdim x

section Nonflat

variable [SigmaCompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem rm04_eq_zero_of_image_finrank_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hzero : Module.finrank ℝ (curvatureOperatorImageAt g x
      (metricAlgebraicCurvatureTensorAt g x)) = 0) : metricRm04At g x = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero g x hdim
  let _ : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  have hrange := Submodule.finrank_eq_zero.mp hzero
  rw [curvatureOperatorImageAt_eq_range] at hrange
  refine ContinuousLinearMap.ext fun v => ?_
  have hmem : curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x) v ∈
      (curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x)).range := ⟨v, rfl⟩
  rw [hrange] at hmem
  exact hmem

theorem curvatureOperatorImageAt_finrank_pos_of_complete_ancient_nonflat
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ a b : ℝ, a < b → b ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    (hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.base.metric t) x ≠ 0)
    {t : ℝ} (ht : t ≤ T) (x : M) :
    0 < Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR (r : ℝ) (hr : r ≤ T) (z : M) :
      metricAlgebraicCurvatureTensorAt (S.base.metric r) z ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
    curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun q hq => hcarrier (hq.trans hr))
      (fun q hq => hregular (hq.trans_le hr))
      (fun q hq => hcomplete q (hq.trans hr)) hdim z
  apply Nat.pos_of_ne_zero
  intro hzero
  have hrank (y : M) : Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) y
      (metricAlgebraicCurvatureTensorAt (S.base.metric t) y)) = 0 := by
    have heq := curvatureOperatorImageAt_finrank_eq_at_right_endpoint S hS hdim
      (a := t - 1) (b := t) (by linarith)
      (fun r hr => hcarrier (hr.2.trans ht))
      (fun r hr => hregular (hr.2.trans_le ht))
      (fun r hr => hR r (hr.2.trans ht)) y x
    exact heq.trans hzero
  obtain ⟨s, hs, y, hy⟩ := hnonflat
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hle := curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval S hS hdim
      (a := s - 1) (by linarith) hst
      (fun r hr => hcarrier (hr.2.trans ht))
      (fun r hr => hregular (hr.2.trans_le ht))
      (fun r hr => hR r (hr.2.trans ht)) y x
    exact hy (rm04_eq_zero_of_image_finrank_eq_zero _ y hdim
      (Nat.eq_zero_of_le_zero (hle.trans_eq hzero)))
  · exact hy (rm04_eq_zero_of_image_finrank_eq_zero _ y hdim (hrank y))
  · have hflat (z : M) : normSq0S (S.base.metric t) z 4 (S.base.rm04 t z) = 0 := by
      have hz := rm04_eq_zero_of_image_finrank_eq_zero _ z hdim (hrank z)
      apply (normSq0S_eq_zero_iff _ z 4 _).mpr
      exact hz
    have hz := curvature_normSq_eq_zero_on_Icc_of_eq_zero_at_left S hS hts
      (fun r hr => hcarrier (hr.2.trans hs))
      (fun r hr => hregular (hr.2.trans_le hs))
      (hcomplete t ht) (hbound t s hts hs) hflat s ⟨hts.le, le_rfl⟩ y
    exact hy ((normSq0S_eq_zero_iff _ y 4 _).mp hz)


theorem curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ a b : ℝ, a < b → b ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    (hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.base.metric t) x ≠ 0)
    {s : ℝ} (hs : s ≤ T) (x₀ : M) (v w : TangentSpace I x₀)
    (hplane : 0 < (S.base.metric s).inner x₀ v v * (S.base.metric s).inner x₀ w w -
      ((S.base.metric s).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (S.base.metric s) x₀ v w w v = 0)
    {t : ℝ} (ht : t ≤ s) (x : M) :
    Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1 := by
  have hR (r : ℝ) (hr : r ≤ T) (z : M) :
      metricAlgebraicCurvatureTensorAt (S.base.metric r) z ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
    curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun q hq => hcarrier (hq.trans hr))
      (fun q hq => hregular (hq.trans_le hr))
      (fun q hq => hcomplete q (hq.trans hr)) hdim z
  have hpos (r : ℝ) (hr : r ≤ T) (z : M) :=
    curvatureOperatorImageAt_finrank_pos_of_complete_ancient_nonflat
      S hS hdim hcarrier hregular hcomplete hbound hnonflat hr z
  have htri := curvatureOperatorImageAt_finrank_trichotomy_at_right_endpoint
    S hS hdim (a := s - 1) (b := s) (by linarith)
    (fun r hr => hcarrier (hr.2.trans hs))
    (fun r hr => hregular (hr.2.trans_le hs))
    (fun r hr => hR r (hr.2.trans hs))
  have hone : ∀ z, Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric s) z
      (metricAlgebraicCurvatureTensorAt (S.base.metric s) z)) = 1 := by
    rcases htri with hz | ho | hthree
    · have h := hpos s hs x₀
      have heq := hz x₀
      exact False.elim ((Nat.ne_of_gt h) heq)
    · exact ho
    · have hp := leastCurvatureOperatorEigenvalueAt_pos_of_image_finrank_eq_three
        (S.base.metric s) x₀ hdim (metricAlgebraicCurvatureTensorAt (S.base.metric s) x₀)
        (hR s hs x₀) (hthree x₀)
      have hoperator := Perelman.KappaSolutions.curvatureOperatorPositiveAt_of_leastCurvatureOperatorEigenvalueAt_pos
        (S.base.metric s) x₀ hdim hp
      have hsec := (Perelman.KappaSolutions.curvatureOperatorPositiveAt_iff_sectional (S.base.metric s) x₀ hdim).mp
        hoperator v w hplane
      rw [hnull] at hsec
      exact False.elim (lt_irrefl 0 hsec)
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hle := curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval S hS hdim
      (a := t - 1) (by linarith) hlt
      (fun r hr => hcarrier (hr.2.trans hs))
      (fun r hr => hregular (hr.2.trans_le hs))
      (fun r hr => hR r (hr.2.trans hs)) x x₀
    have hu := hle.trans_eq (hone x₀)
    exact Nat.le_antisymm hu (hpos t (ht.trans hs) x)
  · exact hone x

end Nonflat

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientCurvatureRank.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientRankOne.lean ======
section


noncomputable section

open Bundle Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem rank_le_one_on_closed_past [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T a : ℝ} (ha : a < T)
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ u v : ℝ, u < v → v ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    (hpast : ∀ t ≤ a, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1) :
    ∀ t ≤ T, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D₀ := RealTimeInterval.infiniteClosed a a le_rfl
  let U := S.timeRestrict D₀
  have hU : IsSolutionOn U := isSolutionOn_timeRestrict hS
    (fun r hr => hcarrier (hr.trans ha.le)) (fun r hr => hregular (hr.trans ha))
  obtain ⟨N, htop, hcs, hmanifold, ht2, hσ, G, Phi, hconn, _, _, _, _, hp⟩ :=
    exists_positive_surface_global_product_on_closed_past_of_curvatureOperatorImage_rank_eq_one
      (show a ≤ a from le_rfl) U hU hdim
      (fun t ht => hcomplete t (ht.trans ha.le)) hpast
  let _ := htop
  let _ := hcs
  let _ := hmanifold
  let _ := ht2
  let _ := hσ
  let _ := hconn
  let V := S.pullback Phi
  have hV : IsSolutionOn V := hS.pullback S Phi
  have hdim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod]; simp
  have hcomp (r : ℝ) (hr : r ≤ T) : RiemannianMetricComplete (V.base.metric r) :=
    riemannianMetricComplete_pullbackMetricCross (hcomplete r hr) Phi
  have hRic (r : ℝ) (hr : r ≤ T) (x : N × ℝ) (v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
      0 ≤ ricciTensor (V.base.metric r) x v v :=
    ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ x
      (curvatureOperator_nonnegative_of_complete_ancient V hV
        (fun q hq => hcarrier (hq.trans hr)) (fun q hq => hregular (hq.trans_le hr))
        (fun q hq => hcomp q (hq.trans hr)) hdim3 x) v
  have hinit : V.base.metric a = cylinderMetric (G.base.metric a) := by
    change Diffeomorph.pullbackMetricCross (S.base.metric a) Phi = _
    rw [show Diffeomorph.pullbackMetricCross (S.base.metric a) Phi =
      (G.base.metric a).prod (euclideanMetric (E := ℝ)) from hp a le_rfl]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.prod_inner, cylinderMetric_inner]
    change _ + inner ℝ (v.2 : ℝ) (w.2 : ℝ) = _
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hnegative (t : ℝ) (ht : t < T) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ 1 := by
    by_cases hta : t ≤ a
    · exact (hpast t hta x).le
    have hat : a < t := lt_of_not_ge hta
    have hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc (a - 1) t, ∀ y,
        normSq0S (V.base.metric r) y 4 (V.base.rm04 r y) ≤ K := by
      obtain ⟨K, hK, hKbound⟩ := hbound (a - 1) t (by linarith) ht.le
      refine ⟨K, hK, fun r hr y => ?_⟩
      change normSq0S (Diffeomorph.pullbackMetricCross (S.base.metric r) Phi) y 4
        (metricRm04At (Diffeomorph.pullbackMetricCross (S.base.metric r) Phi) y) ≤ K
      rw [riemannNormSq_cross]
      exact hKbound r hr (Phi y)
    have hr := curvatureOperatorImageAt_finrank_le_one_of_initial_cylinder V hV
      (a₀ := a - 1) (by linarith) hat
      (fun r hr => hcarrier (hr.2.trans ht.le))
      (fun r hr => hregular (hr.2.trans_lt ht))
      (hcomp (a - 1) (by linarith)) hcurv
      (fun r hr => hRic r (hr.2.trans ht.le)) (by simp) (G.base.metric a) hinit
      t ⟨hat.le, le_rfl⟩ (Phi.symm x)
    have heq : Module.finrank ℝ (curvatureOperatorImageAt (V.base.metric t) (Phi.symm x)
        (metricAlgebraicCurvatureTensorAt (V.base.metric t) (Phi.symm x))) =
        Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
          (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) := by
      unfold metricAlgebraicCurvatureTensorAt
      rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ _ hdim3,
        ← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ _ hdim]
      change DimensionThree.metricCurvatureOperatorRankAt
        (Diffeomorph.pullbackMetricCross (S.base.metric t) Phi) (Phi.symm x) hdim3 = _
      rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric,
        DimensionThree.metricCurvatureOperatorRankAt_localPull _ _ _ _ hdim3 hdim]
      simp only [Phi.apply_symm_apply]
    exact heq ▸ hr
  intro t ht x
  have hclosed := isClosed_curvatureOperatorImageAt_finrank_le_on_closed_set S hS hdim x 1
    isClosed_Iic hcarrier
  apply (hclosed.closure_subset ?_).1
  have hsub : Iio T ⊆ {r : ℝ | Module.finrank ℝ
      (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) ≤ 1} ∩ Iic T :=
    fun r hr => ⟨hnegative r hr x, (show r < T from hr).le⟩
  apply closure_mono hsub
  rw [closure_Iio]
  exact ht

open Geometry.Riemannian.Topology in
theorem curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_rank_one
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.base.metric t))
    (hbound : ∀ u v : ℝ, u < v → v ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ C)
    {s : ℝ} (hs : s ≤ T) (x₀ : M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric s) x₀
      (metricAlgebraicCurvatureTensorAt (S.base.metric s) x₀)) = 1) :
    ∀ t ≤ T, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.base.metric t) x ≠ 0 := by
    refine ⟨s, hs, x₀, ?_⟩
    intro hz
    have hzero := (DimensionThree.metricCurvatureOperatorRankAt_eq_zero_iff
      (S.base.metric s) x₀ hdim).mpr hz
    rw [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (S.base.metric s) x₀ hdim] at hzero
    exact zero_ne_one (hzero.symm.trans hrank)
  have hpositive (t : ℝ) (ht : t ≤ T) (x : M) : 0 < Module.finrank ℝ
      (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) :=
    curvatureOperatorImageAt_finrank_pos_of_complete_ancient_nonflat
      S hS hdim hcarrier hregular hcomplete hbound hnonflat ht x
  have hR (r : ℝ) (hr : r ≤ T) (x : M) :
      metricAlgebraicCurvatureTensorAt (S.base.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
    curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun q hq => hcarrier (hq.trans hr)) (fun q hq => hregular (hq.trans_le hr))
      (fun q hq => hcomplete q (hq.trans hr)) hdim x
  have hpast (t : ℝ) (ht : t ≤ s - 1) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1 := by
    have hts : t < s := by linarith
    have hle := curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval
      S hS hdim (a := t - 1) (by linarith) hts
      (fun r hr => hcarrier (hr.2.trans hs))
      (fun r hr => hregular (hr.2.trans_le hs))
      (fun r hr => hR r (hr.2.trans hs)) x x₀
    have hpos := hpositive t (hts.le.trans hs) x
    have hleOne := hle.trans_eq hrank
    exact Nat.le_antisymm hleOne hpos
  let _ : Inhabited M := ⟨x₀⟩
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := M)
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let U := S.universalCover
  have hU : IsSolutionOn U := hS.universalCover S
  have hcomp (t : ℝ) (ht : t ≤ T) : RiemannianMetricComplete (U.base.metric t) :=
    S.universalCover_complete t (hcomplete t ht)
  have hbounded (u v : ℝ) (huv : u < v) (hv : v ≤ T) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : UniversalCover M,
        normSq0S (U.base.metric t) x 4 (metricRm04At (U.base.metric t) x) ≤ C := by
    obtain ⟨C, hC, hb⟩ := hbound u v huv hv
    refine ⟨C, hC, fun t ht x => ?_⟩
    change normSq0S (UniversalCover.liftedMetric (S.base.metric t)) x 4
      (metricRm04At (UniversalCover.liftedMetric (S.base.metric t)) x) ≤ C
    rw [UniversalCover.normSq0S_metricRm04At_liftedMetric]
    exact hb t ht (UniversalCover.proj x)
  have hupper := rank_le_one_on_closed_past U hU hdim (a := s - 1) (by linarith)
    hcarrier hregular hcomp hbounded (fun t ht x =>
      (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
        (S.base.metric t) x hdim).trans (hpast t ht (UniversalCover.proj x)))
  intro t ht x
  let y : UniversalCover M := ⟨x, ⟦PathConnectedSpace.somePath x₀ x⟧⟩
  have hy := hupper t ht y
  have heq := UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
    (S.base.metric t) y hdim
  have hle : Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) ≤ 1 := heq ▸ hy
  have hpos := hpositive t ht x
  omega

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/AncientRankOne.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingFrontier.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.DimensionThree
  (flow_time_slice_dichotomy_of_sectionalCurvature_eq_zero_at_later_time)
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientSplittingFrontierTopology : TopologicalSpace F.M := F.topology
local instance ancientSplittingFrontierCharted : ChartedSpace H F.M := F.charted
local instance ancientSplittingFrontierSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSplittingFrontierC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientSplittingFrontierC2 : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
  change IsManifold I ∞ F.M
  infer_instance
local instance ancientSplittingFrontierT2 : T2Space F.M := F.t2
local instance ancientSplittingFrontierSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientSplittingFrontierT2TangentBundle :
    T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance ancientSplittingFrontierInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientSplittingFrontierLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientSplittingFrontierSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

def NullPlaneUniversalCoverSplitting : Prop :=
  ∀ (t₀ : ℝ), t₀ ≤ 0 →
    Module.finrank ℝ E = 3 →
    (∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t)) →
    (∀ t : ℝ, t ≤ 0 → PointedFlowNonnegativeCurvatureOperator (I := I) F t) →
    (∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C) →
    PointedFlowNotFlat (I := I) F →
    ∀ (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀),
      0 <
        (F.S.family.metric t₀).inner x₀ v₀ v₀ *
          (F.S.family.metric t₀).inner x₀ w₀ w₀ -
            ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2 →
      F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0 →
      ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
        let _ : TopologicalSpace G.M := G.topology
        let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
        let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
        let _ : IsManifold (𝓡 2) 1 G.M :=
          IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
        let _ : T2Space G.M := G.t2
        let _ : SigmaCompactSpace G.M := G.sigmaCompact
        ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
          (∀ t : ℝ, t < 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
          (∀ y : G.M, 0 < G.S.scalar 0 y) ∧
          ∀ (t : ℝ), t < 0 → ∀ (y : G.M) (s : ℝ)
            (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
            (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
              (G.S.family.metric t).inner y v w + a * c

theorem ancient_fixed_universal_cover_product_of_null_plane_of_nullPlaneSplitting
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0)
    (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (hsplit : NullPlaneUniversalCoverSplitting (I := I) F) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  obtain ⟨G, hG⟩ :=
    hsplit t₀ ht₀ hdim hcomplete hcurvature hbounded hnotFlat x₀ v₀ w₀ hplane hnull
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : IsManifold (𝓡 2) 1 G.M :=
    IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
  let _ : T2Space G.M := G.t2
  let _ : SigmaCompactSpace G.M := G.sigmaCompact
  obtain ⟨Phi, hscalarG, hscalar0, hprod⟩ := hG
  exact ancient_fixed_universal_cover_product_of_negative_time_metric_product
    (I := I) F G Phi hconnected hcomplete hscalarG hscalar0 hprod

omit [I.Boundaryless] in
theorem nullPlane_curvatureOperatorImageAt_finrank_cone_membership
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (t : ℝ) (ht : t ≤ 0) :
    ∀ x : F.M,
      (⟨metricRm04At (I := I) (F.S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.base.metric t) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
  intro x
  have h := pointedFlow_metricAlgebraicCurvatureTensorAt_mem_nonnegativeCone
    F hcurvature t ht x
  simpa only [metricAlgebraicCurvatureTensorAt] using h

theorem nullPlane_slice_dichotomy_at_t₀
    (hconnected : ConnectedSpace F.M)
    (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    (metricScalarAt (I := I) (F.S.base.metric t₀) x₀ = 0 ∧
      ∀ x : F.M, curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric t₀) x
        ⟨metricRm04At (I := I) (F.S.base.metric t₀) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric t₀) x⟩ = 0) ∨
    (0 < metricScalarAt (I := I) (F.S.base.metric t₀) x₀ ∧
      ∀ x : F.M, Module.finrank ℝ
        (curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) x
          ⟨metricRm04At (I := I) (F.S.base.metric t₀) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t₀) x⟩) = 1) := by
  let _ : ConnectedSpace F.M := hconnected
  have hreg : Set.Icc (t₀ - 1) t₀ ⊆ ancientTimeInterval.regular := by
    intro r hr
    simp only [ancientTimeInterval_regular, Set.mem_Iio]
    linarith [hr.2, ht₀]
  have hvw : LinearIndependent ℝ ![v₀, w₀] :=
    Geometry.Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      (I := I) (F.S.base.metric t₀) x₀ v₀ w₀
      (by simpa only [Geometry.Riemannian.sectionalCurvatureDenominator_def,
          SolutionOn.family] using hplane)
  have hsec : Geometry.Riemannian.sectionalCurvature (I := I)
      (F.S.base.metric t₀) x₀ v₀ w₀ = 0 :=
    Geometry.Riemannian.sectionalCurvature_eq_zero_of_metricRm04At_vec4_eq_zero
      (I := I) (F.S.base.metric t₀) x₀ v₀ w₀
      (by simpa only [SolutionFamily.rm04, metricRm04_apply] using hnull)
  have h := flow_time_slice_dichotomy_of_sectionalCurvature_eq_zero_at_later_time
    (S := F.S) F.isSolution hdim (s := t₀ - 1) (t := t₀) (by linarith) hreg
    (fun r hr => nullPlane_curvatureOperatorImageAt_finrank_cone_membership F hcurvature r
      (hr.2.trans ht₀.le))
    (x₀ := x₀) v₀ w₀ hvw hsec
  exact h.1

theorem nullPlane_curvatureOperatorImageAt_finrank_le_one_on_past
    (hconnected : ConnectedSpace F.M)
    (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∀ t : ℝ, t ≤ t₀ → ∀ x : F.M,
      Module.finrank ℝ
        (curvatureOperatorImageAt (I := I) (F.S.base.metric t) x
          ⟨metricRm04At (I := I) (F.S.base.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t) x⟩) ≤ 1 := by
  let _ : ConnectedSpace F.M := hconnected
  have hdich := nullPlane_slice_dichotomy_at_t₀ F hconnected hdim hcurvature t₀ ht₀
    x₀ v₀ w₀ hplane hnull
  have hslice : ∀ y : F.M, Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) y
        ⟨metricRm04At (I := I) (F.S.base.metric t₀) y,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric t₀) y⟩) ≤ 1 := by
    intro y
    rcases hdich with ⟨_, hendo⟩ | ⟨_, hrank⟩
    · have hzero : Module.finrank ℝ
          (curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) y
            ⟨metricRm04At (I := I) (F.S.base.metric t₀) y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (F.S.base.metric t₀) y⟩) = 0 := by
        rw [curvatureOperatorImageAt_eq_range, hendo y]
        simp
      rw [hzero]
      exact Nat.zero_le 1
    · rw [hrank y]
  intro t ht x
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hreg : Set.Icc t t₀ ⊆ ancientTimeInterval.regular := by
      intro r hr
      simp only [ancientTimeInterval_regular, Set.mem_Iio]
      linarith [hr.2, ht₀]
    have hmono := curvatureOperatorImageAt_finrank_le_at_later_time (S := F.S) F.isSolution hdim
      hlt hreg
      (fun r hr => nullPlane_curvatureOperatorImageAt_finrank_cone_membership F hcurvature r
        (hr.2.trans ht₀.le)) x x₀
    exact hmono.trans (hslice x₀)
  · exact hslice x

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplittingFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceShrinkerReduction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.Topology
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section BackwardSliceComponents

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance backwardSliceShrinkerReductionTopology : TopologicalSpace F.M := F.topology
local instance backwardSliceShrinkerReductionCharted : ChartedSpace H F.M := F.charted
local instance backwardSliceShrinkerReductionSmooth : IsManifold I ∞ F.M := F.smooth
local instance backwardSliceShrinkerReductionT2 : T2Space F.M := F.t2
local instance backwardSliceShrinkerReductionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance backwardSliceShrinkerReductionTangentT2 :
    T2Space (TangentBundle I F.M) := F.t2TangentBundle

theorem exists_backward_slice_asymptotic_shrinker_of_antitone_compactness_rigidity
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (_hdim : 2 ≤ Module.finrank ℝ E)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (_hescape : Tendsto tau atTop atTop)
    (h : ∃ (q : ℕ → F.M) (p : F.M),
      AntitoneOn (intrinsicReducedVolume F.S 0 p) (Set.Ioi 0) ∧
      backwardSliceApproximateMetricCompactness F hF tau htau q ∧
      backwardSliceLimitGradientShrinker F tau htau q p) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         ConnectedSpace L.M ∧
         (∃ x : L.M, metricScalarAt (I := I) L.metric x ≠ 0) ∧
         ∃ f : C^∞⟮I, L.M; ℝ⟯, gradientRicciSoliton (I := I) L.metric f 1) := by
  obtain ⟨q, p, hmono, hcompact, hrigid⟩ := h
  exact ⟨q, exists_backward_slice_asymptotic_shrinker_of_blowdownInput F hF tau htau q p
    hmono hcompact hrigid⟩

end BackwardSliceComponents

section NullPlane

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance backwardSliceShrinkerAncientTopology : TopologicalSpace F.M := F.topology
local instance backwardSliceShrinkerAncientCharted : ChartedSpace H F.M := F.charted
local instance backwardSliceShrinkerAncientSmooth : IsManifold I ∞ F.M := F.smooth
local instance backwardSliceShrinkerAncientC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance backwardSliceShrinkerAncientC2 : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
  change IsManifold I ∞ F.M
  infer_instance
local instance backwardSliceShrinkerAncientT2 : T2Space F.M := F.t2
local instance backwardSliceShrinkerAncientSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance backwardSliceShrinkerAncientTangentT2 :
    T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance backwardSliceShrinkerAncientInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance backwardSliceShrinkerAncientLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance backwardSliceShrinkerAncientSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

omit [I.Boundaryless] in
private theorem rmNormSq_eq_zero_of_curvatureOperatorImageAt_finrank_eq_zero
    (hdim : Module.finrank ℝ E = 3) (t : ℝ) (x : F.M)
    (hzero : Module.finrank ℝ (curvatureOperatorImageAt (I := I) (F.S.base.metric t) x
      ⟨metricRm04At (I := I) (F.S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.base.metric t) x⟩) = 0) :
    F.rmNormSq (I := I) t x = 0 := by
  have hbot : curvatureOperatorImageAt (I := I) (F.S.base.metric t) x
      ⟨metricRm04At (I := I) (F.S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.base.metric t) x⟩ = ⊥ :=
    Submodule.finrank_eq_zero.mp hzero
  have hop : curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric t) x
      ⟨metricRm04At (I := I) (F.S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.base.metric t) x⟩ = 0 := by
    refine ContinuousLinearMap.ext fun a => ?_
    have ha : curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric t) x
        ⟨metricRm04At (I := I) (F.S.base.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (F.S.base.metric t) x⟩ a ∈
        (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric t) x
          ⟨metricRm04At (I := I) (F.S.base.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t) x⟩).range := ⟨a, rfl⟩
    rw [← curvatureOperatorImageAt_eq_range] at ha
    rw [hbot] at ha
    simpa using ha
  have hrm : metricRm04At (I := I) (F.S.base.metric t) x = 0 :=
    DimensionThree.metricRm04At_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
      (I := I) (F.S.base.metric t) x hdim hop
  have hrm' : F.S.base.rm04 t x = 0 := by
    have h1 : F.S.base.rm04 t x =
        metricRm04 (I := I) (M := F.M) (F.S.base.metric t) x := rfl
    rw [h1, metricRm04_apply, hrm]
  rw [show F.rmNormSq (I := I) t x = Tensor0SBundle.normSq0S (I := I)
      (F.S.base.metric t) x 4 (F.S.base.rm04 t x) from by
    simp only [PointedFlowData.rmNormSq, SolutionOn.family_metric]]
  rw [hrm']
  simp only [Tensor0SBundle.normSq0S, Tensor0SBundle.inner0S,
    Tensor0SBundle.MetricFiberData.inner, map_zero]

theorem nullPlane_scalar_pos_and_rank_one_at_negative_time
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    0 < metricScalarAt (I := I) (F.S.base.metric t₀) x₀ ∧
      ∀ x : F.M, Module.finrank ℝ
        (curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) x
          ⟨metricRm04At (I := I) (F.S.base.metric t₀) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t₀) x⟩) = 1 := by
  let _ : ConnectedSpace F.M := hconnected
  rcases nullPlane_slice_dichotomy_at_t₀ F hconnected hdim hcurvature t₀ ht₀ x₀ v₀ w₀
    hplane hnull with ⟨_, hendo⟩ | hpositive
  · exfalso
    have hflat : ∀ x : F.M, F.rmNormSq (I := I) t₀ x = 0 := by
      intro x
      have hbot : curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) x
          ⟨metricRm04At (I := I) (F.S.base.metric t₀) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t₀) x⟩ = ⊥ := by
        rw [curvatureOperatorImageAt_eq_range, hendo x]
        simp
      exact rmNormSq_eq_zero_of_curvatureOperatorImageAt_finrank_eq_zero F hdim t₀ x
        (Submodule.finrank_eq_zero.mpr hbot)
    obtain ⟨C, hC0, hC⟩ := hbounded (t₀ - 1) 0 (by linarith) le_rfl
    have hcurv : ∃ K : ℝ, ∀ t ∈ Set.Icc t₀ 0, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ K :=
      ⟨C, fun t ht x => hC t ⟨by linarith [ht.1], ht.2⟩ x⟩
    have hflatAll : ∀ t ∈ Set.Icc t₀ 0, ∀ x : F.M, F.rmNormSq (I := I) t x = 0 :=
      complete_forward_flatness F ht₀
        (fun t ht => by simpa only [ancientTimeInterval_carrier, Set.mem_Iic] using ht.2)
        (fun t ht => by
          simpa only [ancientTimeInterval_regular, Set.mem_Iio] using ht.2)
        (fun t ht => hcomplete t ht.2) hcurv hflat
    obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hnotFlat
    rcases lt_or_ge t₁ t₀ with hlt | hle
    · have hreg : Set.Icc t₁ t₀ ⊆ ancientTimeInterval.regular := by
        intro r hr
        simp only [ancientTimeInterval_regular, Set.mem_Iio]
        exact lt_of_le_of_lt hr.2 ht₀
      have hcone : ∀ r ∈ Set.Icc t₁ t₀, ∀ x : F.M,
          (⟨metricRm04At (I := I) (F.S.base.metric r) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric r) x⟩ :
            algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) :=
        fun r hr => nullPlane_curvatureOperatorImageAt_finrank_cone_membership F hcurvature r
          (le_of_lt (lt_of_le_of_lt hr.2 ht₀))
      have hrank := curvatureOperatorImageAt_finrank_le_at_later_time (S := F.S)
        F.isSolution hdim hlt hreg hcone x₁ x₀
      have hzero : Module.finrank ℝ (curvatureOperatorImageAt (I := I)
          (F.S.base.metric t₁) x₁
          ⟨metricRm04At (I := I) (F.S.base.metric t₁) x₁,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.base.metric t₁) x₁⟩) = 0 := by
        have hbot : curvatureOperatorImageAt (I := I) (F.S.base.metric t₀) x₀
            ⟨metricRm04At (I := I) (F.S.base.metric t₀) x₀,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (F.S.base.metric t₀) x₀⟩ = ⊥ := by
          rw [curvatureOperatorImageAt_eq_range, hendo x₀]
          simp
        exact Nat.le_zero.mp (hrank.trans_eq (Submodule.finrank_eq_zero.mpr hbot))
      exact hx₁ (rmNormSq_eq_zero_of_curvatureOperatorImageAt_finrank_eq_zero F hdim t₁ x₁ hzero)
    · exact hx₁ (hflatAll t₁ ⟨hle, ht₁⟩ x₁)
  · exact hpositive

end NullPlane

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardSliceShrinkerReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientProductExtension.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u v w uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{w, uE, uH} (I := I) ancientTimeInterval)

local instance productExtensionTopology : TopologicalSpace F.M := F.topology
local instance productExtensionCharted : ChartedSpace H F.M := F.charted
local instance productExtensionSmooth : IsManifold I ∞ F.M := F.smooth
local instance productExtensionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance productExtensionT2 : T2Space F.M := F.t2
local instance productExtensionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance productExtensionInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance productExtensionLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance productExtensionSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

set_option backward.isDefEq.respectTransparency false in
theorem ancient_fixed_universal_cover_product_of_surface_product
    (F : PointedFlowData.{max u v, uE, uH} (I := I) ancientTimeInterval)
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (N : Type v) [TopologicalSpace N]
    [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
    [IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (h : ℝ → SmoothRiemannianMetric
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
    (Phi : (N × ℝ) ≃ₘ⟮
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(ℝ, ℝ), I⟯
        UniversalCover F.M)
    (hscalar : ∀ t < 0, ∀ y : N, 0 < metricScalarAt (h t) y)
    (hproduct : ∀ t < 0, Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Phi =
        (h t).prod (euclideanMetric (E := ℝ))) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{max u v, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Psi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) (ULift.{u} N) :=
    DifferentialGeometry.Topology.uliftChartedSpace
      (DifferentialGeometry.Topology.Morse.MorseModel 2) N
  let _ : IsManifold 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞
      (ULift.{u} N) :=
    DifferentialGeometry.Topology.isManifold_ulift
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N
  let PsiU : (ULift.{u} N) ≃ₘ⟮
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ N :=
    (DifferentialGeometry.Topology.uliftDiffeomorph
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N).symm
  let e := (morseModelEuclideanModelEquiv 2).toHomeomorph
  let L := morseModelEuclideanModelEquiv 2
  have hcompat : ∀ y : DifferentialGeometry.Topology.Morse.MorseModel 2,
      (𝓡 2) (e y) = L (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) y) :=
    fun _ => rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} N) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := ULift.{u} N) e
  let _ : IsManifold (𝓡 2) ∞ (ULift.{u} N) :=
    DifferentialGeometry.Manifold.isManifold_transHomeomorph (M := ULift.{u} N)
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) (𝓡 2) e L hcompat
  let PsiM : (ULift.{u} N) ≃ₘ⟮(𝓡 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ (ULift.{u} N) :=
    DifferentialGeometry.Manifold.diffeomorphChartedSpaceTransHomeomorph
      (M := ULift.{u} N) 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)
      (𝓡 2) e L hcompat
  let PsiN : (ULift.{u} N) ≃ₘ⟮(𝓡 2),
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)⟯ N := PsiM.trans PsiU
  let Psi : ((ULift.{u} N) × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M :=
    (PsiN.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans Phi
  let U : SolutionOn (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := (ULift.{u} N) × ℝ) ancientTimeInterval := F.S.universalCover.pullback Psi
  have hU : IsSolutionOn U :=
    IsSolutionOn.pullback F.S.universalCover (F.isSolution.universalCover F.S) Psi
  let g : ℝ → SmoothRiemannianMetric (𝓡 2) (ULift.{u} N) :=
    fun t => (U.family.metric t).sliceFst (0 : ℝ)
  have hUprod (t : ℝ) (ht : t < 0) :
      U.family.metric t = (Diffeomorph.pullbackMetricCross (h t) PsiN).prod
        (euclideanMetric (E := ℝ)) := by
    change Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t))
      ((PsiN.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans Phi) = _
    rw [← Diffeomorph.pullbackMetricCross_trans, hproduct t ht,
      Diffeomorph.pullbackMetricCross_prodCongr, Diffeomorph.pullbackMetricCross_refl]
  have hslice (t : ℝ) (ht : t < 0) :
      g t = Diffeomorph.pullbackMetricCross (h t) PsiN := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    change ((U.family.metric t).sliceFst (0 : ℝ)).inner y v w = _
    rw [SmoothRiemannianMetric.sliceFst_inner, hUprod t ht,
      SmoothRiemannianMetric.prod_inner]
    simp
  have hUprod' (t : ℝ) (ht : t < 0) :
      U.family.metric t = (g t).prod (euclideanMetric (E := ℝ)) := by
    rw [hslice t ht]
    exact hUprod t ht
  have hUprod0 : U.family.metric 0 = (g 0).prod (euclideanMetric (E := ℝ)) :=
    hU.smoothMetric.eq_sliceFst_prod_at_terminal_of_lt
      (by intro t ht; simpa using ht) (euclideanMetric (E := ℝ)) (0 : ℝ) hUprod'
  have hUall : ∀ t ∈ ancientTimeInterval.carrier,
      U.family.metric t = (g t).prod (euclideanMetric (E := ℝ)) := by
    intro t ht
    have ht0 : t ≤ 0 := by simpa using ht
    rcases lt_or_eq_of_le ht0 with hlt | rfl
    · exact hUprod' t hlt
    · exact hUprod0
  have hg : IsSolutionOn ({ base := { metric := g } } :
      SolutionOn (I := 𝓡 2) (M := ULift.{u} N) ancientTimeInterval) :=
    isSolutionOn_sliceFst_of_prod_euclidean U hU hUall
  let xcover : UniversalCover F.M := ⟨F.basepoint, ⟦Path.refl F.basepoint⟧⟩
  let G : PointedFlowData.{max u v, 0, 0} (I := 𝓡 2) ancientTimeInterval := {
    M := ULift.{u} N
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := PsiN.symm (Phi.symm xcover).1
    S := { base := { metric := g } }
    isSolution := hg }
  have hpositive : ∀ t < 0, ∀ y : G.M, 0 < G.S.scalar t y := by
    intro t ht y
    change 0 < metricScalarAt (g t) y
    rw [hslice t ht, metricScalar_cross]
    exact hscalar t ht (PsiN y)
  have hinner : ∀ t < 0, ∀ (y : G.M) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
        (G.S.family.metric t).inner y v w + a * c := by
    intro t ht y s v w a c
    have heq := congrArg
      (fun m => m.inner (y, s) (v, a) (w, c)) (hUprod' t ht)
    change (Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)) Psi).inner
        (y, s) (v, a) (w, c) = ((g t).prod (euclideanMetric (E := ℝ))).inner
          (y, s) (v, a) (w, c) at heq
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner] at heq
    have he : (euclideanMetric (E := ℝ)).inner s a c = a * c := by
      change inner ℝ a c = a * c
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [he] at heq
    exact heq
  have hpositive0 := splitSurface_scalar_pos_at_zero_of_negative_product F hdim G Psi
    hcomplete hcurvature hbounded hpositive hinner
  exact ancient_fixed_universal_cover_product_of_negative_time_metric_product
    F G Psi hconnected hcomplete hpositive hpositive0 hinner

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientProductExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientRankProduct.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance rankProductTopology : TopologicalSpace F.M := F.topology
local instance rankProductCharted : ChartedSpace H F.M := F.charted
local instance rankProductSmooth : IsManifold I ∞ F.M := F.smooth
local instance rankProductC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance rankProductT2 : T2Space F.M := F.t2
local instance rankProductSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance rankProductInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance rankProductLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance rankProductSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

set_option backward.isDefEq.respectTransparency false in
theorem ancient_fixed_universal_cover_product_of_rank_one
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    {s : ℝ} (hs : s < 0) (x₀ : F.M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (F.S.family.metric s) x₀
      ⟨metricRm04At (F.S.family.metric s) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (F.S.family.metric s) x₀⟩) = 1) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Psi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology F.M := ChartedSpace.secondCountable_of_sigmaCompact H F.M
  let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀' : UniversalCover F.M := ⟨x₀, ⟦PathConnectedSpace.somePath default x₀⟧⟩
  let U := F.S.universalCover
  have hU : IsSolutionOn U := F.isSolution.universalCover F.S
  have hUc (t : ℝ) (ht : t < 0) : RiemannianMetricComplete (U.family.metric t) :=
    F.S.universalCover_complete t ⟨hcomplete t ht.le⟩
  have hUb (a b : ℝ) (hab : a < b) (hb : b < 0) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : UniversalCover F.M,
        DifferentialGeometry.Tensor0SBundle.normSq0S (U.family.metric t) x 4
          (metricRm04At (U.family.metric t) x) ≤ C := by
    obtain ⟨C, hC, hc⟩ := hbounded a b hab hb.le
    refine ⟨C, hC, ?_⟩
    intro t ht x
    change DifferentialGeometry.Tensor0SBundle.normSq0S
      (UniversalCover.liftedMetric (F.S.family.metric t)) x 4
      (metricRm04At (UniversalCover.liftedMetric (F.S.family.metric t)) x) ≤ C
    rw [UniversalCover.normSq0S_metricRm04At_liftedMetric]
    exact hc t ht (UniversalCover.proj x)
  have hrU : Module.finrank ℝ (curvatureOperatorImageAt (U.family.metric s) x₀'
      ⟨metricRm04At (U.family.metric s) x₀',
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (U.family.metric s) x₀'⟩) = 1 :=
    (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
      (F.S.family.metric s) x₀' hdim).trans hrank
  obtain ⟨N, htop, hcs, hman, ht2, hσ, h, Phi, _, _, _, _, hprod, hscalar⟩ :=
    exists_positive_surface_product_of_rank_one_of_complete_ancient
      U hU hdim
      (by simpa only [ancientTimeInterval_regular] using Set.Subset.refl (Set.Iio (0 : ℝ)))
      hUc hUb hs x₀' hrU
  let _ := htop
  let _ := hcs
  let _ := hman
  let _ := ht2
  let _ := hσ
  exact ancient_fixed_universal_cover_product_of_surface_product
    F hdim hconnected hcomplete hcurvature hbounded N h Phi hscalar hprod

theorem ancient_fixed_universal_cover_product_of_negative_time_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  have hrank := (nullPlane_scalar_pos_and_rank_one_at_negative_time
    F hdim hconnected hcomplete hcurvature hbounded hnotFlat t₀ ht₀ x₀ v₀ w₀
    hplane hnull).2 x₀
  exact ancient_fixed_universal_cover_product_of_rank_one
    F hdim hconnected hcomplete hcurvature hbounded ht₀ x₀ hrank

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientRankProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplitting.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance nullProductTopology : TopologicalSpace F.M := F.topology
private local instance nullProductCharted : ChartedSpace H F.M := F.charted
private local instance nullProductSmooth : IsManifold I ∞ F.M := F.smooth
private local instance nullProductC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
private local instance nullProductT2 : T2Space F.M := F.t2
private local instance nullProductSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance nullProductInhabited : Inhabited F.M := ⟨F.basepoint⟩
private local instance nullProductLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
private local instance nullProductSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancient_fixed_universal_cover_product_of_curvatureOperatorImage_rank_eq_one
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hrank : ∀ t ≤ (0 : ℝ), ∀ x : F.M,
      Module.finrank ℝ (curvatureOperatorImageAt (F.S.family.metric t) x
        (metricAlgebraicCurvatureTensorAt (F.S.family.metric t) x)) = 1) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology F.M := ChartedSpace.secondCountable_of_sigmaCompact H F.M
  let U := F.S.universalCover
  have hU : IsSolutionOn U := F.isSolution.universalCover F.S
  have hcomp (t : ℝ) (ht : t ≤ 0) : RiemannianMetricComplete (U.family.metric t) :=
    F.S.universalCover_complete t ⟨hcomplete t ht⟩
  have hr (t : ℝ) (ht : t ≤ 0) (x : UniversalCover F.M) :
      Module.finrank ℝ (curvatureOperatorImageAt (U.family.metric t) x
        (metricAlgebraicCurvatureTensorAt (U.family.metric t) x)) = 1 :=
    (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
      (F.S.family.metric t) x hdim).trans (hrank t ht (UniversalCover.proj x))
  obtain ⟨N, htop, hcs, hmanifold, ht2, hσ, S, Phi, hconn, hsimply, hS, hc, hs, hp⟩ :=
    exists_positive_surface_global_product_on_closed_past_of_curvatureOperatorImage_rank_eq_one
      (show (0 : ℝ) ≤ 0 from le_rfl) U hU hdim hcomp hr
  let _ := htop
  let _ := hcs
  let _ := hmanifold
  let _ := ht2
  let _ := hσ
  let _ := hconn
  let G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval :=
    { M := N
      topology := htop
      charted := hcs
      smooth := hmanifold
      t2 := ht2
      sigmaCompact := hσ
      t2TangentBundle := inferInstance
      basepoint := (Phi.symm (⟨F.basepoint, ⟦Path.refl F.basepoint⟧⟩ : UniversalCover F.M)).1
      S := S
      isSolution := hS }
  refine ⟨G, hconn, hsimply, fun t ht => (hc t ht).complete, hs, Phi, ?_⟩
  intro t ht y s v w a c
  have hmetric := congrArg (fun g => g.inner (y, s) (v, a) (w, c)) (hp t ht)
  have hpb := Diffeomorph.pullbackMetricCross_inner
    (U.family.metric t) Phi (y, s) (v, a) (w, c)
  have hprod := SmoothRiemannianMetric.prod_inner (S.family.metric t)
    (euclideanMetric (E := ℝ)) (y, s) (v, a) (w, c)
  have heuc : (euclideanMetric (E := ℝ)).inner s a c = a * c := by
    change inner ℝ a c = a * c
    rw [RCLike.inner_apply]
    simp only [conj_trivial]
    ring
  exact hpb.symm.trans (hmetric.trans (hprod.trans
    (congrArg (fun z : ℝ => (S.family.metric t).inner y v w + z) heuc)))

theorem ancient_fixed_universal_cover_product_of_terminal_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (x₀ : F.M) (v w : TangentSpace I x₀)
    (hplane : 0 < (F.S.base.metric 0).inner x₀ v v * (F.S.base.metric 0).inner x₀ w w -
      ((F.S.base.metric 0).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (F.S.base.metric 0) x₀ v w w v = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  let _ : ConnectedSpace F.M := hconnected
  have hnonflat : ∃ t ≤ (0 : ℝ), ∃ x : F.M, metricRm04At (F.S.base.metric t) x ≠ 0 := by
    obtain ⟨t, ht, x, hx⟩ := hnotFlat
    refine ⟨t, ht, x, ?_⟩
    intro hz
    apply hx
    exact (DifferentialGeometry.Tensor0SBundle.normSq0S_eq_zero_iff _ x 4 _).mpr hz
  apply ancient_fixed_universal_cover_product_of_curvatureOperatorImage_rank_eq_one
    F hdim hconnected hcomplete
  intro t ht x
  exact curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
    F.S F.isSolution hdim (fun _ hr => hr) (fun _ hr => hr)
    (fun r hr => ⟨hcomplete r hr⟩) hbounded hnonflat le_rfl x₀ v w hplane hnull ht x


theorem ancient_fixed_universal_cover_product_of_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.family.metric t).inner y v w + a * c := by
  rcases lt_or_eq_of_le ht₀ with hneg | rfl
  · exact ancient_fixed_universal_cover_product_of_negative_time_null_plane
      F hdim hconnected hcomplete hcurvature hbounded hnotFlat t₀ hneg x₀ v₀ w₀
      hplane hnull
  · have hzero := ancient_leastCurvatureOperatorEigenvalueAt_eq_zero_of_null_plane
      F hdim hcurvature 0 le_rfl x₀ v₀ w₀ hplane hnull
    obtain ⟨v, w, hgram, hnullneg⟩ :=
      exists_negative_time_null_plane_of_terminal_least_eigenvalue_eq_zero
        F.S F.isSolution hdim ancientTimeInterval_carrier ancientTimeInterval_regular
        (fun t ht => pointedFlow_metricAlgebraicCurvatureTensorAt_mem_nonnegativeCone
          F hcurvature t ht) x₀ hzero (s := -1) (by norm_num)
    exact ancient_fixed_universal_cover_product_of_negative_time_null_plane
      F hdim hconnected hcomplete hcurvature hbounded hnotFlat (-1) (by norm_num)
      x₀ v w hgram hnullneg

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientSplitting.lean ======
