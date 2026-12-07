-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RicciRayleigh.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardPositiveSeed.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.RicciRayleigh
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Scalar
import Submission.DG.Geometry.Curvature.Sphere.ConstCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardRayleigh

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RicciRayleigh.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem ricciTensor_zero (v w : E3) :
    ricciTensor metric 0 v w = metric.inner 0 v w := by
  let : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩
  have hsec (u z : E3) :
      metricRm04StandardAt metric 0 u z z u =
        (1 / 2 : ℝ) *
          (metric.inner 0 u u * metric.inner 0 z z -
            metric.inner 0 u z * metric.inner 0 u z) := by
    simpa only [metric_inner_zero, pow_two] using metricRm04_zero u z
  have hRm := metricRm_of_sec metric 0 (1 / 2) hsec
  have hRic := ricci_of_rm metric 0 (1 / 2) hRm v w
  norm_num only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hRic
  simpa only [one_mul] using hRic

theorem leastUpperRicciAt_zero :
    leastUpperRicciAt metric (0 : E3) = 1 / 2 := by
  obtain ⟨v, hmin, _hminimal⟩ :=
    exists_unitSphere_minimizer_upperRicciRayleighAt metric (0 : E3)
  have hv : (v : E3) ≠ 0 :=
    Metric.ne_of_mem_sphere v.property one_ne_zero
  have hd : metric.inner 0 (v : E3) (v : E3) ≠ 0 :=
    ne_of_gt (metric.pos 0 v.val hv)
  rw [hmin]
  unfold upperRicciRayleighAt
  rw [metricScalarAt_zero, ricciTensor_zero]
  field_simp [hd]
  ring

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RicciRayleigh.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardPositiveSeed.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.leastUpperRicciAt_initial_tip
    (S : PartialStandardSolution) :
    leastUpperRicciAt (S.metric 0) (0 : E3) = 1 / 2 := by
  rw [S.initial]
  exact StandardCap.leastUpperRicciAt_zero

theorem PartialStandardSolution.exists_positive_upperRicci_seed_before
    (S : PartialStandardSolution) (t0 : ℝ)
    (ht0pos : 0 < t0) (ht0 : t0 ∈ S.domain) :
    ∃ a : ℝ, 0 < a ∧ a < t0 ∧ a ∈ S.domain ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ eta : ℝ, 0 < eta ∧
          ∀ x ∈ Metric.closedBall (0 : E3) r,
            eta ≤ leastUpperRicciAt (S.metric a) x := by
  have hzero : (0 : ℝ) ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos 0).mpr
      ⟨le_rfl, by simpa using S.lifetime_pos⟩
  have hc :=
    S.leastUpperRicciAt_continuousOn
      (0, (0 : E3)) ⟨hzero, mem_univ _⟩
  obtain ⟨delta, hdelta, hnear⟩ :=
    (Metric.continuousWithinAt_iff.mp hc)
      (1 / 4 : ℝ) (by norm_num)
  let a : ℝ := min (t0 / 2) (delta / 4)
  have ha : 0 < a := lt_min (half_pos ht0pos) (by positivity)
  have hat0 : a < t0 :=
    (min_le_left (t0 / 2) (delta / 4)).trans_lt
      (half_lt_self ht0pos)
  have hadelta : a ≤ delta / 4 :=
    min_le_right (t0 / 2) (delta / 4)
  have hquarter : delta / 4 < delta := by
    linarith only [hdelta]
  have ht0life :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t0).mp ht0
  have haD : a ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos a).mpr
      ⟨ha.le,
        (ENNReal.ofReal_le_ofReal hat0.le).trans_lt ht0life.2⟩
  refine ⟨a, ha, hat0, haD, delta / 4, by positivity,
    1 / 4, by norm_num, ?_⟩
  intro x hx
  have hdist : dist (a, x) (0, (0 : E3)) < delta := by
    rw [Prod.dist_eq]
    change max (dist a 0) (dist x 0) < delta
    refine max_lt_iff.mpr ⟨?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos ha]
      exact hadelta.trans_lt hquarter
    · exact (Metric.mem_closedBall.mp hx).trans_lt hquarter
  have hclose := hnear (x := (a, x)) ⟨haD, mem_univ x⟩ hdist
  change dist (leastUpperRicciAt (S.metric a) x)
    (leastUpperRicciAt (S.metric 0) (0 : E3)) < (1 / 4 : ℝ) at hclose
  rw [S.leastUpperRicciAt_initial_tip, Real.dist_eq] at hclose
  have hlower := (abs_lt.mp hclose).1
  linarith only [hlower]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardPositiveSeed.lean ======
