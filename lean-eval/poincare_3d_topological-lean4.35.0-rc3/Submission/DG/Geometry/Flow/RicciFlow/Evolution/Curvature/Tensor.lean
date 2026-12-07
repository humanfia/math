-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ThreeQuadratic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Tensor.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Evolution
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Analysis.Calculus.Multilinear
import Submission.DG.Geometry.Curvature.QuadraticTensor
import Submission.DG.Geometry.Curvature.RicciAction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ThreeQuadratic.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem coord_metric_spacetime_of_carrier_eq_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (hD : D.carrier = D.regular) (x₀ : M) :
    MetricFrameSpacetimeRegularityInFrameOnLocal S (coordInv S x₀)
      (coordInvDt S x₀) (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀) := by
  refine
    { metricSmooth := ?_
      nondegenerateGram := coordInvLocal S x₀
      inverseMetricDerivative := coordInvDerivLocal S hS x₀
      uniqueTimeDerivatives := fun t =>
        uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2)
      frameMetricSpacetimeSmooth := ?_
      frameMetricExtDerivTimeDerivative := ?_ }
  · intro x hx i j
    rw [hD]
    intro t ht
    have h := (coordMetricSmoothAt S hS x₀ ⟨t, ht⟩ x hx i j).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.contDiffWithinAt
  · intro i j
    rw [hD]
    exact hS.smoothMetric.frameCompSmooth _
      (coordinateFrameAt_isLocalFrame (I := I) x₀) i j
  · intro t x hx d a b
    have h := coordMetricDeriv S hS x₀ a b t t.2 x hx
      (coordinateFrameAt (I := I) x₀ d x)
    convert h using 1
    rw [mvfderiv_const_mul (I := I) (-2 : ℝ) (coordRicciMdiff S x₀ t x hx a b)]
    rfl

theorem riemann_hasDerivAt_three_quadratic_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (x₀ : M) (t : D.RegularTime)
    (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    HasDerivAt
      (fun s : ℝ => solutionCurvatureComponents S x₀ s x₀ m)
      (rmLap (coordInv S x₀ t x₀) (nab2RmComp S x₀ t x₀)
          (m 0) (m 1) (m 2) (m 3) +
        rmQuad (coordInv S x₀ t x₀) (rmComp S x₀ t x₀)
          (m 0) (m 1) (m 2) (m 3) -
        rmDrift (ricciOneUpCompInFrame S (coordInv S x₀)
          (coordinateFrameAt (I := I) x₀) t x₀) (rmComp S x₀ t x₀)
          (m 0) (m 1) (m 2) (m 3)) t := by
  let D' : RealTimeInterval :=
    { carrier := D.regular
      regular := D.regular
      initial := t
      initial_mem := t.2
      regular_subset := Set.Subset.rfl
      regular_isOpen := D.regular_isOpen
      regular_mem_nhds := fun ht => D.regular_isOpen.mem_nhds ht }
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS D.regular_subset Set.Subset.rfl
  have hreg := coord_metric_spacetime_of_carrier_eq_regular S' hS' rfl x₀
  have h := (rm04Evolution_at S' hS' x₀ (coordInvDt S' x₀) hreg ⟨t, t.2⟩ m).hasDerivAt
    (D.regular_isOpen.mem_nhds t.2)
  refine h.congr_deriv ?_
  rw [rmQuad_eq_b _ (rm04SymmOfSolution S x₀ t x₀)
    (coordInvSymmOn S x₀ t (coordinateFrameAt_mem (I := I) x₀))]
  simp only [neg_mul, sub_eq_add_neg]
  rfl

theorem riemann_hasDerivAt_three_quadratic_raised_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (x₀ : M) (t : D.RegularTime)
    (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    HasDerivAt
      (fun s : ℝ => S.base.rm04 s x₀ (fun q => coordBasisAt (I := I) x₀ (m q)))
      (roughLap0SField
          (S.family.metric t) (S.base.rm04 t) x₀
          (fun q => coordBasisAt (I := I) x₀ (m q)) +
        (∑ p, ∑ q, ∑ r, coordInv S x₀ t x₀ p q *
          (christoffelCurvCoeffAt (S.family.connection t) x₀ (m 0) (m 1) p r *
              rmComp S x₀ t x₀ r q (m 2) (m 3) -
            2 * christoffelCurvCoeffAt (S.family.connection t) x₀ p (m 0) (m 2) r *
              rmComp S x₀ t x₀ (m 1) q r (m 3) +
            2 * rmComp S x₀ t x₀ p (m 0) r (m 3) *
              christoffelCurvCoeffAt (S.family.connection t) x₀ (m 1) q (m 2) r)) -
        ((∑ p, ricciOneUpCompInFrame S (coordInv S x₀)
            (coordinateFrameAt (I := I) x₀) t x₀ (m 0) p *
              rmComp S x₀ t x₀ p (m 1) (m 2) (m 3)) +
          (∑ p, ricciOneUpCompInFrame S (coordInv S x₀)
            (coordinateFrameAt (I := I) x₀) t x₀ (m 1) p *
              rmComp S x₀ t x₀ (m 0) p (m 2) (m 3)) +
          (∑ p, ricciOneUpCompInFrame S (coordInv S x₀)
            (coordinateFrameAt (I := I) x₀) t x₀ (m 2) p *
              rmComp S x₀ t x₀ (m 0) (m 1) p (m 3)) +
          (∑ p, ricciOneUpCompInFrame S (coordInv S x₀)
            (coordinateFrameAt (I := I) x₀) t x₀ (m 3) p *
              rmComp S x₀ t x₀ (m 0) (m 1) (m 2) p))) t := by
  have h := riemann_hasDerivAt_three_quadratic_of_solution S hS x₀ t m
  have hlap := rm04LapFam_real S (t : ℝ) x₀ (m 0) (m 1) (m 2) (m 3)
  have hvec : vec4 (I := I)
      (coordBasisAt (I := I) x₀ (m 0)) (coordBasisAt (I := I) x₀ (m 1))
      (coordBasisAt (I := I) x₀ (m 2)) (coordBasisAt (I := I) x₀ (m 3)) =
      fun q => coordBasisAt (I := I) x₀ (m q) := by
    funext q
    fin_cases q <;> rfl
  rw [hvec] at hlap
  change rmLap _ _ _ _ _ _ = _ at hlap
  rw [hlap, rmQuad_eq_sum_raised _ _ _ (rmRaise S x₀ t)] at h
  simpa only [solutionCurvatureComponents_apply, coordBasisAt_coe, rmDrift] using h

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ThreeQuadratic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Tensor.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem curvatureQuadraticCombination_coord
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M) (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x
        (fun q => coordBasisAt (I := I) x (m q)) =
      bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 1) (m 2) (m 3) -
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 1) (m 3) (m 2) +
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 2) (m 1) (m 3) -
        bComp (coordInv S x t x) (rmComp S x t x) (m 0) (m 3) (m 1) (m 2) := by
  let basis := coordBasisAt (I := I) x
  let gInv := coordInv S x t x
  have hbasis : basis = coordinateFrameAtToBasis (I := I) x := by
    ext i
    simp [basis]
  have hinv : MetricInverseInBasis (I := I) (S.family.metric t) x basis gInv := by
    rw [hbasis]
    exact coordInvReal S x t
  have hRm (i j k l : CoordinateIdx (𝕜 := ℝ) E) :
      component0S (I := I) basis (S.base.rm04 t x) ![i, j, k, l] =
        rmComp S x t x i j k l := by
    change S.base.rm04 t x _ = S.base.rm04 t x _
    congr 1
    funext q
    fin_cases q <;> simp [basis, coordBasisAt_coe, vec4]
  have hB (a b c d : CoordinateIdx (𝕜 := ℝ) E) :
      bComp gInv (rmComp S x t x) a b c d =
        ∑ f, ∑ r, ∑ e, ∑ q, gInv f r * gInv e q *
          rmComp S x t x a e b f * rmComp S x t x c q d r := by
    unfold bComp
    rw [DifferentialGeometry.Tensor.SlotAlgebra.sum_rotate4_two]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hcomp := curvatureQuadraticCombination_component
    (S.family.metric t) basis gInv hinv (S.base.rm04 t) m
  simp only [hRm] at hcomp
  rw [← hB, ← hB, ← hB, ← hB] at hcomp
  exact hcomp

private theorem ricciDrift04_coord
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M) (m : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    ricciDrift04 (S.family.metric t) x
        (fun q => coordBasisAt (I := I) x (m q)) =
      rmDrift (ricciOneUpCompInFrame S (coordInv S x)
        (coordinateFrameAt (I := I) x) t x) (rmComp S x t x)
        (m 0) (m 1) (m 2) (m 3) := by
  let basis := coordBasisAt (I := I) x
  let gInv := coordInv S x t x
  have hbasis : basis = coordinateFrameAtToBasis (I := I) x := by
    ext i
    simp [basis]
  have hinv : MetricInverseInBasis (I := I) (S.family.metric t) x basis gInv := by
    rw [hbasis]
    exact coordInvReal S x t
  have hv : vec4 (I := I) (basis (m 0)) (basis (m 1)) (basis (m 2)) (basis (m 3)) =
      fun q => coordBasisAt (I := I) x (m q) := by
    funext q
    fin_cases q <;> rfl
  have hc := ricciDrift_comp (S.family.metric t) basis gInv hinv
    (m 0) (m 1) (m 2) (m 3)
  rw [hv] at hc
  change ricciDrift04 (S.family.metric t) x _ = _ at hc
  rw [hc]
  simp only [rmDrift, ricciOneUpCompInFrame, ricciCompInFrame, SolutionOn.ricciAt,
    SolutionFamily.ricciAt, rmComp, SolutionFamily.rm04, metricRm04_apply,
    basis, gInv, coordBasisAt_coe, SolutionOn.family_metric]

theorem riemann_tensor_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M) :
    HasDerivAt (fun s => S.base.rm04 s x)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
        (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
        ricciDrift04 (S.family.metric t) x) (t : ℝ) := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  let rhs := roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
    (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
    ricciDrift04 (S.family.metric t) x
  have h : HasDerivAt (fun s => e (S.base.rm04 s x)) (e rhs) (t : ℝ) := by
    apply ContinuousMultilinearMap.hasDerivAt_of_basis_eval (coordBasisAt (I := I) x)
    intro m
    have hcoord := riemann_hasDerivAt_three_quadratic_of_solution S hS x t m
    simp only [solutionCurvatureComponents_apply, ← coordBasisAt_coe] at hcoord
    refine hcoord.congr_deriv ?_
    change _ = rhs (fun q => coordBasisAt (I := I) x (m q))
    dsimp only [rhs]
    simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
    rw [curvatureQuadraticCombination_coord, ricciDrift04_coord,
      rmQuad_eq_b _ (rm04SymmOfSolution S x t x)
        (coordInvSymmOn S x t (coordinateFrameAt_mem (I := I) x))]
    have hlap := rm04LapFam_real S (t : ℝ) x (m 0) (m 1) (m 2) (m 3)
    have hv : vec4 (I := I)
        (coordBasisAt (I := I) x (m 0)) (coordBasisAt (I := I) x (m 1))
        (coordBasisAt (I := I) x (m 2)) (coordBasisAt (I := I) x (m 3)) =
        fun q => coordBasisAt (I := I) x (m q) := by
      funext q
      fin_cases q <;> rfl
    rw [hv] at hlap
    change rmLap _ _ _ _ _ _ = _ at hlap
    rw [hlap]
    ring
  have h' := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (t : ℝ) h
  change HasDerivAt (fun s => S.base.rm04 s x) rhs (t : ℝ) at h'
  exact h'

theorem riemann_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    HasDerivAt (fun s => S.base.rm04 s x v)
      (roughLap0SField (S.family.metric t) (S.base.rm04 t) x v -
        2 * curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x v -
        ricciDrift04 (S.family.metric t) x v) (t : ℝ) := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ v
  have h := (ev.comp e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (riemann_tensor_hasDerivAt_of_solution S hS t x)
  change HasDerivAt (fun s => S.base.rm04 s x v)
    ((roughLap0SField (S.family.metric t) (S.base.rm04 t) x -
      (2 : ℝ) • curvatureQuadraticCombination (S.family.metric t) (S.base.rm04 t) x -
      ricciDrift04 (S.family.metric t) x) v) (t : ℝ) at h
  simpa only [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, smul_eq_mul] using h

theorem riemann_differentiableAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M) :
    DifferentiableAt ℝ (fun s => S.base.rm04 s x) (t : ℝ) :=
  (riemann_tensor_hasDerivAt_of_solution S hS t x).differentiableAt

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Tensor.lean ======
