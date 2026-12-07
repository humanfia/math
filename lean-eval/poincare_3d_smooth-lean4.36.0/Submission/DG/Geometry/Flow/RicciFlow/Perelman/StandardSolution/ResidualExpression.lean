-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CanonicalCurvatureEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CurvatureExpression.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ResidualExpression.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionResidual
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.Binary
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Metric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CanonicalCurvatureEvolution.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tensor_deriv_of_basis {ι : Type*} [Finite ι] {s : ℕ} {x : M}
    (basis : Module.Basis ι ℝ (TangentSpace I x))
    (T : ℝ → Tensor0SSpace s I x) (Tdot : Tensor0SSpace s I x) (J : Set ℝ) (t : ℝ)
    (h : ∀ m : Fin s → ι, HasDerivWithinAt (fun r => component0S basis (T r) m)
      (component0S basis Tdot m) J t) : HasDerivWithinAt T Tdot J t := by
  classical
  let _ := Fintype.ofFinite ι
  let b := tensor0SBasis (I := I) basis s
  have hh := HasDerivWithinAt.sum (u := Finset.univ) (fun m _ => (h m).smul_const (b m))
  have he : (∑ m, fun r => component0S basis (T r) m • b m) = T := by
    funext r
    rw [Finset.sum_apply]
    simpa only [b, ← tensor0SBasis_repr] using (tensor0SBasis (I := I) basis s).sum_repr (T r)
  have he' : (∑ m, component0S basis Tdot m • b m) = Tdot := by
    simpa only [b, ← tensor0SBasis_repr] using (tensor0SBasis (I := I) basis s).sum_repr Tdot
  rw [he, he'] at hh
  exact hh

variable [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [BoundarylessManifold I M]

theorem hasDerivWithinAt_curvature_canonical_residual {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) :
    HasDerivWithinAt (fun r => nablaKRm04Field S r k x)
      (metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + rmResidualField S t k x)
      D.carrier (t : ℝ) := by
  classical
  let g := S.base.metric (t : ℝ)
  let frame := smoothOrthoFrame (I := I) g x
  let U := smoothOrthoOpen (I := I) (M := M) x
  have hU : IsOpen U := smoothOrthoOpen_open (I := I) (M := M) x
  have hx : x ∈ U := mem_smoothOrthoOpen (I := I) (M := M) x
  have hframe : IsLocalFrameOn I E ∞ frame U := smoothOrtho_local (I := I) g x
  have horthU (y : M) (hy : y ∈ U) (i j : Fin (Module.finrank ℝ E)) :
      g.inner y (frame i y) (frame j y) = if i = j then (1 : ℝ) else 0 :=
    smoothOrthoFrame_orthonormal (I := I) g x (interior_subset hy) i j
  obtain ⟨hf, baseDt, chrDt, hrm, hchr, hchrId, hswap⟩ :=
    towerDataAt S hS t frame hframe hU horthU
  have hevol : ∀ j : ℕ, ∀ (y : M) (hy : y ∈ U) (m : Fin (4 + j) → Fin (Module.finrank ℝ E)),
      HasDerivWithinAt
        (fun r => tensor0SComponent (nablaKRm04Field S r j y) (fun i => frame i y) m)
        (tensor0SComponent
          (metricTrace0S2TensorInBasis (hf.toBasisAt hy) identityInvMetric
            (nablaKRm04Field S (t : ℝ) (j + 2) y) + rmResidualField S t j y)
          (fun i => frame i y) m) D.carrier (t : ℝ) := by
    intro j
    induction j with
    | zero =>
        intro y hy m
        have ho (i j : Fin (Module.finrank ℝ E)) :
            g.inner y ((hf.toBasisAt hy) i) ((hf.toBasisAt hy) j) =
              if i = j then (1 : ℝ) else 0 := by
          rw [hf.toBasisAt_coe hy i, hf.toBasisAt_coe hy j]
          exact horthU y hy i j
        simpa only [rmResidualField, hf.toBasisAt_coe hy] using
          (e0Residual S hS t (Idx := Fin (Module.finrank ℝ E))).2 y (hf.toBasisAt hy) ho m
    | succ j ih =>
        intro y hy m
        simpa only [rmResidualField] using
          (resStarNext_spec S j t frame hf hU horthU baseDt chrDt hrm hchr hchrId hswap
            (rmResidualField S t j) (rmResidualField_cost S hS t j) ih).2 y hy m
  let basis := hf.toBasisAt hx
  have horth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    simpa only [basis, hf.toBasisAt_coe hx] using horthU x hx i j
  let L := metricTrace0S2TensorInBasis basis identityInvMetric
    (nablaKRm04Field S (t : ℝ) (k + 2) x)
  have hd : HasDerivWithinAt (fun r => nablaKRm04Field S r k x)
      (L + rmResidualField S t k x) D.carrier (t : ℝ) := by
    apply tensor_deriv_of_basis basis
    intro m
    have hh := hevol k x hx m
    simp only [component0S_apply, tensor0SComponent, L, basis, hf.toBasisAt_coe hx] at hh ⊢
    convert hh using 1
  have hL : metricTraceFirstTwo0STensor g (nablaKRm04Field S (t : ℝ) (k + 2) x) = L := by
    apply tensor0SSpace_ext (4 + k) x
    intro v
    rw [metricTraceFirstTwo0STensor_apply, metricTrace0S2TensorInBasis_apply]
    exact metricTraceFirstTwo0SAt_eq_sum_basis g basis identityInvMetric
      (metricInverseInBasis_identity_of_orthonormal g basis horth) _ v
  exact hd.congr_deriv (congrArg (fun V : Tensor0SSpace (4 + k) I x =>
    V + rmResidualField S t k x) hL.symm)

theorem covariantTimeDerivWithin_curvature_canonical_residual {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) :
    covariantTimeDerivWithin S.base.metric (fun r => nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + rmResidualField S t k x +
      ricciTimeCorrection (S.base.metric (t : ℝ)) (nablaKRm04Field S (t : ℝ) k x) := by
  have hd := (hasDerivWithinAt_curvature_canonical_residual S hS k t x).derivWithin
    (uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds t.2))
  exact congrArg (fun V : Tensor0SSpace (4 + k) I x =>
    V + ricciTimeCorrection (S.base.metric (t : ℝ)) (nablaKRm04Field S (t : ℝ) k x)) hd
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CanonicalCurvatureEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CurvatureExpression.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

inductive CurvatureExpression : ℕ → Type where
  | curvature (k : ℕ) : CurvatureExpression (4 + k)
  | zero (s : ℕ) : CurvatureExpression s
  | add {s : ℕ} (A B : CurvatureExpression s) : CurvatureExpression s
  | smul {s : ℕ} (c : ℝ) (A : CurvatureExpression s) : CurvatureExpression s
  | product {s q : ℕ} (A : CurvatureExpression s) (B : CurvatureExpression q) :
      CurvatureExpression (s + q)
  | perm {s s' : ℕ} (e : Fin s ≃ Fin s') (A : CurvatureExpression s) : CurvatureExpression s'
  | trace {s : ℕ} (A : CurvatureExpression (s + 2)) : CurvatureExpression s

def CurvatureExpression.spatialDerivative : {s : ℕ} →
    CurvatureExpression s → CurvatureExpression (s + 1)
  | _, .curvature k => .curvature (k + 1)
  | _, .zero s => .zero (s + 1)
  | _, .add A B => .add A.spatialDerivative B.spatialDerivative
  | _, .smul c A => .smul c A.spatialDerivative
  | _, .product (s := s) (q := q) A B =>
      .add (.perm (leibnizLeftEquiv s q) (.product A.spatialDerivative B))
        (.perm (leibnizRightEquiv s q) (.product A B.spatialDerivative))
  | _, .perm e A => .perm (frontExtendEquiv e) A.spatialDerivative
  | s, .trace A => .trace (.perm (traceNablaShuffle s) A.spatialDerivative)

private def baseTerm (e : Fin 8 ≃ Fin 8) : CurvatureExpression 4 :=
  .trace (.trace (.perm e (.product (.curvature 0) (.curvature 0))))

def CurvatureExpression.baseResidual : CurvatureExpression 4 :=
  .add (.add (.add (.add (.add (.add (.add
    (.smul (-2) (baseTerm btPermE)) (.smul 2 (baseTerm σBt2)))
    (.smul (-2) (baseTerm σBt3))) (.smul 2 (baseTerm σBt4)))
    (baseTerm σD1)) (baseTerm σD2)) (baseTerm σD3)) (baseTerm σD4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def CurvatureExpression.eval {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) : {s : ℕ} → CurvatureExpression s →
      Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) s
  | _, .curvature k => nablaKRm04Field S t k
  | _, .zero _ => 0
  | _, .add A B => A.eval S t + B.eval S t
  | _, .smul c A => c • A.eval S t
  | _, .product A B => tensor0SFieldProduct ∞ (A.eval S t) (B.eval S t)
  | _, .perm e A => Tensor0SField.domDomCongr ∞ e (A.eval S t)
  | _, .trace A => metricTraceFirstTwoField (S.family.metric t) (A.eval S t)

variable [CompleteSpace E]

theorem CurvatureExpression.eval_spatialDerivative_realizes {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) {s : ℕ} (A : CurvatureExpression s) :
    TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s (S.family.connection t) (A.eval S t) (A.spatialDerivative.eval S t) := by
  induction A with
  | curvature k => exact nablaKRm04Field_realizes S t k
  | zero s => exact zero_realizes_nabla s (S.family.connection t)
  | add A B ihA ihB => exact ihA.add ihB
  | smul c A ih => exact ih.smul c
  | product A B ihA ihB =>
      exact nabla0S_product_realizes (S.family.connection t) (A.eval S t) (B.eval S t)
        (A.spatialDerivative.eval S t) (B.spatialDerivative.eval S t) ihA ihB
  | perm e A ih =>
      exact totalNabla0SRealizes_domDomCongr (S.family.connection t) e
        (A.eval S t) (A.spatialDerivative.eval S t) ih
  | trace A ih =>
      have hmc : IsMetricCompatible (S.family.connection t) (S.family.metric t) := by
        simpa only [SolutionOn.family_connection, SolutionFamily.connection, SolutionOn.family_metric] using
          leviCivitaConnectionOfMetric_isMetricCompatible (S.base.metric t)
      exact nablaRealizes_metricTraceFirstTwo (S.family.connection t) (S.family.metric t) hmc
        (A.eval S t) (A.spatialDerivative.eval S t) ih

theorem CurvatureExpression.eval_spatialDerivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) {k : ℕ} (A : CurvatureExpression (4 + k)) :
    A.spatialDerivative.eval S t = stNabla S t (A.eval S t) :=
  totalNabla0SRealizes_unique (A.eval_spatialDerivative_realizes S t) (stNabla_realizes S t _)

theorem CurvatureExpression.eval_baseResidual {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) :
    CurvatureExpression.baseResidual.eval S t = e0Field S t := by
  rfl
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/CurvatureExpression.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ResidualExpression.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.PDE.RicciFlow

def CurvatureExpression.sumFin {s : ℕ} : (n : ℕ) →
    (Fin n → CurvatureExpression s) → CurvatureExpression s
  | 0, _ => .zero s
  | n + 1, A => .add (A 0) (CurvatureExpression.sumFin n (fun q => A q.succ))

def CurvatureExpression.binaryContraction (k a b : ℕ)
    (e : Fin ((4 + a) + (4 + b)) ≃ Fin ((4 + k) + 4)) : CurvatureExpression (4 + k) :=
  .trace (.trace (.perm e (.product (.curvature a) (.curvature b))))

def CurvatureExpression.gamma (k : ℕ) : CurvatureExpression (4 + (k + 1)) :=
  .add (.add
    (.smul (-1) (sumFin (4 + k) (fun q => binaryContraction (k + 1) 1 k (sigmaRic1 k q))))
    (.smul (-1) (sumFin (4 + k) (fun q => binaryContraction (k + 1) 1 k (sigmaRic2 k q)))))
    (sumFin (4 + k) (fun q => binaryContraction (k + 1) 1 k (sigmaRic3 k q)))

def CurvatureExpression.comm (k : ℕ) : CurvatureExpression (4 + (k + 1)) :=
  .smul (-1) (.add (.add
    (sumFin (4 + k) (fun q => binaryContraction (k + 1) 1 k (sigmaDiffA k q)))
    (sumFin (4 + k) (fun q => binaryContraction (k + 1) 0 (k + 1) (sigmaDiffB k q))))
    (sumFin (4 + (k + 1)) (fun q =>
      if hq : q.val = 0 then binaryContraction (k + 1) (k + 1) 0 (sigmaCurv0 k)
      else binaryContraction (k + 1) (k + 1) 0 (sigmaCurvPos k q hq))))

def CurvatureExpression.residual : (k : ℕ) → CurvatureExpression (4 + k)
  | 0 => baseResidual
  | k + 1 => .add (.add (residual k).spatialDerivative (.smul (-1) (comm k)))
      (.smul (-1) (gamma k))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem CurvatureExpression.eval_sumFin {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) {s : ℕ} (n : ℕ)
    (A : Fin n → CurvatureExpression s) :
    (sumFin n A).eval S t = ∑ q : Fin n, (A q).eval S t := by
  induction n with
  | zero => simp only [sumFin, eval, Fin.sum_univ_zero]
  | succ n ih =>
      change (A 0).eval S t + (sumFin n (fun q => A q.succ)).eval S t = _
      rw [ih, Fin.sum_univ_succ]

variable [CompleteSpace E]

theorem CurvatureExpression.eval_binaryContraction {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k a b : ℕ)
    (e : Fin ((4 + a) + (4 + b)) ≃ Fin ((4 + k) + 4)) :
    (binaryContraction k a b e).eval S t = starBaseField S t k a b 0 e := by
  rfl

theorem CurvatureExpression.eval_gamma {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k : ℕ) :
    (gamma k).eval S t = gammaStarField S t k := by
  simp only [gamma, eval, eval_sumFin, eval_binaryContraction, gammaStarField]

theorem CurvatureExpression.eval_comm {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : RealTimeInterval.RegularTime D) (k : ℕ) :
    (comm k).eval S (t : ℝ) = commStarField S t k := by
  simp only [comm, eval, eval_sumFin, eval_binaryContraction, commStarField]
  congr 2
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.val = 0
  · simp only [dite_eq_left hq, eval_binaryContraction]
  · simp only [dite_eq_right hq, eval_binaryContraction]

theorem CurvatureExpression.eval_residual {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : RealTimeInterval.RegularTime D) (k : ℕ) :
    (residual k).eval S (t : ℝ) = rmResidualField S t k := by
  induction k with
  | zero => exact eval_baseResidual S (t : ℝ)
  | succ k ih =>
      simp only [residual, eval, eval_spatialDerivative, eval_comm, eval_gamma,
        rmResidualField, resStarNext, ih]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]

theorem covariantTimeDerivWithin_curvature_fixed_expression {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℕ) (t : RealTimeInterval.RegularTime D) (x : M) :
    covariantTimeDerivWithin S.base.metric (fun r => nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      metricTraceFirstTwo0STensor (S.base.metric (t : ℝ))
        (nablaKRm04Field S (t : ℝ) (k + 2) x) + (CurvatureExpression.residual k).eval S (t : ℝ) x +
      ricciTimeCorrection (S.base.metric (t : ℝ)) (nablaKRm04Field S (t : ℝ) k x) := by
  rw [CurvatureExpression.eval_residual]
  exact covariantTimeDerivWithin_curvature_canonical_residual S hS k t x
end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ResidualExpression.lean ======
