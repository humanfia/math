-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/RmJetEvolutionPolynomial.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ParallelFrameJetDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetCovariantDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Intrinsic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetTimeDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetPolynomials.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomials
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Tensor
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.PolynomialField
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import Submission.DG.Topology.Manifold.PrescribedDifferential
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.ParallelFrameMetricInverse
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Submission.DG.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Linearity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ResidualExpression
import Submission.DG.Geometry.Coordinates.Connection.Christoffel
import Submission.DG.Tensor.RSTensor.Coordinates.FieldComponents
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.CoefficientEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TimePolynomialField
import Submission.DG.Geometry.Metric.Variation.TimeDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/RmJetEvolutionPolynomial.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff _root_.Topology BigOperators

variable {n : ℕ}

def curvatureJetTraceSlots (i j : Fin n) (slots : Fin 4 → Fin n) :
    Fin (4 + 2) → Fin n :=
  Fin.cases i (Fin.cases j slots)

def curvatureJetRmVar (N : ℕ) (slots : Fin 4 → Fin n) :
    CurvatureJetPolynomialVariable n N :=
  Sum.inr ⟨⟨0, Nat.succ_pos N⟩, slots⟩

def curvatureJetNabla2Var (slots : Fin (4 + 2) → Fin n) :
    CurvatureJetPolynomialVariable n 2 :=
  Sum.inr ⟨⟨2, by decide⟩, slots⟩

def curvatureJetRicciPoly (N : ℕ) (i j : Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ :=
  ∑ a : Fin n, ∑ c : Fin n,
    MvPolynomial.X (Sum.inl (a, c)) *
      MvPolynomial.X (curvatureJetRmVar (n := n) N (slots4 a i j c))

def curvatureJetRoughLapPoly (slots : Fin 4 → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n 2) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.X (Sum.inl (i, j)) *
      MvPolynomial.X (curvatureJetNabla2Var (n := n)
        (curvatureJetTraceSlots (n := n) i j slots))

def curvatureJetQuadraticPoly (slots : Fin 4 → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n 2) ℝ :=
  (∑ f : Fin n, ∑ r : Fin n, ∑ e : Fin n, ∑ q : Fin n,
      MvPolynomial.X (Sum.inl (f, r)) * MvPolynomial.X (Sum.inl (e, q)) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 0, e, slots 1, f]) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 2, q, slots 3, r])) -
    (∑ f : Fin n, ∑ r : Fin n, ∑ e : Fin n, ∑ q : Fin n,
      MvPolynomial.X (Sum.inl (f, r)) * MvPolynomial.X (Sum.inl (e, q)) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 0, e, slots 1, f]) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 3, q, slots 2, r])) +
    (∑ f : Fin n, ∑ r : Fin n, ∑ e : Fin n, ∑ q : Fin n,
      MvPolynomial.X (Sum.inl (f, r)) * MvPolynomial.X (Sum.inl (e, q)) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 0, e, slots 2, f]) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 1, q, slots 3, r])) -
    (∑ f : Fin n, ∑ r : Fin n, ∑ e : Fin n, ∑ q : Fin n,
      MvPolynomial.X (Sum.inl (f, r)) * MvPolynomial.X (Sum.inl (e, q)) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 0, e, slots 3, f]) *
        MvPolynomial.X (curvatureJetRmVar (n := n) 2 ![slots 1, q, slots 2, r]))

def curvatureJetDriftPoly (slots : Fin 4 → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n 2) ℝ :=
  (∑ p : Fin n, (∑ a : Fin n,
        MvPolynomial.X (Sum.inl (p, a)) * curvatureJetRicciPoly (n := n) 2 (slots 0) a) *
      MvPolynomial.X (curvatureJetRmVar (n := n) 2 (Function.update slots 0 p))) +
  (∑ p : Fin n, (∑ a : Fin n,
        MvPolynomial.X (Sum.inl (p, a)) * curvatureJetRicciPoly (n := n) 2 (slots 1) a) *
      MvPolynomial.X (curvatureJetRmVar (n := n) 2 (Function.update slots 1 p))) +
  (∑ p : Fin n, (∑ a : Fin n,
        MvPolynomial.X (Sum.inl (p, a)) * curvatureJetRicciPoly (n := n) 2 (slots 2) a) *
      MvPolynomial.X (curvatureJetRmVar (n := n) 2 (Function.update slots 2 p))) +
  (∑ p : Fin n, (∑ a : Fin n,
        MvPolynomial.X (Sum.inl (p, a)) * curvatureJetRicciPoly (n := n) 2 (slots 3) a) *
      MvPolynomial.X (curvatureJetRmVar (n := n) 2 (Function.update slots 3 p)))

def curvatureJetRmEvolutionPoly (slots : Fin 4 → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n 2) ℝ :=
  curvatureJetRoughLapPoly (n := n) slots -
    MvPolynomial.C 2 * curvatureJetQuadraticPoly (n := n) slots -
      curvatureJetDriftPoly (n := n) slots

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetRicciPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S 2 t basis)
        (curvatureJetRicciPoly (n := n) 2 i j) =
      metricRicciAt (S.base.metric t) x (vec2 (basis i) (basis j)) := by
  classical
  have hrm04 : (S.base.rm04 t) x =
      metricRm04At (I := I) (M := M) (S.base.metric t) x :=
    metricRm04_apply (I := I) (M := M) (S.base.metric t) x
  have hbridge : ∀ a c : Fin n,
      component0S (I := I) basis (nablaKRm04Field (I := I) S t 0 x) (slots4 a i j c) =
        component0S (I := I) basis
          (metricRm04At (I := I) (M := M) (S.base.metric t) x) (slots4 a i j c) := by
    intro a c
    rw [nablaKRm04Field_zero, hrm04]
  let K := metricCurvatureSections (I := I) (M := M) (S.base.metric t)
  have hLower := rm04LowersRm13At_of_realizes (I := I) (S.base.metric t)
    (metricCov (S.base.metric t))
    (metricRm13 (S.base.metric t)) (metricRm04 (S.base.metric t))
    K.rm13Realizes K.rm04Realizes x
  have hTrace := ricciFirstTraceAt_of_rm13_section (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
    (metricRicci (S.base.metric t)) (metricRm13 (S.base.metric t))
    (metricRm04 (S.base.metric t)) K.ricciRealizes hLower i j
  simpa only [curvatureJetRicciPoly, curvatureJetRmVar, map_sum, map_mul,
    MvPolynomial.eval_X, curvatureJetPolynomialValues, hbridge,
    ← rm04CompAt_apply, rm04CompAt,
    metricRicci_apply, metricRm04_apply] using hTrace.symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetRoughLapPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin 4 → Fin n) :
    roughLap0SField (I := I) (S.base.metric t) (S.base.rm04 t) x
        (fun q => basis (slots q)) =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S 2 t basis)
        (curvatureJetRoughLapPoly (n := n) slots) := by
  have hT : metricNabla0S (I := I) (S.base.metric t)
        (metricNabla0S (I := I) (S.base.metric t) (S.base.rm04 t)) x =
      nablaKRm04Field (I := I) S t 2 x := by
    simp only [metricNabla0S_apply, totalNabla0S_apply, nablaKRm04Field_succ,
      nablaKRm04Field_zero]
    rfl
  rw [roughLap0SField_apply, roughLap0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)]
  rw [metricTrace0S2InBasis, hT]
  simp only [curvatureJetRoughLapPoly, map_sum, map_mul, MvPolynomial.eval_X,
    curvatureJetPolynomialValues, component0S_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  congr 1
  funext q
  fin_cases q <;> rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M] in
theorem eval_curvatureJetQuadraticPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin 4 → Fin n) :
    component0S (I := I) basis
        (curvatureQuadraticCombination (I := I) (S.base.metric t) (S.base.rm04 t) x) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S 2 t basis)
        (curvatureJetQuadraticPoly (n := n) slots) := by
  rw [curvatureQuadraticCombination_component (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis) (S.base.rm04 t) slots]
  simp only [curvatureJetQuadraticPoly, curvatureJetRmVar, MvPolynomial.eval_sub,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_sum,
    MvPolynomial.eval_X, curvatureJetPolynomialValues, component0S_apply,
    nablaKRm04Field_zero]

omit [SigmaCompactSpace M] in
theorem eval_curvatureJetDriftPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin 4 → Fin n) :
    component0S (I := I) basis
        (ricciDrift04 (I := I) (S.base.metric t) x) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S 2 t basis)
        (curvatureJetDriftPoly (n := n) slots) := by
  have hrm04 : (S.base.rm04 t) x = metricRm04At (I := I) (M := M) (S.base.metric t) x :=
    metricRm04_apply (I := I) (M := M) (S.base.metric t) x
  have hvec : (fun q : Fin 4 => basis (slots q)) =
      vec4 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3)) := by
    funext q
    fin_cases q <;> simp [vec4]
  have h0 : ∀ p : Fin n,
      (fun q : Fin 4 => basis (Function.update slots 0 p q)) =
        vec4 (I := I) (basis p) (basis (slots 1)) (basis (slots 2)) (basis (slots 3)) := by
    intro p
    funext q
    fin_cases q <;> simp [vec4]
  have h1 : ∀ p : Fin n,
      (fun q : Fin 4 => basis (Function.update slots 1 p q)) =
        vec4 (I := I) (basis (slots 0)) (basis p) (basis (slots 2)) (basis (slots 3)) := by
    intro p
    funext q
    fin_cases q <;> simp [vec4]
  have h2 : ∀ p : Fin n,
      (fun q : Fin 4 => basis (Function.update slots 2 p q)) =
        vec4 (I := I) (basis (slots 0)) (basis (slots 1)) (basis p) (basis (slots 3)) := by
    intro p
    funext q
    fin_cases q <;> simp [vec4]
  have h3 : ∀ p : Fin n,
      (fun q : Fin 4 => basis (Function.update slots 3 p q)) =
        vec4 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis p) := by
    intro p
    funext q
    fin_cases q <;> simp [vec4]
  rw [component0S_apply, hvec]
  change Tensor0SSpace.eval (ricciDrift04 (I := I) (S.base.metric t) x)
      (vec4 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
        (basis (slots 3))) = _
  rw [ricciDrift_comp (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
    (slots 0) (slots 1) (slots 2) (slots 3)]
  simp only [curvatureJetDriftPoly, curvatureJetRmVar, MvPolynomial.eval_add,
    MvPolynomial.eval_mul, MvPolynomial.eval_sum, MvPolynomial.eval_X,
    curvatureJetPolynomialValues, component0S_apply,
    nablaKRm04Field_zero, hrm04, h0, h1, h2, h3, eval_curvatureJetRicciPoly]

theorem exists_curvatureJetRm_evolution_polynomial (n : ℕ) :
    ∃ Q : (Fin 4 → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n 2) ℝ,
      ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
        [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
        IsSolutionOn S → ∀ t ∈ D.regular, ∀ x : M,
        ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
        ∀ slots : Fin 4 → Fin n,
          HasDerivWithinAt
            (fun s => component0S (I := I) basis (nablaKRm04Field S s 0 x) slots)
            (MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S 2 t basis)
              (Q slots))
            D.carrier t := by
  classical
  refine ⟨curvatureJetRmEvolutionPoly (n := n), ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ D S hS t ht x basis slots
  have hderiv := (riemann_hasDerivAt_of_solution (I := I) (M := M) S hS ⟨t, ht⟩ x
    (fun q => basis (slots q))).hasDerivWithinAt (s := D.carrier)
  have hfun :
      (fun s => component0S (I := I) basis (nablaKRm04Field (I := I) S s 0 x) slots) =
        fun s => S.base.rm04 s x (fun q => basis (slots q)) := by
    funext s
    simp only [nablaKRm04Field_zero, component0S_apply]
  rw [hfun]
  refine hderiv.congr_deriv ?_
  have h1 := eval_curvatureJetRoughLapPoly (I := I) (M := M) S t basis slots
  have h2 := eval_curvatureJetQuadraticPoly (I := I) (M := M) S t basis slots
  have h3 := eval_curvatureJetDriftPoly (I := I) (M := M) S t basis slots
  simp only [component0S_apply] at h2 h3
  rw [curvatureJetRmEvolutionPoly, MvPolynomial.eval_sub, MvPolynomial.eval_sub,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, ← h1, ← h2, ← h3]
  simp only [SolutionOn.family_metric]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/RmJetEvolutionPolynomial.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ParallelFrameJetDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology BigOperators Bundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M]

omit [IsManifold I 2 M] in
theorem exists_tangentField_parallel_direction (n : ℕ) (x : M)
    (v : Module.Basis (Fin n) ℝ (TangentSpace I x)) (w : TangentSpace I x)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    ∃ V : Fin n → (y : M) → TangentSpace I y,
      (∀ a, V a x = v a) ∧ (∀ a, (cov (V a) x) w = 0) ∧
        (∀ a, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _)))) := by
  classical
  rcases eq_or_ne w 0 with hw | hw
  · subst hw
    choose W hW using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x (v a)
    refine ⟨fun a => ⇑(W a), fun a => hW a, fun a => ?_, fun a => (W a).contMDiff⟩
    rw [map_zero]
  · obtain ⟨α, hαw⟩ : ∃ α : TangentSpace I x →L[ℝ] ℝ, α w = 1 := by
      have hrepr : v.repr w ≠ 0 := by
        intro h
        exact hw (v.repr.injective (by simpa using h))
      obtain ⟨j, hj⟩ : ∃ j : Fin n, v.repr w j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hrepr (by ext j; exact hc j)
      have hcoord : v.coord j w = v.repr w j := by simp [Module.Basis.coord]
      refine ⟨(v.repr w j)⁻¹ • (LinearMap.toContinuousLinearMap (v.coord j)), ?_⟩
      rw [smul_apply, LinearMap.coe_toContinuousLinearMap', smul_eq_mul, hcoord,
        inv_mul_cancel₀ hj]
    obtain ⟨φ, hφd, hφx, hφder, -, -⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_smooth_function_with_differential
        (I := I) x 0 α (U := Set.univ) Filter.univ_mem
    choose W hW using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x (v a)
    choose Z hZ using fun a => ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x ((cov (⇑(W a)) x) w)
    refine ⟨fun a => (⇑(W a) : (y : M) → TangentSpace I y) +
        (-φ) • (⇑(Z a)), fun a => ?_, fun a => ?_, fun a => ?_⟩
    · simp only [Pi.add_apply]
      simp [hW a, hφx]
    · have hmdW : MDiffAt (T% (⇑(W a) : (y : M) → TangentSpace I y)) x :=
        (W a).contMDiff.mdifferentiableAt (by simp)
      have hmdZ : MDiffAt (T% (⇑(Z a) : (y : M) → TangentSpace I y)) x :=
        (Z a).contMDiff.mdifferentiableAt (by simp)
      have hmdφ : MDiffAt (-φ) x := (hφd.mdifferentiableAt (by simp)).neg
      have hmdZsm : MDiffAt
          (T% ((-φ) • (⇑(Z a) : (y : M) → TangentSpace I y))) x :=
        hmdφ.smul_section hmdZ
      have hadd := (cov.isCovariantDerivativeOn (s := Set.univ)).add hmdW hmdZsm (Set.mem_univ x)
      have hlei := (cov.isCovariantDerivativeOn (s := Set.univ)).leibniz hmdZ hmdφ (Set.mem_univ x)
      rw [hadd, hlei, add_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [hZ a, Pi.neg_apply, hφx, neg_zero, zero_smul, zero_add]
      rw [mvfderiv_neg, neg_apply, hφder, hαw]
      simp
    · have h1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% (⇑(W a) : (y : M) → TangentSpace I y)) := (W a).contMDiff
      have h2 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% (⇑(Z a) : (y : M) → TangentSpace I y)) := (Z a).contMDiff
      have h3 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (T% ((-φ) • (⇑(Z a) : (y : M) → TangentSpace I y))) :=
        hφd.neg.smul_section h2
      have h4 := h1.add_section h3
      simpa only [Pi.add_apply, Pi.smul_apply] using h4

theorem mvfderiv_nablaKRm04Field_frameComp {D : RealTimeInterval} {n : ℕ}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k : ℕ) (x : M) (w : TangentSpace I x)
    (V : Fin n → (y : M) → TangentSpace I y) (τ : Fin (4 + k) → Fin n)
    (hVpar : ∀ a, ((S.family.connection t) (V a) x) w = 0)
    (hVs : ∀ a, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x) :
    mvfderiv I (fun p => nablaKRm04Field (I := I) S t k p (fun a => V (τ a) p)) x w =
      nablaKRm04Field (I := I) S t (k + 1) x (Fin.cons w (fun a => V (τ a) x)) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  have hstep := TotalNabla0SRealizes.eval_C1_slots
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (cov := S.family.connection t) (α := nablaKRm04Field (I := I) S t k)
    (nablaAlpha := nablaKRm04Field (I := I) S t (k + 1))
    (nablaKRm04Field_realizes (I := I) S t k) X
    (fun a : Fin (4 + k) => V (τ a)) x
    (fun a => hVs (τ a))
  rw [hX] at hstep
  have hzero : ∀ a : Fin (4 + k),
      (nablaKRm04Field (I := I) S t k x)
        (Function.update (fun b : Fin (4 + k) => V (τ b) x) a
          (((S.family.connection t) (V (τ a)) x) w)) = 0 := by
    intro a
    rw [hVpar (τ a)]
    exact MultilinearMap.map_update_zero
      ((nablaKRm04Field (I := I) S t k x).toMultilinearMap) _ a
  rw [Finset.sum_eq_zero (fun a _ => hzero a), sub_zero] at hstep
  exact hstep.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] in
theorem mvfderiv_mvPolynomial_eval {σ : Type*} (v : M → σ → ℝ) (P : MvPolynomial σ ℝ)
    {x : M} {w : TangentSpace I x} (hv : ∀ i, MDiffAt (fun y => v y i) x) :
    mvfderiv I (fun y => MvPolynomial.eval (v y) P) x w =
      MvPolynomial.eval (v x)
        (MvPolynomial.mkDerivation ℝ
          (fun i => MvPolynomial.C (mvfderiv I (fun y => v y i) x w)) P) := by
  classical
  let c : σ → MvPolynomial σ ℝ :=
    fun i => MvPolynomial.C (mvfderiv I (fun y => v y i) x w)
  have key : ∀ P : MvPolynomial σ ℝ,
      MDiffAt (fun y => MvPolynomial.eval (v y) P) x ∧
        mvfderiv I (fun y => MvPolynomial.eval (v y) P) x w =
          MvPolynomial.eval (v x) (MvPolynomial.mkDerivation ℝ c P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (MvPolynomial.C a)) =
          (fun _ : M => a) := by funext y; exact MvPolynomial.eval_C a
      constructor
      · rw [hfun]
        exact mdifferentiableAt_const (I := I) (M := M) (I' := 𝓘(ℝ)) (M' := ℝ) (c := a)
      · rw [hfun, mvfderiv_const, MvPolynomial.derivation_C]
        simp only [zero_apply, map_zero]
    | add P Q hP hQ =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (P + Q)) =
          (fun y : M => MvPolynomial.eval (v y) P) +
            (fun y : M => MvPolynomial.eval (v y) Q) := by
        funext y; exact MvPolynomial.eval_add
      constructor
      · rw [hfun]; exact hP.1.add hQ.1
      · rw [hfun, mvfderiv_add hP.1 hQ.1, add_apply, hP.2, hQ.2, map_add, MvPolynomial.eval_add]
    | mul_X P i hP =>
      have hfun : (fun y : M => MvPolynomial.eval (v y) (P * MvPolynomial.X i)) =
          (fun y : M => MvPolynomial.eval (v y) P) * (fun y : M => v y i) := by
        funext y; rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]; rfl
      constructor
      · rw [hfun]; exact hP.1.mul (hv i)
      · rw [hfun, mvfderiv_mul hP.1 (hv i), add_apply, smul_apply, smul_apply, hP.2,
          Derivation.leibniz, MvPolynomial.mkDerivation_X]
        simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
          Algebra.smul_def, Algebra.algebraMap_self_apply]
        have hci : MvPolynomial.eval (v x) (c i) = (mvfderiv I (fun y => v y i) x) w :=
          MvPolynomial.eval_C _
        rw [hci]
  exact (key P).2

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/ParallelFrameJetDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetCovariantDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance mixedJetCovariantC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

private local instance mixedJetCovariantC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

def curvatureJetVariableCast (n N : ℕ) :
    CurvatureJetPolynomialVariable n N → CurvatureJetPolynomialVariable n (N + 1)
  | Sum.inl ij => Sum.inl ij
  | Sum.inr js => Sum.inr ⟨⟨js.1.val, by omega⟩, js.2⟩

def curvatureJetSuccessorVariable (n N : ℕ) (d : Fin n) (k : Fin (N + 1))
    (t : Fin (4 + k.val) → Fin n) : CurvatureJetPolynomialVariable n (N + 1) :=
  Sum.inr ⟨⟨k.val + 1, by omega⟩, Fin.cons d t⟩

def covariantDerivativePolynomial {n N r : ℕ}
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ) :
    (Fin (r + 1) → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n (N + 1)) ℝ :=
  fun slots =>
    ∑ k : Fin (N + 1), ∑ t : Fin (4 + k.val) → Fin n,
      MvPolynomial.rename (curvatureJetVariableCast n N)
          (MvPolynomial.pderiv (Sum.inr ⟨k, t⟩) (P (Fin.tail slots))) *
        MvPolynomial.X (curvatureJetSuccessorVariable n N (slots 0) k t)

private theorem sum_derivation_apply {σ : Type*} [Fintype σ]
    (f : σ → Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)) (Q : MvPolynomial σ ℝ) :
    (∑ i : σ, f i) Q = ∑ i : σ, f i Q := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℝ)
    (A := MvPolynomial σ ℝ) (M := MvPolynomial σ ℝ)) f Finset.univ) Q
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using h

private theorem mkDerivation_C_eq_sum_pderiv {σ : Type*} [Fintype σ]
    (c : σ → ℝ) :
    MvPolynomial.mkDerivation ℝ (fun i => MvPolynomial.C (c i))
      = ∑ i : σ, c i • MvPolynomial.pderiv i (R := ℝ) := by
  classical
  refine MvPolynomial.derivation_ext fun j => ?_
  rw [MvPolynomial.mkDerivation_X]
  rw [sum_derivation_apply]
  have hsingle : ∀ x : σ, (c x • MvPolynomial.pderiv x (R := ℝ)) (MvPolynomial.X j)
      = (if x = j then MvPolynomial.C (c x) else 0) := by
    intro x
    rw [Derivation.coe_smul, Pi.smul_apply]
    by_cases hxj : x = j
    · subst hxj
      rw [MvPolynomial.pderiv_X_self]
      rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
      simp
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hxj), smul_zero, ite_eq_right hxj]
  simp only [hsingle]
  simp

private theorem eval_mkDerivation_C_eq_sum_pderiv {σ : Type*} [Fintype σ]
    (c u : σ → ℝ) (Q : MvPolynomial σ ℝ) :
    MvPolynomial.eval u (MvPolynomial.mkDerivation ℝ (fun i => MvPolynomial.C (c i)) Q)
      = ∑ i : σ, c i * MvPolynomial.eval u (MvPolynomial.pderiv i Q) := by
  classical
  rw [mkDerivation_C_eq_sum_pderiv (σ := σ) c]
  simp only [sum_derivation_apply]
  rw [MvPolynomial.eval_sum]
  simp [MvPolynomial.smul_eval]

omit [I.Boundaryless] in
private theorem curvatureJetPolynomialValues_cast {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (N : ℕ) (t : ℝ) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (v : CurvatureJetPolynomialVariable n N) :
    curvatureJetPolynomialValues S (N + 1) t basis (curvatureJetVariableCast n N v) =
      curvatureJetPolynomialValues S N t basis v := by
  cases v with
  | inl ij => rfl
  | inr js => rfl

private theorem eval_covariantDerivativePolynomial {n N r : ℕ}
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ)
    (slots : Fin (r + 1) → Fin n)
    (u : CurvatureJetPolynomialVariable n N → ℝ)
    (α : CurvatureJetPolynomialVariable n (N + 1) → ℝ)
    (hu : ∀ i, α (curvatureJetVariableCast n N i) = u i)
    (d : CurvatureJetPolynomialVariable n N → ℝ)
    (hd0 : ∀ a : Fin n × Fin n, d (Sum.inl a) = 0)
    (hd : ∀ (k : Fin (N + 1)) (t : Fin (4 + k.val) → Fin n),
        d (Sum.inr ⟨k, t⟩) = α (curvatureJetSuccessorVariable n N (slots 0) k t)) :
    MvPolynomial.eval u
        (MvPolynomial.mkDerivation ℝ (fun i => MvPolynomial.C (d i)) (P (Fin.tail slots)))
      = MvPolynomial.eval α (covariantDerivativePolynomial P slots) := by
  classical
  have hstep : ∀ (k : Fin (N + 1)) (t : Fin (4 + k.val) → Fin n),
      MvPolynomial.eval u
          (MvPolynomial.pderiv (Sum.inr ⟨k, t⟩) (P (Fin.tail slots)))
        = MvPolynomial.eval α
          (MvPolynomial.rename (curvatureJetVariableCast n N)
            (MvPolynomial.pderiv (Sum.inr ⟨k, t⟩) (P (Fin.tail slots)))) := by
    intro k t
    rw [MvPolynomial.eval_rename]
    rw [show (α ∘ curvatureJetVariableCast n N) = u from funext hu]
  rw [eval_mkDerivation_C_eq_sum_pderiv (σ := CurvatureJetPolynomialVariable n N)]
  rw [Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (fun a _ => by rw [hd0 a, zero_mul])]
  rw [zero_add]
  rw [Fintype.sum_sigma]
  rw [covariantDerivativePolynomial]
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hd k t, hstep k t, MvPolynomial.eval_mul, MvPolynomial.eval_X]
  ring


section MatrixSmoothness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem contMDiffAt_matrix_det {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p => G p i j) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun p => (G p).det) x := by
  classical
  have hfun : (fun p => (G p).det) =
      fun p => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ k, G p (σ k) k := by
    funext p
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hfun]
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun k _ => hG (σ k) k)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem contMDiffAt_matrix_adjugate {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p => G p i j) x) (k l : ι) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun p => (G p).adjugate k l) x := by
  classical
  have hfun : (fun p => (G p).adjugate k l) =
      fun p => ((G p).updateRow l (Pi.single k 1)).det := by
    funext p
    rw [Matrix.adjugate_apply]
  rw [hfun]
  have hrow (a b : ι) : (fun p => ((G p).updateRow l (Pi.single k 1)) a b) =
      fun p => if a = l then (Pi.single k (1 : ℝ) : ι → ℝ) b else G p a b := by
    funext p
    by_cases h : a = l
    · subst h
      simp [Matrix.updateRow_self]
    · simp [h]
  refine contMDiffAt_matrix_det (G := fun p => (G p).updateRow l (Pi.single k 1)) fun a b => ?_
  rw [hrow a b]
  by_cases h : a = l
  · rw [show (fun p => if a = l then (Pi.single k (1 : ℝ) : ι → ℝ) b else G p a b) =
        fun _ : M => (Pi.single k (1 : ℝ) : ι → ℝ) b from by
      funext p
      rw [ite_eq_left h]]
    exact contMDiffAt_const
  · rw [show (fun p => if a = l then (Pi.single k (1 : ℝ) : ι → ℝ) b else G p a b) =
        fun p => G p a b from by
      funext p
      rw [ite_eq_right h]]
    exact hG a b

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem contMDiffAt_matrix_inv_entry {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun p => G p i j) x) (hdet : (G x).det ≠ 0)
    (i j : ι) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun p => (G p)⁻¹ i j) x := by
  classical
  have hfun : (fun p => (G p)⁻¹ i j) =
      fun p => ((G p).det)⁻¹ * (G p).adjugate i j := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((contMDiffAt_matrix_det hG).inv₀ hdet).mul (contMDiffAt_matrix_adjugate hG i j)

end MatrixSmoothness

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem mvfderiv_congr_of_eventuallyEq {f₁ f : M → ℝ} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f) : mvfderiv I f₁ x = mvfderiv I f x := by
  have hx : f₁ x = f x := h.eq_of_nhds
  simp only [mvfderiv]
  rw [Filter.EventuallyEq.mfderiv_eq h, hx]
  simp [tangentSpaceCast]
  rfl

omit [I.Boundaryless] in
theorem component0S_totalNabla_curvatureJetPolynomial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) {t : ℝ}
    (ht : t ∈ D.regular) {n N r : ℕ}
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) r)
    (nablaA : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) (r + 1))
    (hreal : TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      r (S.family.connection t) A nablaA)
    (hA : ∀ (y : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) (s : Fin r → Fin n),
      component0S (I := I) b (A y) s =
        MvPolynomial.eval (curvatureJetPolynomialValues S N t b) (P s))
    {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (slots : Fin (r + 1) → Fin n) :
    component0S (I := I) basis (nablaA x) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S (N + 1) t basis)
        (covariantDerivativePolynomial P slots) := by
  classical
  set w : TangentSpace I x := basis (slots 0) with hw
  obtain ⟨V, hVx, hVpar, hVsm⟩ :=
    exists_tangentField_parallel_direction (I := I) n x basis w (S.family.connection t)
  obtain ⟨basisOf, hbasisOf⟩ := exists_basis_apply_eq_of_frame (I := I) n x basis V hVx
    (fun a => (hVsm a).contMDiffAt.of_le (by simp))
  have hbasisOfx : basisOf x = basis := by
    ext a
    rw [hbasisOf.self_of_nhds a, hVx a]
  have hVs : ∀ a : Fin n,
      MDiffAt (fun y => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x :=
    fun a => (hVsm a).contMDiffAt.mdifferentiableAt (by simp)
  have hVmet : ∀ a b : Fin n,
      MDiffAt (fun p => (S.base.metric t).inner p (V a p) (V b p)) x := by
    intro a b
    have h := DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) (S.base.metric t) (n := 1) (x := x)
      (X := fun y => V a y) (Y := fun y => V b y)
      ((hVsm a).contMDiffAt.of_le (by simp)) ((hVsm b).contMDiffAt.of_le (by simp)) (by simp)
    exact h.mdifferentiableAt (by simp)
  let Gram : M → Matrix (Fin n) (Fin n) ℝ :=
    fun p => Matrix.of (fun a b => (S.base.metric t).inner p (V a p) (V b p))
  have hGram : ∀ a b : Fin n, ContMDiffAt I 𝓘(ℝ) ∞ (fun p => Gram p a b) x := by
    intro a b
    have h := DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) (S.base.metric t) (n := ∞) (x := x)
      (X := fun y => V a y) (Y := fun y => V b y)
      (hVsm a).contMDiffAt (hVsm b).contMDiffAt (by simp)
    simpa only [Gram, Matrix.of_apply] using h
  have hprod : Matrix.of (basisInvMetric (I := I) (S.base.metric t) x (basisOf x)) * Gram x = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [Gram, Matrix.of_apply, hbasisOfx, hVx] using
      (basisInvMetric_isInverse (I := I) (S.base.metric t) x (basisOf x) a b).1
  have hdetGram : (Gram x).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hprod
  have hv : ∀ i : CurvatureJetPolynomialVariable n N,
      MDiffAt (fun y => curvatureJetPolynomialValues S N t (basisOf y) i) x := by
    intro i
    cases i with
    | inl a =>
      have heq : (fun y => curvatureJetPolynomialValues S N t (basisOf y) (Sum.inl a))
          =ᶠ[𝓝 x] fun y => (Gram y)⁻¹ a.1 a.2 := by
        filter_upwards [hbasisOf] with p hp
        simp only [curvatureJetPolynomialValues]
        have hmat : Matrix.of (fun i j => (S.base.metric t).inner p (basisOf p i)
            (basisOf p j)) = Gram p := by
          ext i j
          simp only [Matrix.of_apply, Gram]
          rw [hp i, hp j]
        rw [basisInvMetric_eq_matrix_inv, hmat]
      exact ((contMDiffAt_matrix_inv_entry (I := I) (G := Gram) hGram hdetGram a.1 a.2
        ).mdifferentiableAt (by simp)).congr_of_eventuallyEq heq
    | inr b =>
      have heq : (fun y => curvatureJetPolynomialValues S N t (basisOf y) (Sum.inr b))
          =ᶠ[𝓝 x]
          fun y => nablaKRm04Field (I := I) S t b.1.val y
            (fun a : Fin (4 + b.1.val) => V (b.2 a) y) := by
        filter_upwards [hbasisOf] with p hp
        simp only [curvatureJetPolynomialValues, component0S_apply]
        congr 1
        funext a
        exact hp (b.2 a)
      have hcont : ContMDiffAt I 𝓘(ℝ) ∞
          (fun y => nablaKRm04Field (I := I) S t b.1.val y
            (fun a : Fin (4 + b.1.val) => V (b.2 a) y)) x :=
        DifferentialGeometry.TensorMultilinear.contMDiffAt_section_apply
          (𝕜 := ℝ) (I := I)
          (T := fun y => nablaKRm04Field (I := I) S t b.1.val y)
          (v := fun a y => V (b.2 a) y)
          ((nablaKRm04Field (I := I) S t b.1.val).contMDiff x)
          (fun a => (hVsm (b.2 a)).contMDiffAt)
      exact (hcont.mdifferentiableAt (by simp)).congr_of_eventuallyEq heq
  have hmetricCompatible : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.base.metric t) := by
    simpa only [SolutionOn.family_connection, RealTimeInterval.regularToFlow_val] using
      S.metricCompatible (D.regularToFlow ⟨t, ht⟩)
  have hd0 : ∀ a : Fin n × Fin n,
      mvfderiv I (fun p => curvatureJetPolynomialValues S N t (basisOf p) (Sum.inl a)) x w = 0 :=
    fun a => mvfderiv_basisInvMetric_eq_zero_of_metricCompatible_parallel_frame (I := I)
      hmetricCompatible V basisOf hbasisOf hVmet hVs hVpar a.1 a.2
  have hd : ∀ (k : Fin (N + 1)) (ts : Fin (4 + k.val) → Fin n),
      mvfderiv I (fun p => curvatureJetPolynomialValues S N t (basisOf p) (Sum.inr ⟨k, ts⟩)) x w
        = curvatureJetPolynomialValues S (N + 1) t basis
          (curvatureJetSuccessorVariable n N (slots 0) k ts) := by
    intro k ts
    have heq : (fun p => curvatureJetPolynomialValues S N t (basisOf p) (Sum.inr ⟨k, ts⟩))
        =ᶠ[𝓝 x]
        fun p => nablaKRm04Field (I := I) S t k.val p (fun a : Fin (4 + k.val) => V (ts a) p) := by
      filter_upwards [hbasisOf] with p hp
      simp only [curvatureJetPolynomialValues, component0S_apply]
      congr 1
      funext a
      exact hp (ts a)
    rw [mvfderiv_congr_of_eventuallyEq heq]
    rw [mvfderiv_nablaKRm04Field_frameComp (I := I) S t k.val x w V ts hVpar
      (fun a => (hVsm a).contMDiffAt.of_le (by simp))]
    rw [curvatureJetSuccessorVariable, hw]
    simp only [curvatureJetPolynomialValues, component0S_apply]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ a => simp [hVx]
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞)) (F := E)
    (V := TangentSpace I) x w
  have hstep := TotalNabla0SRealizes.eval_C1_slots (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (cov := S.family.connection t) (α := A) (nablaAlpha := nablaA) hreal X
    (fun a : Fin r => V (slots a.succ)) x
    (fun a => (hVsm (slots a.succ)).contMDiffAt.of_le (by simp))
  rw [hX] at hstep
  have hcorr : ∀ a : Fin r, A x (Function.update (fun b : Fin r => V (slots b.succ) x) a
      (((S.family.connection t) (V (slots a.succ)) x) w)) = 0 := by
    intro a
    rw [hVpar (slots a.succ)]
    exact MultilinearMap.map_update_zero (A x).toMultilinearMap _ a
  rw [Finset.sum_eq_zero (fun a _ => hcorr a), sub_zero] at hstep
  have hslots : Fin.cons w (fun a : Fin r => V (slots a.succ) x) =
      fun i : Fin (r + 1) => basis (slots i) := by
    funext i
    cases i using Fin.cases with
    | zero => simpa using hw
    | succ a => simpa using (hVx (slots a.succ))
  have hevent : (fun p => A p (fun a : Fin r => V (slots a.succ) p)) =ᶠ[𝓝 x]
      fun p => MvPolynomial.eval (curvatureJetPolynomialValues S N t (basisOf p))
        (P (Fin.tail slots)) := by
    filter_upwards [hbasisOf] with p hp
    have h1 : (fun a : Fin r => V (slots a.succ) p) =
        fun a : Fin r => basisOf p ((Fin.tail slots) a) := by
      funext a
      exact (hp (slots a.succ)).symm
    rw [h1]
    exact hA p (basisOf p) (Fin.tail slots)
  have hvals : ∀ i : CurvatureJetPolynomialVariable n N,
      curvatureJetPolynomialValues S (N + 1) t basis (curvatureJetVariableCast n N i)
        = curvatureJetPolynomialValues S N t basis i :=
    fun i => curvatureJetPolynomialValues_cast (I := I) S N t basis i
  calc
    component0S (I := I) basis (nablaA x) slots
        = nablaA x (Fin.cons w (fun a : Fin r => V (slots a.succ) x)) := by
          rw [component0S_apply, hslots]
    _ = mvfderiv I (fun p => A p (fun a : Fin r => V (slots a.succ) p)) x w := hstep
    _ = mvfderiv I (fun p => MvPolynomial.eval
          (curvatureJetPolynomialValues S N t (basisOf p)) (P (Fin.tail slots))) x w := by
          rw [mvfderiv_congr_of_eventuallyEq hevent]
    _ = MvPolynomial.eval (curvatureJetPolynomialValues S N t (basisOf x))
          (MvPolynomial.mkDerivation ℝ
            (fun i => MvPolynomial.C
              (mvfderiv I (fun p => curvatureJetPolynomialValues S N t (basisOf p) i) x w))
            (P (Fin.tail slots))) :=
          mvfderiv_mvPolynomial_eval (I := I) _ _ hv
    _ = MvPolynomial.eval (curvatureJetPolynomialValues S N t basis)
          (MvPolynomial.mkDerivation ℝ
            (fun i => MvPolynomial.C
              (mvfderiv I (fun p => curvatureJetPolynomialValues S N t (basisOf p) i) x w))
            (P (Fin.tail slots))) := by
          rw [hbasisOfx]
    _ = MvPolynomial.eval (curvatureJetPolynomialValues S (N + 1) t basis)
          (covariantDerivativePolynomial P slots) :=
          eval_covariantDerivativePolynomial P slots _ _ hvals _
            (fun a => hd0 a)
            (fun k ts => hd k ts)


omit [I.Boundaryless] in
theorem exists_covariantDerivativePolynomial (n N r : ℕ)
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ) :
    ∃ P' : (Fin (r + 1) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (N + 1)) ℝ,
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) {t : ℝ}
        (_ht : t ∈ D.regular)
        (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) r)
        (nablaA : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          (n := ∞) (r + 1))
        (_hreal : TotalNabla0SRealizes (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          r (S.family.connection t) A nablaA),
        (∀ (y : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I y)) (s : Fin r → Fin n),
          component0S (I := I) b (A y) s =
            MvPolynomial.eval (curvatureJetPolynomialValues S N t b) (P s)) →
        ∀ {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
          (slots : Fin (r + 1) → Fin n),
          component0S (I := I) basis (nablaA x) slots =
            MvPolynomial.eval (curvatureJetPolynomialValues S (N + 1) t basis)
              (P' slots) := by
  refine ⟨covariantDerivativePolynomial P, ?_⟩
  intro D S t ht A nablaA hreal hA x basis slots
  exact component0S_totalNabla_curvatureJetPolynomial S ht P A nablaA hreal hA basis slots

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Intrinsic.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem leviCivita_variation_pair_eq_neg_ricci_cov_deriv
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M) (v w z : TangentSpace I x) :
    (S.family.metric t).inner x (leviCivitaVariation S.family.metric t x w v) z =
      -totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
        (Fin.cons v (vec2 w z)) -
      totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
        (Fin.cons w (vec2 v z)) +
      totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
        (Fin.cons z (vec2 v w)) := by
  have hderiv : ∀ y a b, HasDerivAt (fun s => (S.family.metric s).inner y a b)
      (((-2 : ℝ) • S.ricci t) y (vec2 a b)) (t : ℝ) := by
    intro y a b
    simpa [ContMDiffSection.coe_smul, Tensor0SSpace.smul_apply,
      SolutionOn.ricci, SolutionOn.ricciAt] using metricDerivAt S hS t y a b
  have hc := leviCivita_variation_koszul_of_metricFamilySmoothOn hS.smoothMetric
    (D.regular_isOpen.mem_nhds t.2) ((-2 : ℝ) • S.ricci t) hderiv x v w z
  rw [totalNabla0SFun_smul] at hc
  simp only [Tensor0SSpace.smul_apply, smul_eq_mul] at hc
  linarith

theorem leviCivita_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime)
    {Y : (x : M) → TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (v : TangentSpace I x) :
    HasDerivAt (fun s => (LeviCivita (S.family.metric s)) Y x v)
      (leviCivitaVariation S.family.metric t x (Y x) v) (t : ℝ) := by
  apply leviCivita_hasDerivAt_of_metric_deriv S.family.metric ((-2 : ℝ) • S.ricci t)
    (t : ℝ) ?_ ?_ hY v
  · intro y a b
    simpa [ContMDiffSection.coe_smul, Tensor0SSpace.smul_apply,
      SolutionOn.ricci, SolutionOn.ricciAt] using metricDerivAt S hS t y a b
  · intro X Z y
    simpa using (hS.smoothMetric.pairSmoothAt (x := y)
      (D.regular_isOpen.mem_nhds t.2) ![X, Z]).of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ from by
          change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem leviCivita_variation_coeff_eq_neg_ricci_cov_deriv
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {Idx : Type*} [Fintype Idx] (b : Module.Basis Idx ℝ (TangentSpace I x)) (i j k : Idx) :
    b.repr (leviCivitaVariation S.family.metric t x (b j) (b i)) k =
      -∑ l, basisInvMetric (I := I) (S.family.metric t) x b k l *
        (totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b i) (vec2 (b j) (b l))) +
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b j) (vec2 (b i) (b l))) -
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b l) (vec2 (b i) (b j)))) := by
  classical
  rw [basis_repr_eq_sum_inv_inner (S.family.metric t) x b _
    (basisInvMetric_isInverse (S.family.metric t) x b), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS t x]
  ring

theorem leviCivita_coeff_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {Idx : Type*} [Fintype Idx] (b : Module.Basis Idx ℝ (TangentSpace I x))
    (Y : Idx → (x : M) → TangentSpace I x)
    (hY : ∀ j, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (Y j)) x)
    (hYx : ∀ j, Y j x = b j) (i j k : Idx) :
    HasDerivAt (fun s => b.repr ((LeviCivita (S.family.metric s)) (Y j) x (b i)) k)
      (-∑ l, basisInvMetric (I := I) (S.family.metric t) x b k l *
        (totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b i) (vec2 (b j) (b l))) +
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b j) (vec2 (b i) (b l))) -
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (b l) (vec2 (b i) (b j))))) (t : ℝ) := by
  let c := (b.coord k).toContinuousLinearMap
  have hd := c.hasFDerivAt.comp_hasDerivAt (t : ℝ)
    (leviCivita_hasDerivAt_of_solution S hS t (hY j) (b i))
  change HasDerivAt (fun s => b.repr ((LeviCivita (S.family.metric s)) (Y j) x (b i)) k)
    (b.repr (leviCivitaVariation S.family.metric t x (Y j x) (b i)) k) (t : ℝ) at hd
  simpa only [hYx, leviCivita_variation_coeff_eq_neg_ricci_cov_deriv S hS t x b] using hd

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Connection/Intrinsic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetTimeDerivative.lean ======
section


set_option autoImplicit false

universe u uE uH
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff _root_.Topology BigOperators

section Helper

variable {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
  {H1 : Type*} [TopologicalSpace H1] {I1 : ModelWithCorners ℝ E1 H1}
  {M1 : Type*} [TopologicalSpace M1] [ChartedSpace H1 M1] [IsManifold I1 ∞ M1]

theorem christoffel_coeff_eq_basis_repr
    {Idx : Type*} {frame : Idx → (y : M1) → TangentSpace I1 y} {u : Set M1}
    (hframe : IsLocalFrameOn I1 E1 (1 : WithTop ℕ∞) frame u)
    (basisOf : (p : M1) → Module.Basis Idx ℝ (TangentSpace I1 p))
    {x : M1} (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = frame a p)
    (hx : x ∈ u) (w : TangentSpace I1 x) (p : Idx) :
    hframe.coeff p x w = (basisOf x).repr w p := by
  have hb : hframe.toBasisAt hx = basisOf x := by
    ext k
    rw [IsLocalFrameOn.toBasisAt_coe]
    exact (hbasis.self_of_nhds k).symm
  rw [IsLocalFrameOn.coeff_apply_of_mem hframe hx (fun _ : M1 => w) p]
  rw [hb]

end Helper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance mixedJetPolyC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance mixedJetPolyC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem christoffelSymbolInFrame_hasDerivAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (t : D.RegularTime) {x : M}
    {Idx : Type*} [Fintype Idx]
    {frame : Idx → (y : M) → TangentSpace I y} {u : Set M}
    (hframe : IsLocalFrameOn I E (1 : WithTop ℕ∞) frame u)
    (hu : IsOpen u)
    (basisOf : (p : M) → Module.Basis Idx ℝ (TangentSpace I p))
    (hbasis : ∀ᶠ p in 𝓝 x, ∀ a, basisOf p a = frame a p)
    (hx : x ∈ u) (i a p : Idx) :
    HasDerivAt
      (fun s => christoffelSymbolInFrame (S.family.connection s) frame hframe x i a p)
      (- ∑ l, basisInvMetric (I := I) (S.family.metric t) x (basisOf x) p l *
        (totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (basisOf x i) (vec2 (basisOf x a) (basisOf x l))) +
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (basisOf x a) (vec2 (basisOf x i) (basisOf x l))) -
          totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
            (Fin.cons (basisOf x l) (vec2 (basisOf x i) (basisOf x a))))) (t : ℝ) := by
  have hfun : (fun s : ℝ =>
      christoffelSymbolInFrame (S.family.connection s) frame hframe x i a p) =
      fun s : ℝ => (basisOf x).repr
        ((LeviCivita (S.family.metric s)) (frame a) x (basisOf x i)) p := by
    funext s
    rw [christoffelSymbolInFrame_eval]
    have h2 : ((S.family.connection s (frame a) x) (frame i x))
        = ((LeviCivita (S.family.metric s)) (frame a) x) (basisOf x i) := by
      rw [show S.family.connection s = LeviCivita (S.family.metric s) from rfl]
      rw [hbasis.self_of_nhds i]
    rw [h2]
    exact christoffel_coeff_eq_basis_repr hframe basisOf hbasis hx _ p
  rw [hfun]
  have hmd : ∀ j : Idx, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% (frame j)) x := by
    intro j
    exact (hframe.contMDiffAt hu hx j).mdifferentiableAt (by simp)
  have hYx : ∀ j : Idx, frame j x = basisOf x j := fun j => (hbasis.self_of_nhds j).symm
  exact leviCivita_coeff_hasDerivAt_of_solution S hS t x (basisOf x) frame hmd hYx i a p


section CastLe

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [CompleteSpace E'] [T2Space M'] [SigmaCompactSpace M']

def curvatureJetVariableCastLe {n : ℕ} (N K : ℕ) (h : N ≤ K) :
    CurvatureJetPolynomialVariable n N → CurvatureJetPolynomialVariable n K
  | Sum.inl ij => Sum.inl ij
  | Sum.inr js => Sum.inr ⟨⟨js.1.val, by omega⟩, js.2⟩

omit [SigmaCompactSpace M'] in
theorem curvatureJetPolynomialValues_castLe {D : RealTimeInterval}
    (S : SolutionOn (I := I') (M := M') D) {n N K : ℕ} (h : N ≤ K) (t : ℝ) {x : M'}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I' x)) (v : CurvatureJetPolynomialVariable n N) :
    curvatureJetPolynomialValues S K t basis (curvatureJetVariableCastLe N K h v) =
      curvatureJetPolynomialValues S N t basis v := by
  cases v with
  | inl ij => rfl
  | inr js => rfl

end CastLe

def curvatureExpressionJetOrder : {s : ℕ} → CurvatureExpression s → ℕ
  | _, .curvature k => k
  | _, .zero _ => 0
  | _, .add A B => max (curvatureExpressionJetOrder A) (curvatureExpressionJetOrder B)
  | _, .smul _ A => curvatureExpressionJetOrder A
  | _, .product A B =>
      max (curvatureExpressionJetOrder A) (curvatureExpressionJetOrder B)
  | _, .perm _ A => curvatureExpressionJetOrder A
  | _, .trace A => curvatureExpressionJetOrder A

def curvatureExpressionPoly {n : ℕ} : {s : ℕ} → (A : CurvatureExpression s) →
    (N : ℕ) → curvatureExpressionJetOrder A ≤ N →
    (Fin s → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ
  | _, .curvature k, N, h, slots =>
      MvPolynomial.X (Sum.inr ⟨⟨k, by
        have hk : k ≤ N := by
          simpa only [curvatureExpressionJetOrder] using h
        omega⟩, slots⟩)
  | _, .zero _, _, _, _ => 0
  | _, .add A B, N, h, slots =>
      curvatureExpressionPoly A N (le_trans (le_max_left _ _) h) slots +
        curvatureExpressionPoly B N (le_trans (le_max_right _ _) h) slots
  | _, .smul c A, N, h, slots =>
      MvPolynomial.C c * curvatureExpressionPoly A N h slots
  | _, .product (s := s) (q := q) A B, N, h, slots =>
      curvatureExpressionPoly A N (le_trans (le_max_left _ _) h)
          (fun a => slots (Fin.castAdd q a)) *
        curvatureExpressionPoly B N (le_trans (le_max_right _ _) h)
          (fun a => slots (Fin.natAdd s a))
  | _, .perm (s := s) e A, N, h, slots =>
      curvatureExpressionPoly A N h (fun i => slots (e i))
  | _, .trace A, N, h, slots =>
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.X (Sum.inl (i, j)) *
          curvatureExpressionPoly A N h (Fin.cons i (Fin.cons j slots))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_tensor0SFieldProduct {s q : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (B : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) q)
    {n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (slots : Fin (s + q) → Fin n) :
    component0S (I := I) basis (tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) slots =
      component0S (I := I) basis (A x) (fun a => slots (Fin.castAdd q a)) *
        component0S (I := I) basis (B x) (fun a => slots (Fin.natAdd s a)) := by
  rw [component0S_apply, tensor0SField_product_apply]
  simp only [Function.comp_def]
  rw [← component0S_apply (I := I) (A := A x) basis (fun a => slots (Fin.castAdd q a)),
    ← component0S_apply (I := I) (A := B x) basis (fun a => slots (Fin.natAdd s a))]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem component0S_metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (slots : Fin s → Fin n) :
    component0S (I := I) basis (metricTraceFirstTwoField (I := I) (M := M) g A x) slots =
      ∑ i : Fin n, ∑ j : Fin n,
        basisInvMetric (I := I) g x basis i j *
          component0S (I := I) basis (A x) (Fin.cons i (Fin.cons j slots)) := by
  rw [component0S_apply, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
    (basisInvMetric (I := I) g x basis) (basisInvMetric_isInverse (I := I) g x basis) _
    (fun q => basis (slots q))]
  simp only [metricTrace0S2InBasis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have harg : metricTraceInput (I := I) (basis i) (basis j) (fun q => basis (slots q))
      = (fun a : Fin (s + 2) =>
          basis ((Fin.cons i (Fin.cons j slots) : Fin (s + 2) → Fin n) a)) := by
    funext a
    cases a using Fin.cases with
    | zero => rfl
    | succ a =>
        cases a using Fin.cases with
        | zero => rfl
        | succ a => rfl
  rw [harg, ← component0S_apply]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem component0S_curvatureExpressionPoly {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) :
    ∀ {s : ℕ} (A : CurvatureExpression s) (N : ℕ)
      (h : curvatureExpressionJetOrder A ≤ N) {n : ℕ} {x : M}
      (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin s → Fin n),
      component0S (I := I) basis (A.eval S t x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S N t basis)
          (curvatureExpressionPoly A N h slots) := by
  intro s A
  induction A with
  | curvature k =>
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, MvPolynomial.eval_X,
        curvatureJetPolynomialValues, component0S_apply]
  | zero s =>
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, ContMDiffSection.coe_zero,
        Pi.zero_apply, component0S_apply, zero_apply]
      simp
  | add A B ihA ihB =>
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, ContMDiffSection.coe_add,
        Pi.add_apply, component0S_add_field,
        ihA N (le_trans (le_max_left _ _) h) basis slots,
        ihB N (le_trans (le_max_right _ _) h) basis slots,
        MvPolynomial.eval_add]
  | smul c A ih =>
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, ContMDiffSection.coe_smul,
        Pi.smul_apply, component0S_smul_field,
        ih N h basis slots, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  | product A B ihA ihB =>
      rename_i s' q'
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly]
      rw [component0S_tensor0SFieldProduct (s := s') (q := q')
        (A := CurvatureExpression.eval S t A) (B := CurvatureExpression.eval S t B) basis slots]
      rw [ihA N (le_trans (le_max_left _ _) h) basis (fun a => slots (Fin.castAdd q' a)),
        ihB N (le_trans (le_max_right _ _) h) basis (fun a => slots (Fin.natAdd s' a)),
        MvPolynomial.eval_mul]
  | perm e A ih =>
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, Tensor0SField.domDomCongr_apply]
      rw [component0S_apply, Tensor0SSpace.domDomCongr_apply]
      rw [← component0S_apply, ih N h basis (fun i => slots (e i))]
  | trace A ih =>
      rename_i s'
      intro N h n x basis slots
      simp only [CurvatureExpression.eval, curvatureExpressionPoly, MvPolynomial.eval_sum]
      rw [component0S_metricTraceFirstTwoField (s := s') (S.family.metric t) basis]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, curvatureJetPolynomialValues,
        ih N h basis (Fin.cons i (Fin.cons j slots))]
      simp only [SolutionOn.family_metric]


theorem curvatureExpressionJetOrder_spatialDerivative :
    ∀ {s : ℕ} (A : CurvatureExpression s),
      curvatureExpressionJetOrder A.spatialDerivative ≤ curvatureExpressionJetOrder A + 1 := by
  intro s A
  induction A with
  | curvature k =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder]
      omega
  | zero s =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder]
      omega
  | add A B ihA ihB =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder] at *
      omega
  | smul c A ih =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder] at *
      omega
  | product A B ihA ihB =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder] at *
      omega
  | perm e A ih =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder] at *
      omega
  | trace A ih =>
      simp only [CurvatureExpression.spatialDerivative, curvatureExpressionJetOrder] at *
      omega

theorem curvatureExpressionJetOrder_sumFin {s : ℕ} (n : ℕ)
    (A : Fin n → CurvatureExpression s) (B : ℕ)
    (h : ∀ q, curvatureExpressionJetOrder (A q) ≤ B) :
    curvatureExpressionJetOrder (CurvatureExpression.sumFin n A) ≤ B := by
  induction n with
  | zero =>
      simp only [CurvatureExpression.sumFin, curvatureExpressionJetOrder]
      exact Nat.zero_le B
  | succ n ih =>
      simp only [CurvatureExpression.sumFin, curvatureExpressionJetOrder]
      exact max_le (h 0) (ih (fun q => A q.succ) fun q => h q.succ)

theorem curvatureExpressionJetOrder_binaryContraction (k a b : ℕ)
    (e : Fin ((4 + a) + (4 + b)) ≃ Fin ((4 + k) + 4)) :
    curvatureExpressionJetOrder (CurvatureExpression.binaryContraction k a b e) ≤ max a b := by
  simp only [CurvatureExpression.binaryContraction, curvatureExpressionJetOrder]
  omega

theorem curvatureExpressionJetOrder_gamma (k : ℕ) :
    curvatureExpressionJetOrder (CurvatureExpression.gamma k) ≤ k + 1 := by
  have h₁ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + k)
    (fun q => CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic1 k q)) (k + 1)
    (fun q => le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  have h₂ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + k)
    (fun q => CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic2 k q)) (k + 1)
    (fun q => le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  have h₃ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + k)
    (fun q => CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic3 k q)) (k + 1)
    (fun q => le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  simp only [CurvatureExpression.gamma, curvatureExpressionJetOrder]
  omega

theorem curvatureExpressionJetOrder_comm (k : ℕ) :
    curvatureExpressionJetOrder (CurvatureExpression.comm k) ≤ k + 1 := by
  have h₁ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + k)
    (fun q => CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaDiffA k q)) (k + 1)
    (fun q => le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  have h₂ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + k)
    (fun q => CurvatureExpression.binaryContraction (k + 1) 0 (k + 1) (sigmaDiffB k q)) (k + 1)
    (fun q => le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  have h₃ := curvatureExpressionJetOrder_sumFin (s := 4 + (k + 1)) (4 + (k + 1))
    (fun q => if hq : q.val = 0 then
        CurvatureExpression.binaryContraction (k + 1) (k + 1) 0 (sigmaCurv0 k)
      else CurvatureExpression.binaryContraction (k + 1) (k + 1) 0 (sigmaCurvPos k q hq))
    (k + 1) (fun q => by
      by_cases hq : q.val = 0
      · simp only [dite_eq_left hq]
        exact le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp)
      · simp only [dite_eq_right hq]
        exact le_trans (curvatureExpressionJetOrder_binaryContraction _ _ _ _) (by simp))
  simp only [CurvatureExpression.comm, curvatureExpressionJetOrder]
  omega

theorem curvatureExpressionJetOrder_residual (k : ℕ) :
    curvatureExpressionJetOrder (CurvatureExpression.residual k) ≤ k + 1 := by
  induction k with
  | zero =>
      simp only [CurvatureExpression.residual]
      decide
  | succ k ih =>
      have h₁ := curvatureExpressionJetOrder_spatialDerivative (CurvatureExpression.residual k)
      have h₂ := curvatureExpressionJetOrder_comm k
      have h₃ := curvatureExpressionJetOrder_gamma k
      simp only [CurvatureExpression.residual, curvatureExpressionJetOrder]
      omega

def curvatureJetTracePoly {n : ℕ} (k : ℕ) (slots : Fin (4 + k) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (k + 2)) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.X (Sum.inl (i, j)) *
      MvPolynomial.X (Sum.inr ⟨⟨k + 2, by omega⟩, Fin.cons i (Fin.cons j slots)⟩)

def curvatureJetTimeDerivativePoly {n : ℕ} (k : ℕ) (slots : Fin (4 + k) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (k + 2)) ℝ :=
  curvatureJetTracePoly k slots +
    curvatureExpressionPoly (CurvatureExpression.residual k) (k + 2)
      (le_trans (curvatureExpressionJetOrder_residual k) (by omega)) slots

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetTracePoly {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) {k : ℕ} {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin (4 + k) → Fin n) :
    component0S (I := I) basis
        (metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
          (nablaKRm04Field S t (k + 2) x)) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S (k + 2) t basis)
        (curvatureJetTracePoly k slots) := by
  rw [← metricTraceFirstTwoField_apply]
  rw [component0S_metricTraceFirstTwoField (s := 4 + k) (S.base.metric t) basis
    (nablaKRm04Field S t (k + 2))]
  simp only [curvatureJetTracePoly, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, curvatureJetPolynomialValues]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureExpressionPoly_residual {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {t : ℝ} (ht : t ∈ D.regular) {k : ℕ} {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin (4 + k) → Fin n) :
    component0S (I := I) basis (rmResidualField S ⟨t, ht⟩ k x) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S (k + 2) t basis)
        (curvatureExpressionPoly (CurvatureExpression.residual k) (k + 2)
          (le_trans (curvatureExpressionJetOrder_residual k) (by omega)) slots) := by
  have hres : CurvatureExpression.eval S t (CurvatureExpression.residual k) =
      rmResidualField S ⟨t, ht⟩ k :=
    CurvatureExpression.eval_residual S ⟨t, ht⟩ k
  rw [← hres]
  exact component0S_curvatureExpressionPoly S t (CurvatureExpression.residual k) (k + 2)
    (le_trans (curvatureExpressionJetOrder_residual k) (by omega)) basis slots

theorem exists_nablaKRm04Field_time_derivative_polynomial (n k : ℕ) :
    ∃ Y : (Fin (4 + k) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (k + 2)) ℝ,
      ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
        [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
        IsSolutionOn S → ∀ t ∈ D.regular, ∀ x : M,
        ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
        ∀ slots : Fin (4 + k) → Fin n,
          HasDerivWithinAt
            (fun s => component0S (I := I) basis (nablaKRm04Field S s k x) slots)
            (MvPolynomial.eval (curvatureJetPolynomialValues S (k + 2) t basis)
              (Y slots)) D.carrier t := by
  refine ⟨fun slots => curvatureJetTimeDerivativePoly k slots, ?_⟩
  intro E _ _ _ _ _ H _ I _ M _ _ _ _ _ _ _ D S hS t ht x basis slots
  have hmain := hasDerivWithinAt_curvature_canonical_residual (I := I) (M := M) S hS k
    ⟨t, ht⟩ x
  have hcomp := (tensor0SEvalCLM (I := I) (M := M)
      (fun a : Fin (4 + k) => basis (slots a))).hasFDerivAt.comp_hasDerivWithinAt t hmain
  have hev : (⇑(tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a))) ∘
        fun r : ℝ => nablaKRm04Field S r k x) =
      fun s : ℝ => component0S (I := I) basis (nablaKRm04Field S s k x) slots := by
    funext s
    simp only [Function.comp_apply, tensor0SEvalCLM_apply, component0S_apply]
  rw [hev] at hcomp
  have hsplit : (tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a)))
        (metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
            (nablaKRm04Field S t (k + 2) x) + rmResidualField S ⟨t, ht⟩ k x) =
      component0S (I := I) basis
          (metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
            (nablaKRm04Field S t (k + 2) x)) slots +
        component0S (I := I) basis (rmResidualField S ⟨t, ht⟩ k x) slots := by
    rw [ContinuousLinearMap.map_add, tensor0SEvalCLM_apply, tensor0SEvalCLM_apply]
    rfl
  refine hcomp.congr_deriv ?_
  refine hsplit.trans ?_
  rw [eval_curvatureJetTracePoly (I := I) (M := M) S t basis slots,
    eval_curvatureExpressionPoly_residual (I := I) (M := M) S ht basis slots]
  simp only [curvatureJetTimeDerivativePoly, MvPolynomial.eval_add]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetTimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetPolynomials.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

theorem hasDerivWithinAt_eval_rename_pderiv {σ τ : Type*} [Fintype σ]
    (ι : σ → τ) (A : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    {w : ℝ → τ → ℝ} {J : Set ℝ} {t : ℝ}
    (hd : ∀ i, HasDerivWithinAt (fun s => w s (ι i))
      (MvPolynomial.eval (w t) (A i)) J t) :
    HasDerivWithinAt
      (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P))
      (MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P))) J t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (MvPolynomial.C c))) =
        fun _ : ℝ => c := by
      funext s
      simp
    have hder : MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (MvPolynomial.C c))) = 0 := by
      simp
    rw [hfun, hder]
    exact hasDerivWithinAt_const t J c
  | add P Q hP hQ =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P + Q))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) +
          MvPolynomial.eval (w s) (MvPolynomial.rename ι Q) := by
      funext s
      simp
    rw [hfun]
    have hsum : (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (P + Q))) =
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P)) +
          ∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i Q) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum, map_add]
    exact hP.fun_add hQ
  | mul_X P i hP =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P * MvPolynomial.X i))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) * w s (ι i) := by
      funext s
      simp
    rw [hfun]
    have hthis : ∀ j : σ, MvPolynomial.eval (w t)
          (A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          (if j = i then MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι P) else 0) := by
      intro j
      by_cases hji : j = i
      · rw [ite_eq_left hji, MvPolynomial.pderiv_mul, hji, MvPolynomial.pderiv_X_self, mul_one]
        simp only [map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
      · rw [ite_eq_right hji, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hji),
          mul_zero, add_zero]
        simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
    have hsum : MvPolynomial.eval (w t)
          (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          MvPolynomial.eval (w t) (A i) * MvPolynomial.eval (w t) (MvPolynomial.rename ι P) := by
      rw [map_sum, Finset.sum_congr rfl (fun j _ => hthis j), Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, map_sum]
        exact congrArg (· * w t (ι i)) (Finset.sum_congr rfl fun j _ =>
          (MvPolynomial.eval_mul (f := w t) (p := A j)
            (q := MvPolynomial.rename ι (MvPolynomial.pderiv j P))).symm)
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [ite_eq_right hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    simpa only [mul_comm] using hP.fun_mul (hd i)

def curvatureJetVariableDerivative (n N K : ℕ) (h : N + 2 ≤ K) :
    CurvatureJetPolynomialVariable n N → MvPolynomial (CurvatureJetPolynomialVariable n K) ℝ
  | Sum.inl ij => MvPolynomial.C 2 * ∑ a : Fin n, ∑ c : Fin n,
      MvPolynomial.X (Sum.inl (ij.1, a)) * MvPolynomial.X (Sum.inl (ij.2, c)) *
        curvatureJetRicciPoly (n := n) K a c
  | Sum.inr ks => MvPolynomial.rename
      (curvatureJetVariableCastLe (ks.1.val + 2) K (by have := ks.1.isLt; omega))
      (curvatureJetTimeDerivativePoly (n := n) ks.1.val ks.2)

def curvatureJetSharpPoly (n N : ℕ) (i j : Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ :=
  ∑ f : Fin n, MvPolynomial.X (Sum.inl (j, f)) * curvatureJetRicciPoly (n := n) N i f

noncomputable def mixedJetDerivativePolynomialAux (n p : ℕ) :
    (q : ℕ) → ((Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ) →
      (Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ
  | 0, _, slots => curvatureJetTimeDerivativePoly (n := n) p slots
  | q + 1, P, slots =>
      ∑ i : CurvatureJetPolynomialVariable n (p + 2 * (q + 1)),
        curvatureJetVariableDerivative n (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega) i *
          MvPolynomial.rename
            (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
            (MvPolynomial.pderiv i (P slots))

noncomputable def mixedJetPolynomial (n p : ℕ) :
    (q : ℕ) → (Fin (4 + p) → Fin n) →
      MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ
  | 0 => fun slots => MvPolynomial.X (Sum.inr ⟨⟨p, Nat.lt_succ_self p⟩, slots⟩)
  | q + 1 => fun slots =>
      mixedJetDerivativePolynomialAux n p q (mixedJetPolynomial n p q) slots +
      ∑ k : Fin (4 + p), ∑ e : Fin n,
        curvatureJetSharpPoly (n := n) (p + 2 * q + 2) (slots k) e *
          MvPolynomial.rename
            (curvatureJetVariableCastLe (p + 2 * q) (p + 2 * q + 2) (by omega))
            (mixedJetPolynomial n p q (Function.update slots k e))

noncomputable def mixedJetDerivativePolynomial (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ :=
  mixedJetDerivativePolynomialAux n p q (mixedJetPolynomial n p q) slots

noncomputable def mixedJetRicciCorrection (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ :=
  ∑ k : Fin (4 + p), ∑ e : Fin n,
    curvatureJetSharpPoly (n := n) (p + 2 * q + 2) (slots k) e *
      MvPolynomial.rename
        (curvatureJetVariableCastLe (p + 2 * q) (p + 2 * q + 2) (by omega))
        (mixedJetPolynomial n p q (Function.update slots k e))

theorem mixedJetPolynomial_succ (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    mixedJetPolynomial n p (q + 1) slots =
      mixedJetDerivativePolynomial n p q slots + mixedJetRicciCorrection n p q slots := rfl

section Helper

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetRicciPolyAtLevel (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetRicciPoly (n := n) N i j) =
      metricRicciAt (S.base.metric t) x (vec2 (basis i) (basis j)) := by
  classical
  have hrm04 : (S.base.rm04 t) x =
      metricRm04At (I := I) (M := M) (S.base.metric t) x :=
    metricRm04_apply (I := I) (M := M) (S.base.metric t) x
  have hbridge : ∀ a c : Fin n,
      component0S (I := I) basis (nablaKRm04Field (I := I) S t 0 x) (slots4 a i j c) =
        component0S (I := I) basis
          (metricRm04At (I := I) (M := M) (S.base.metric t) x) (slots4 a i j c) := by
    intro a c
    rw [nablaKRm04Field_zero, hrm04]
  let K := metricCurvatureSections (I := I) (M := M) (S.base.metric t)
  have hLower := rm04LowersRm13At_of_realizes (I := I) (S.base.metric t)
    (metricCov (S.base.metric t))
    (metricRm13 (S.base.metric t)) (metricRm04 (S.base.metric t))
    K.rm13Realizes K.rm04Realizes x
  have hTrace := ricciFirstTraceAt_of_rm13_section (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
    (metricRicci (S.base.metric t)) (metricRm13 (S.base.metric t))
    (metricRm04 (S.base.metric t)) K.ricciRealizes hLower i j
  simpa only [curvatureJetRicciPoly, curvatureJetRmVar, map_sum, map_mul,
    MvPolynomial.eval_X, curvatureJetPolynomialValues, hbridge,
    ← rm04CompAt_apply, rm04CompAt,
    metricRicci_apply, metricRm04_apply] using hTrace.symm

end Helper
section NablaDerivative

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem curvatureJetTimeDerivativePoly_hasDerivWithinAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {n k : ℕ} (t : ℝ) (ht : t ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin (4 + k) → Fin n) :
    HasDerivWithinAt
      (fun s => component0S (I := I) basis (nablaKRm04Field S s k x) slots)
      (MvPolynomial.eval (curvatureJetPolynomialValues S (k + 2) t basis)
        (curvatureJetTimeDerivativePoly (n := n) k slots)) D.carrier t := by
  have hmain := hasDerivWithinAt_curvature_canonical_residual (I := I) (M := M) S hS k
    ⟨t, ht⟩ x
  have hcomp := (tensor0SEvalCLM (I := I) (M := M)
      (fun a : Fin (4 + k) => basis (slots a))).hasFDerivAt.comp_hasDerivWithinAt t hmain
  have hev : (⇑(tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a))) ∘
        fun r : ℝ => nablaKRm04Field S r k x) =
      fun s : ℝ => component0S (I := I) basis (nablaKRm04Field S s k x) slots := by
    funext s
    simp only [Function.comp_apply, tensor0SEvalCLM_apply, component0S_apply]
  rw [hev] at hcomp
  have hsplit : (tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a)))
        (metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
            (nablaKRm04Field S t (k + 2) x) + rmResidualField S ⟨t, ht⟩ k x) =
      component0S (I := I) basis
          (metricTraceFirstTwo0STensor (I := I) (S.base.metric t)
            (nablaKRm04Field S t (k + 2) x)) slots +
        component0S (I := I) basis (rmResidualField S ⟨t, ht⟩ k x) slots := by
    rw [ContinuousLinearMap.map_add, tensor0SEvalCLM_apply, tensor0SEvalCLM_apply]
    rfl
  refine hcomp.congr_deriv ?_
  refine hsplit.trans ?_
  rw [eval_curvatureJetTracePoly (I := I) (M := M) S t basis slots,
    eval_curvatureExpressionPoly_residual (I := I) (M := M) S ht basis slots]
  simp only [curvatureJetTimeDerivativePoly, MvPolynomial.eval_add]

end NablaDerivative
section VariableDerivative

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem hasDerivWithinAt_curvatureJetPolynomialValues_variableDerivative
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (t : D.RegularTime) {x : M}
    {n N : ℕ} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    ∀ i : CurvatureJetPolynomialVariable n N,
      HasDerivWithinAt
        (fun s => curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) s basis
          (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2) i))
        (MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) (t : ℝ) basis)
          (curvatureJetVariableDerivative n N (N + 2) le_rfl i)) D.carrier (t : ℝ) := by
  intro i
  cases i with
  | inl ij =>
    have hd := basisInvMetric_hasDerivWithinAt_of_pairings (I := I) (S.base.metric) basis
      (fun a c => metricRicciAt (S.base.metric (t : ℝ)) x (vec2 (basis a) (basis c)))
      (fun a c => (metricDerivAt S hS t x (basis a) (basis c)).hasDerivWithinAt) (J := D.carrier)
      ij.1 ij.2
    refine hd.congr_deriv ?_
    simp only [curvatureJetVariableDerivative, curvatureJetPolynomialValues, map_mul, map_sum,
      MvPolynomial.eval_X, MvPolynomial.eval_C,
      eval_curvatureJetRicciPolyAtLevel (N := N + 2) S (t : ℝ) basis]
  | inr ks =>
    have hd := curvatureJetTimeDerivativePoly_hasDerivWithinAt S hS (t : ℝ) t.2 x basis ks.2
    refine hd.congr_deriv ?_
    have hcast : (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) (t : ℝ) basis) ∘
        (curvatureJetVariableCastLe (ks.1.val + 2) (N + 2) (by have := ks.1.isLt; omega)) =
        curvatureJetPolynomialValues (I := I) (M := M) S (ks.1.val + 2) (t : ℝ) basis := by
      funext v
      exact curvatureJetPolynomialValues_castLe S (by omega) (t : ℝ) basis v
    simp only [curvatureJetVariableDerivative, MvPolynomial.eval_rename, hcast]

end VariableDerivative
section Sharp

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem eval_curvatureJetSharpPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetSharpPoly (n := n) N i j) =
      basis.repr (ricciSharp (I := I) (S.base.metric t) x (basis i)) j := by
  simp only [curvatureJetSharpPoly, map_sum, map_mul, MvPolynomial.eval_X,
    curvatureJetPolynomialValues, eval_curvatureJetRicciPolyAtLevel (N := N) S t basis]
  symm
  simpa only [inner_ricciSharp, metricRicciAt_apply_eq_ricciTensor] using
    (basis_repr_eq_sum_inv_inner (I := I) (S.base.metric t) x basis
      (basisInvMetric (I := I) (S.base.metric t) x basis)
      (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
      (ricciSharp (I := I) (S.base.metric t) x (basis i)) j)

omit [SigmaCompactSpace M] in
theorem component0S_covariantEndomorphismAction0S_correction
    {p N n : ℕ} {x : M} {A : Tensor0SSpace (4 + p) I x}
    {P : (Fin (4 + p) → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hA : ∀ slots, component0S (I := I) basis A slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis) (P slots))
    (slots : Fin (4 + p) → Fin n) :
    component0S (I := I) basis
        (covariantEndomorphismAction0S (I := I) A
          (ricciSharp (I := I) (S.base.metric t) x)) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) t basis)
        (∑ k : Fin (4 + p), ∑ e : Fin n,
          curvatureJetSharpPoly (n := n) (N + 2) (slots k) e *
            MvPolynomial.rename
              (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2))
              (P (Function.update slots k e))) := by
  have haction : component0S (I := I) basis
      (covariantEndomorphismAction0S (I := I) A
        (ricciSharp (I := I) (S.base.metric t) x)) slots =
      ∑ k : Fin (4 + p), ∑ e : Fin n,
        basis.repr (ricciSharp (I := I) (S.base.metric t) x (basis (slots k))) e *
          component0S (I := I) basis A (Function.update slots k e) :=
    tensor0SComponent_covariantEndomorphismAction0S (I := I) basis A
      (ricciSharp (I := I) (S.base.metric t) x) slots
  have hcast : (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) t basis) ∘
      (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2)) =
      curvatureJetPolynomialValues (I := I) (M := M) S N t basis := by
    funext v
    exact curvatureJetPolynomialValues_castLe S (Nat.le_add_right N 2) t basis v
  rw [haction, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, eval_curvatureJetSharpPoly (N := N + 2) S t basis (slots k) e,
    MvPolynomial.eval_rename, hcast, hA (Function.update slots k e)]

end Sharp


section Main

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M] in
theorem tensor0SSpace_eq_zero_of_finrank_zero {s : ℕ} {x : M} (hs : 0 < s)
    (h0 : Module.finrank ℝ E = 0) (T : Tensor0SSpace s I x) : T = 0 := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp h0
  apply Tensor0SSpace.toModel_injective
  change Tensor0SSpace.toModel T = Tensor0SSpace.toModel (0 : Tensor0SSpace s I x)
  rw [Tensor0SSpace.toModel_zero]
  ext v
  exact (Tensor0SSpace.toModel T).map_coord_zero (⟨0, hs⟩ : Fin s) (Subsingleton.elim _ _)

omit [SigmaCompactSpace M] in
theorem mixedJetPolynomial_hasDerivWithinAt (n p : ℕ) (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) :
    ∀ q : ℕ, ∀ t ∈ D.regular, ∀ x : M,
      ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
      HasDerivWithinAt
        (fun s => iteratedMetricTimeDerivWithin S.base.metric D.carrier
          (fun s => nablaKRm04Field S s p x) q s)
        (tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
          (curvatureJetPolynomialValues S (p + 2 * q + 2) t basis)) D.carrier t ∧
      ∀ slots : Fin (4 + p) → Fin n,
        component0S (I := I) basis
          (iteratedMetricTimeDerivWithin S.base.metric D.carrier
            (fun s => nablaKRm04Field S s p x) q t) slots =
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis)
            (mixedJetPolynomial n p q slots) := by
  intro q
  induction q with
  | zero =>
    intro t ht x basis
    constructor
    · refine tensor0S_hasDerivWithinAt_of_components (I := I) basis ?_
      intro slots
      have hd := curvatureJetTimeDerivativePoly_hasDerivWithinAt S hS t ht x basis slots
      simpa only [iteratedMetricTimeDerivWithin_zero, component0S_tensorOfPolynomialComponents,
        mixedJetDerivativePolynomial, mixedJetDerivativePolynomialAux] using hd
    · intro slots
      simp only [iteratedMetricTimeDerivWithin_zero, mixedJetPolynomial,
        curvatureJetPolynomialValues, MvPolynomial.eval_X]
  | succ q ih =>
    intro t ht x basis
    have hnext : ∀ s ∈ D.regular, ∀ slots : Fin (4 + p) → Fin n,
        component0S (I := I) basis
          (iteratedMetricTimeDerivWithin S.base.metric D.carrier
            (fun s => nablaKRm04Field S s p x) (q + 1) s) slots =
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots) := by
      intro s hs slots
      have huniqS : UniqueDiffWithinAt ℝ D.carrier s :=
        uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds hs)
      have hval : iteratedMetricTimeDerivWithin S.base.metric D.carrier
          (fun s => nablaKRm04Field S s p x) (q + 1) s =
          tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
              (curvatureJetPolynomialValues S (p + 2 * q + 2) s basis) +
            covariantEndomorphismAction0S (I := I)
              (iteratedMetricTimeDerivWithin S.base.metric D.carrier
                (fun s => nablaKRm04Field S s p x) q s)
              (ricciSharp (I := I) (S.base.metric s) x) := by
        have hder := (ih s hs x basis).1.derivWithin huniqS
        have hder' : derivWithin (iteratedMetricTimeDerivWithin S.base.metric D.carrier
            (fun s => nablaKRm04Field S s p x) q) D.carrier s =
            tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
              (curvatureJetPolynomialValues S (p + 2 * q + 2) s basis) := hder
        rw [iteratedMetricTimeDerivWithin_succ, metricTimeDerivWithin, hder']
      rw [hval, component0S_add_field (I := I), component0S_tensorOfPolynomialComponents,
        component0S_covariantEndomorphismAction0S_correction (p := p) (N := p + 2 * q)
          (A := iteratedMetricTimeDerivWithin S.base.metric D.carrier
            (fun s => nablaKRm04Field S s p x) q s)
          (P := mixedJetPolynomial n p q) S s basis
          (fun slots' => (ih s hs x basis).2 slots') slots,
        mixedJetPolynomial_succ, map_add]
      rfl
    constructor
    · refine tensor0S_hasDerivWithinAt_of_components (I := I) basis ?_
      intro slots
      rw [component0S_tensorOfPolynomialComponents]
      have hpt : ∀ u : ℝ,
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) u basis)
              (mixedJetPolynomial n p (q + 1) slots) =
            MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) u basis)
              (MvPolynomial.rename
                (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
                (mixedJetPolynomial n p (q + 1) slots)) := fun u => by
        symm
        rw [MvPolynomial.eval_rename]
        exact congrArg
          (fun f => MvPolynomial.eval f (mixedJetPolynomial n p (q + 1) slots))
          (funext fun i => curvatureJetPolynomialValues_castLe S (by omega) u basis i)
      have hchain : HasDerivWithinAt
          (fun s => MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots))
          (MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) t basis)
            (mixedJetDerivativePolynomial n p (q + 1) slots)) D.carrier t := by
        have hd := hasDerivWithinAt_eval_rename_pderiv
          (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
          (curvatureJetVariableDerivative n (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
          (mixedJetPolynomial n p (q + 1) slots)
          (w := fun s j => curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) s basis j)
          (J := D.carrier) (t := t)
          (fun i => hasDerivWithinAt_curvatureJetPolynomialValues_variableDerivative
            S hS ⟨t, ht⟩ basis i)
        refine ((Filter.EventuallyEq.hasDerivWithinAt_iff (Filter.Eventually.of_forall hpt)
          (hpt t)).mpr hd).congr_deriv ?_
        simp only [mixedJetDerivativePolynomial, mixedJetDerivativePolynomialAux]
      have hev : (fun s => component0S (I := I) basis
            (iteratedMetricTimeDerivWithin S.base.metric D.carrier
              (fun s => nablaKRm04Field S s p x) (q + 1) s) slots) =ᶠ[𝓝[D.carrier] t]
          (fun s => MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (D.regular_isOpen.mem_nhds ht)] with s hs
        exact hnext s hs slots
      exact (Filter.EventuallyEq.hasDerivWithinAt_iff hev (hnext t ht slots)).mpr hchain
    · exact fun slots => hnext t ht slots

end Main

theorem exists_mixed_curvature_jet_polynomials (n p q : ℕ) :
    ∃ P : (Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ,
      ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [I.Boundaryless]
        {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
        [T2Space M] [SigmaCompactSpace M]
        {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
        IsSolutionOn S → ∀ t ∈ D.regular, ∀ x : M,
        ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
          DifferentiableAt ℝ
            (iteratedMetricTimeDerivWithin S.base.metric D.carrier
              (fun s => nablaKRm04Field S s p x) q) t ∧
          ∀ slots : Fin (4 + p) → Fin n,
            component0S (I := I) basis
              (iteratedMetricTimeDerivWithin S.base.metric D.carrier
                (fun s => nablaKRm04Field S s p x) q t) slots =
              MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis)
                (P slots) := by
  classical
  refine ⟨mixedJetPolynomial n p q, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ D S hS t ht x basis
  by_cases hn : n = 0
  · subst hn
    have h0 : Module.finrank ℝ E = 0 := by
      change Module.finrank ℝ (TangentSpace I x) = 0
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis
    refine ⟨?_, ?_⟩
    · refine (Filter.EventuallyEq.differentiableAt_iff
        (f₀ := iteratedMetricTimeDerivWithin S.base.metric D.carrier
          (fun s => nablaKRm04Field S s p x) q)
        (f₁ := fun _ : ℝ => (0 : Tensor0SSpace (4 + p) I x))
        (Filter.Eventually.of_forall fun s =>
          tensor0SSpace_eq_zero_of_finrank_zero (by omega) h0 _)).mpr
        (differentiableAt_const (0 : Tensor0SSpace (4 + p) I x))
    · intro slots
      exact Fin.elim0 (slots ⟨0, by omega⟩)
  · let : NeZero (Module.finrank ℝ E) := ⟨fun hzero => hn (by
      have hcard : Module.finrank ℝ E = n := by
        change Module.finrank ℝ (TangentSpace I x) = n
        simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis
      exact hcard ▸ hzero)⟩
    obtain ⟨hd, hcomp⟩ := mixedJetPolynomial_hasDerivWithinAt n p S hS q t ht x basis
    exact ⟨(hd.hasDerivAt (D.regular_mem_nhds ht)).differentiableAt, hcomp⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/MixedJetPolynomials.lean ======
