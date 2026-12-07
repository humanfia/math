-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/TensorInner/Estimates/ComponentBounds.lean, DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/EuclideanComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import Submission.DG.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
import Submission.DG.Geometry.Curvature.Naturality.OpenSubtype
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Geodesic.Equation.MetricSpray

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Estimates/ComponentBounds.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace Tensor0SBundle

open scoped Manifold ContDiff BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem exists_orthonormal_basis_norm_le_of_coercive
    (g : SmoothRiemannianMetric I M) (x : M)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ v : TangentSpace I x, c * ‖v‖ ^ 2 ≤ g.inner x v v) :
    ∃ basis : Module.Basis
        (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) ∧
        ∀ i, ‖(basis i : TangentSpace I x)‖ ≤ (Real.sqrt c)⁻¹ := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  refine ⟨basis, hON, fun i => ?_⟩
  have h1 : c * ‖(basis i : TangentSpace I x)‖ ^ 2 ≤ 1 := by
    have h := hlow (basis i)
    rw [hON i i, ite_eq_left rfl] at h
    exact h
  have hs : Real.sqrt c > 0 := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c * Real.sqrt c = c :=
    Real.mul_self_sqrt (le_of_lt hc)
  rw [inv_eq_one_div, le_div_iff₀ hs]
  nlinarith [h1, hsq, norm_nonneg (basis i : TangentSpace I x),
    sq_nonneg (‖(basis i : TangentSpace I x)‖ * Real.sqrt c - 1)]

theorem sqrt_normSq0S_le_of_metric_equiv_of_component_bound
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g₀ g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (hinv₀ : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Idx)))
    {C B : ℝ} (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I x,
      C⁻¹ * g₀.inner x v v ≤ g.inner x v v ∧
        g.inner x v v ≤ C * g₀.inner x v v)
    (T : Tensor0SSpace s I x) (hBnn : 0 ≤ B)
    (hB : ∀ slots : Fin s → Idx,
      |component0S (I := I) basis T slots| ≤ B) :
    Real.sqrt (normSq0S (I := I) g x s T) ≤
      Real.sqrt (C ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
  have hflat := normSq0S_le_card_of_component_bound
    (I := I) g₀ x s basis hinv₀ T B hBnn hB
  have hroot : Real.sqrt (normSq0S (I := I) g₀ x s T) ≤
      Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B := by
    calc
      Real.sqrt (normSq0S (I := I) g₀ x s T) ≤
          Real.sqrt ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
        Real.sqrt_le_sqrt hflat
      _ = Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) *
          Real.sqrt (B ^ 2) :=
        Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hBnn]
  exact (sqrt_normSq0S_le_of_metric_equiv (I := I)
    g₀ g x s hC hequiv T).trans
      (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))

theorem sqrt_normSq0S_le_of_component_bound_of_coercive
    {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    {c B : ℝ} (hc : 0 < c)
    (hlow : ∀ v : TangentSpace I x,
      c * ‖v‖ * ‖v‖ ≤ g.inner x v v)
    (T : Tensor0SSpace s I x) (hBnn : 0 ≤ B)
    (hB : ∀ slots : Fin s → Idx,
      |component0S (I := I) basis T slots| ≤ B) :
    let coordSum :=
      ∑ i : Idx, ‖(basis.coord i).toContinuousLinearMap‖
    let epsBasis := c⁻¹ * coordSum ^ 2 + 1
    Real.sqrt (normSq0S (I := I) g x s T) ≤
      Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
  classical
  dsimp only
  let coordSum : ℝ :=
    ∑ i : Idx, ‖(basis.coord i).toContinuousLinearMap‖
  let epsBasis : ℝ := c⁻¹ * coordSum ^ 2 + 1
  let gInv := basisInvMetric (I := I) g x basis
  have hcoordSum_nonneg : 0 ≤ coordSum :=
    Finset.sum_nonneg fun i _ => norm_nonneg
      (basis.coord i).toContinuousLinearMap
  have hcoord_le (i : Idx) :
      ‖(basis.coord i).toContinuousLinearMap‖ ≤ coordSum := by
    exact Finset.single_le_sum
      (fun j _ => norm_nonneg (basis.coord j).toContinuousLinearMap)
      (Finset.mem_univ i)
  have hco : IsCoercive (g.inner x) := ⟨c, hc, hlow⟩
  have hsharp_eq (i : Idx) :
      (tangentFlatEquiv (I := I) g x).symm (basis.coord i) =
        IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap := by
    apply (tangentFlatEquiv (I := I) g x).injective
    rw [(tangentFlatEquiv (I := I) g x).apply_symm_apply]
    ext v
    change basis.coord i v =
      g.inner x
        (IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap) v
    exact congrArg (fun eta : TangentSpace I x →L[ℝ] ℝ => eta v)
      (IsCoercive.apply_sharp hco
        (basis.coord i).toContinuousLinearMap).symm
  have hgInv_bound (i j : Idx) :
      |gInv i j| ≤ c⁻¹ * coordSum ^ 2 := by
    have hsharp := IsCoercive.sharp_norm_le hco hc hlow
      (basis.coord i).toContinuousLinearMap
    have heval := (basis.coord j).toContinuousLinearMap.le_opNorm
      (IsCoercive.sharp hco (basis.coord i).toContinuousLinearMap)
    calc
      |gInv i j| =
          ‖(basis.coord j).toContinuousLinearMap
            (IsCoercive.sharp hco
              (basis.coord i).toContinuousLinearMap)‖ := by
        rw [Real.norm_eq_abs]
        simp only [gInv, basisInvMetric, hsharp_eq i]
        rfl
      _ ≤ ‖(basis.coord j).toContinuousLinearMap‖ *
          ‖hco.sharp (basis.coord i).toContinuousLinearMap‖ := heval
      _ ≤ coordSum *
          (c⁻¹ * ‖(basis.coord i).toContinuousLinearMap‖) :=
        mul_le_mul (hcoord_le j) hsharp
          (norm_nonneg _) hcoordSum_nonneg
      _ ≤ coordSum * (c⁻¹ * coordSum) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hcoord_le i) (inv_nonneg.mpr hc.le))
          hcoordSum_nonneg
      _ = c⁻¹ * coordSum ^ 2 := by ring
  have heps_nonneg : 0 ≤ epsBasis := by
    dsimp only [epsBasis]
    positivity
  have hnear : ∀ i j : Idx,
      |gInv i j - (if i = j then (1 : ℝ) else 0)| ≤ epsBasis := by
    intro i j
    calc
      |gInv i j - (if i = j then (1 : ℝ) else 0)| ≤
          |gInv i j| + |(if i = j then (1 : ℝ) else 0)| :=
        by simpa using
          (abs_sub_le (gInv i j) 0
            (if i = j then (1 : ℝ) else 0))
      _ ≤ c⁻¹ * coordSum ^ 2 + 1 := by
        apply add_le_add (hgInv_bound i j)
        split_ifs <;> simp
      _ = epsBasis := rfl
  have hginv : MetricInverseInBasis (I := I) g x basis gInv :=
    basisInvMetric_isInverse (I := I) g x basis
  have hnorm := normSq0S_le_pow_sum_comp_sq
    (I := I) g x s basis gInv epsBasis heps_nonneg hginv hnear T
  have hsum :
      (∑ slots : Fin s → Idx,
          tensor0SComponent (I := I) T (fun i => basis i) slots ^ 2) ≤
        (Fintype.card (Fin s → Idx) : ℝ) * B ^ 2 := by
    calc
      (∑ slots : Fin s → Idx,
          tensor0SComponent (I := I) T (fun i => basis i) slots ^ 2) ≤
          ∑ _slots : Fin s → Idx, B ^ 2 := by
        apply Finset.sum_le_sum
        intro slots _
        have habs :
            |tensor0SComponent (I := I) T (fun i => basis i) slots| ≤
              |B| := by
          simpa only [tensor0SComponent_apply, component0S_apply,
            abs_of_nonneg hBnn] using hB slots
        simpa only [sq_abs] using sq_le_sq.mpr habs
      _ = (Fintype.card (Fin s → Idx) : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfactor_nonneg :
      0 ≤ ((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s := by
    positivity
  have hnorm' :
      normSq0S (I := I) g x s T ≤
        ((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s *
          ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hsum hfactor_nonneg)
  calc
    Real.sqrt (normSq0S (I := I) g x s T) ≤
        Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s *
            ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2)) :=
      Real.sqrt_le_sqrt hnorm'
    _ = Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        Real.sqrt ((Fintype.card (Fin s → Idx) : ℝ) * B ^ 2) :=
      Real.sqrt_mul hfactor_nonneg _
    _ = Real.sqrt
          (((1 + epsBasis) * (Fintype.card Idx : ℝ)) ^ s) *
        (Real.sqrt (Fintype.card (Fin s → Idx) : ℝ) * B) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hBnn]

end Tensor0SBundle
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Estimates/ComponentBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/EuclideanComponents.lean ======
section


set_option autoImplicit false

noncomputable section

universe uE

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set
open Bundle Manifold
open scoped ContDiff Manifold BigOperators

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]

local instance euclideanDualNormedAddCommGroup : NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance euclideanDualNormedSpace : NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

local instance euclideanBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance euclideanBilinearNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def constantModelVectorFieldSection (v : E) :
    ContMDiffSection 𝓘(Real, E) E (∞ : WithTop ℕ∞)
      (TangentSpace 𝓘(Real, E) : E → Type _) where
  toFun := fun x : E => (show TangentSpace 𝓘(Real, E) x from v)
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

omit [NeZero (Module.finrank Real E)] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem constantModelVectorFieldSection_apply (v x : E) :
    constantModelVectorFieldSection v x = constantModelVectorField v x := by
  exact (tangentSpaceModelContinuousLinearEquiv_symm_apply
    (I := 𝓘(Real, E)) x v).symm

omit [NeZero (Module.finrank Real E)] [FiniteDimensional ℝ E] in
theorem constantBasis_isLocalFrameOn
    {Idx : Type*}
    (U : TopologicalSpace.Opens E)
    (e : Module.Basis Idx Real E) :
    IsLocalFrameOn 𝓘(Real, E) E (1 : WithTop ℕ∞)
      (fun i (x : U) => (show TangentSpace 𝓘(Real, E) x from e i)) Set.univ := by
  constructor
  · intro _x _hx
    change LinearIndependent Real e
    exact e.linearIndependent
  · intro _x _hx
    change ⊤ ≤ Submodule.span Real (Set.range e)
    rw [e.span_eq]
  · intro i
    have hsmooth : ContMDiff 𝓘(Real, E)
        (𝓘(Real, E).prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (T% (fun y : U => (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
          (I := 𝓘(Real, E)) U (constantModelVectorFieldSection (E := E) (e i))) y)) :=
      (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
        (I := 𝓘(Real, E)) U (constantModelVectorFieldSection (E := E) (e i))).contMDiff.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hsec : ContMDiffOn 𝓘(Real, E)
        (𝓘(Real, E).prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (T% (fun y : U => (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
          (I := 𝓘(Real, E)) U (constantModelVectorFieldSection (E := E) (e i))) y))
        Set.univ := hsmooth.contMDiffOn
    refine hsec.congr ?_
    intro y _hy
    refine TotalSpace.ext rfl ?_
    apply heq_of_eq
    rw [DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection_apply]
    with_unfolding_all
      rfl

private noncomputable def flatModelMetric :
    SmoothRiemannianMetric 𝓘(Real, E) E where
  inner := (riemannianMetricVectorSpace E).inner
  symm := (riemannianMetricVectorSpace E).symm
  pos := (riemannianMetricVectorSpace E).pos
  isVonNBounded := (riemannianMetricVectorSpace E).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top

omit [NeZero (Module.finrank Real E)] in
theorem metricDerivNorm_le_of_iterCovComp_le_of_equiv
    (V : TopologicalSpace.Opens E) [T2Space V]
    (G g : SmoothRiemannianMetric 𝓘(Real, E) V) (a : Nat) (z : V)
    {C B : Real} (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hequiv : ∀ v : E,
      C⁻¹ * ‖v‖ ^ 2 ≤ g.inner z v v ∧
        g.inner z v v ≤ C * ‖v‖ ^ 2)
    (hcomp : ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
      |iterCovComp (I := 𝓘(Real, E)) (M := V)
          (fun i _ ↦ (stdOrthonormalBasis Real E).toBasis i)
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, E)) g)
            (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i)
            (constantBasis_isLocalFrameOn V
              (stdOrthonormalBasis Real E).toBasis) y)
          (frameComp0S (I := 𝓘(Real, E))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g)
            (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i))
          a z slots| ≤ B) :
    metricDerivNorm (I := 𝓘(Real, E)) a G g g z ≤
      Real.sqrt (C ^ (2 + a)) *
        (Real.sqrt
          (Fintype.card
            (Fin (2 + a) → Fin (Module.finrank Real E)) : Real) * B) := by
  classical
  let e : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    (stdOrthonormalBasis Real E).toBasis
  let frame : Fin (Module.finrank Real E) →
      (y : V) → TangentSpace 𝓘(Real, E) y := fun i _ ↦ e i
  let hframe : IsLocalFrameOn 𝓘(Real, E) E (1 : WithTop ℕ∞)
      frame Set.univ := constantBasis_isLocalFrameOn V e
  let g0 := (flatModelMetric (E := E)).restrictOpen (I := 𝓘(Real, E)) V
  have hON0 : ∀ i j : Fin (Module.finrank Real E),
      g0.inner z (e i) (e j) = if i = j then (1 : Real) else 0 := by
    intro i j
    have h := (stdOrthonormalBasis Real E).inner_eq_ite i j
    with_unfolding_all
      exact h
  have hinv0 : Tensor0SBundle.MetricInverseInBasis
      (I := 𝓘(Real, E)) g0 z e
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real E))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := 𝓘(Real, E)) g0 e hON0
    with_unfolding_all
      change Tensor0SBundle.MetricInverseInBasis
        (I := modelWithCornersSelf Real E) g0 z e
          (fun i j => if i = j then 1 else 0)
    exact h
  have hequiv' : ∀ v : TangentSpace 𝓘(Real, E) z,
      C⁻¹ * g0.inner z v v ≤ g.inner z v v ∧
        g.inner z v v ≤ C * g0.inner z v v := by
    intro v
    change E at v
    have hg0 : g0.inner z v v = ‖v‖ ^ 2 := by
      have h := real_inner_self_eq_norm_sq v
      with_unfolding_all
        exact h
    rw [hg0]
    exact hequiv v
  obtain ⟨b, hbON⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓘(Real, E)) g z
  have hbinv : Tensor0SBundle.MetricInverseInBasis
      (I := 𝓘(Real, E)) g z b
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace 𝓘(Real, E) z)))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := 𝓘(Real, E)) g b hbON
    with_unfolding_all
      change Tensor0SBundle.MetricInverseInBasis
        (I := modelWithCornersSelf Real E) g z b
          (fun i j => if i = j then 1 else 0)
    exact h
  rw [metricDerivNorm_eq_iterCov (I := 𝓘(Real, E)) G g g a b hbinv]
  apply Tensor0SBundle.sqrt_normSq0S_le_of_metric_equiv_of_component_bound
    (I := 𝓘(Real, E)) g0 g z (2 + a) e hinv0
      (C := C) (B := B) hC hequiv' _ hB
  intro slots
  with_unfolding_all
    change
      |iterCov (I := modelWithCornersSelf Real E) g 2
        (Tensor0SBundle.metricTensorField (I := modelWithCornersSelf Real E) G -
          Tensor0SBundle.metricTensorField (I := modelWithCornersSelf Real E) g)
        a z (fun q ↦ e (slots q))| ≤ B
  have ht := iterCovComp_eq_iterCov (I := 𝓘(Real, E)) g
    (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
      Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g)
    frame hframe isOpen_univ a (Set.mem_univ z) slots
  have ht' :
      iterCovComp (I := 𝓘(Real, E)) frame
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, E)) g) frame hframe y)
          (frameComp0S (I := 𝓘(Real, E))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g) frame)
          a z slots =
        iterCov (I := 𝓘(Real, E)) g 2
          (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
            Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g)
          a z (fun q ↦ e (slots q)) := by
    have htuple : frameTuple (I := modelWithCornersSelf Real E) frame z slots =
        fun q ↦ e (slots q) := by
      funext q
      with_unfolding_all
        rfl
    rw [htuple] at ht
    exact ht
  calc
    |iterCov (I := 𝓘(Real, E)) g 2
        (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
          Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g)
        a z (fun q ↦ e (slots q))| =
        |iterCovComp (I := 𝓘(Real, E)) frame
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, E)) g) frame hframe y)
          (frameComp0S (I := 𝓘(Real, E))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g) frame)
          a z slots| := congrArg abs ht'.symm
    _ ≤ B := by simpa only [e, frame, hframe] using hcomp slots


omit [NeZero (Module.finrank Real E)] in
theorem metricDerivNorm_le_of_iterCovComp_le
    (V : TopologicalSpace.Opens E) [T2Space V]
    (G g : SmoothRiemannianMetric 𝓘(Real, E) V) (a : Nat) (z : V)
    {B : Real} (hB : 0 ≤ B)
    (hequiv : ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ g.inner z v v ∧
        g.inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hcomp : ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
      |iterCovComp (I := 𝓘(Real, E)) (M := V)
          (fun i _ ↦ (stdOrthonormalBasis Real E).toBasis i)
          (fun y ↦ Tensor.Coordinates.christoffelSymbolInFrame
            (Geometry.Connection.leviCivitaConnectionOfMetric
              (I := 𝓘(Real, E)) g)
            (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i)
            (constantBasis_isLocalFrameOn V
              (stdOrthonormalBasis Real E).toBasis) y)
          (frameComp0S (I := 𝓘(Real, E))
            (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) G -
              Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) g)
            (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i))
          a z slots| ≤ B) :
    metricDerivNorm (I := 𝓘(Real, E)) a G g g z ≤
      Real.sqrt (2 ^ (2 + a)) *
        (Real.sqrt
          (Fintype.card
            (Fin (2 + a) → Fin (Module.finrank Real E)) : Real) * B) := by
  apply metricDerivNorm_le_of_iterCovComp_le_of_equiv V G g a z (C := 2)
    (by norm_num) hB
  · simpa only [one_div] using hequiv
  · exact hcomp

omit [NeZero (Module.finrank Real E)] [CompleteSpace E] in
theorem metric_iterCovComp_mdifferentiableAt
    (V : TopologicalSpace.Opens E)
    (e : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (B Q : E → (E →L[Real] E →L[Real] Real))
    (hBcd : ContDiffOn Real (∞ : WithTop ℕ∞) B V)
    (hQcd : ContDiffOn Real (∞ : WithTop ℕ∞) Q V)
    (hBco : ∀ z : E, z ∈ V → IsCoercive (B z)) :
    let Gamma := fun z i j m ↦ e.coord m
      (MetricKoszul.raisedKoszulOp (B z) (fderiv Real B z)
        (e i) (e j))
    let base := fun z (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
      (Q z - B z) (e (slots 0)) (e (slots 1))
    ∀ q : Nat, ∀ z : V,
      ∀ slots : Fin (2 + q) → Fin (Module.finrank Real E),
        MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (fun y : E ↦ iterCovComp (I := 𝓘(Real, E))
            (fun i _ ↦ e i) Gamma base q y slots) (z : E) := by
  dsimp only
  let : NormedAddCommGroup (E →L[Real] E →L[Real] E) :=
    MetricKoszul.sprayVecBilinNormedGroup
  let : NormedSpace Real (E →L[Real] E →L[Real] E) :=
    MetricKoszul.sprayVecBilinNormedSpace
  let raised : E → E →L[Real] E →L[Real] E := fun z =>
    MetricKoszul.raisedKoszulOp (B z) (fderiv Real B z)
  have hraised : ContDiffOn Real (∞ : WithTop ℕ∞) raised V := by
    have hraw := MetricKoszul.raisedOp_smooth V.2 hBcd hBco
    with_unfolding_all
      exact hraw
  have hchr : ∀ d i j : Fin (Module.finrank Real E),
      ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) ∞
        (fun z => e.coord j (raised z (e d) (e i))) V := by
    intro d i j
    rw [contMDiffOn_iff_contDiffOn]
    exact (e.coord j).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hraised.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hbase : ∀ slots : Fin 2 → Fin (Module.finrank Real E),
      ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) ∞
        (fun z => (Q z - B z) (e (slots 0)) (e (slots 1))) V := by
    intro slots
    rw [contMDiffOn_iff_contDiffOn]
    exact ((hQcd.sub hBcd).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hframe : ∀ d : Fin (Module.finrank Real E),
      ContMDiffOn 𝓘(Real, E) (𝓘(Real, E).prod 𝓘(Real, E)) ∞
        (fun (y : E) => TotalSpace.mk' E (E := TangentSpace 𝓘(Real, E)) y
          (show TangentSpace 𝓘(Real, E) y from e d)) V := by
    intro d
    simpa only [constantModelVectorFieldSection] using
      (constantModelVectorFieldSection (E := E) (e d)).contMDiff_toFun.contMDiffOn
  intro q z slots
  exact DifferentialGeometry.PDE.RicciFlow.iterCovComp_mdiffAt V.2
    (fun i (_ : E) ↦ e i)
    (fun z i j m => e.coord m (raised z (e i) (e j)))
    (fun z s => (Q z - B z) (e (s 0)) (e (s 1)))
    hframe hchr hbase z.2 q slots

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/CovariantDerivative/EuclideanComponents.lean ======
