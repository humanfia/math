-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/WindowPrecompactness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/Bounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/SourceDomain.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/MetricExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import Submission.DG.Geometry.Metric.Convergence.Metric.Compactness
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Shi.Restriction
import Submission.DG.Geometry.Metric.Convergence.Window.AllOrders
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Metric.Construction.BumpExtension
import Submission.DG.Geometry.Metric.Coordinates.ChartGram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/WindowPrecompactness.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem evolutionNorm_bound_of_ricBound
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hN : 1 ≤ N)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax) (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (CN : Real) (hCN0 : 0 ≤ CN)
    (hboundN : MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N CN) :
    ∃ L : Real, 0 ≤ L ∧
      ∀ i : Nat, ∀ x ∈ K, ∀ s : Real, s ∈ Set.Icc β ψ ->
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (N + 2)
          (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x))) ≤ L := by
  obtain ⟨Cpp, Cppp, hpp0, hppp0, hb⟩ := ric_bound_field (I := I) hKc hU hKU
    N hN B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi
  refine ⟨2 * (Cpp * CN + Cppp), by positivity, fun i x hx s hs => ?_⟩
  rw [Tensor0SBundle.sqrt_normSq0S_smul]
  have hsqrt := hb i s hs x hx
  have hmcd := hboundN i s hs x hx
  have habs : |(-2 : Real)| = 2 := by norm_num
  rw [habs]
  calc 2 * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (N + 2)
          (nablaRicReal (I := I) gSeq gRef N i s x))
      ≤ 2 * (Cpp * metricCovDerivNorm (I := I) N (gSeq i s) gRef x + Cppp) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ ≤ 2 * (Cpp * CN + Cppp) := by
        have : Cpp * metricCovDerivNorm (I := I) N (gSeq i s) gRef x ≤ Cpp * CN :=
          mul_le_mul_of_nonneg_left hmcd hpp0
        linarith

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hgLip_orderN_of_solutions
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M} {N : Nat}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hN : 1 ≤ N)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax) (hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
    (Cg : Nat -> Real)
    (hBprev : forall r : Nat, 1 <= r -> r < N ->
      MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
    (CN : Real) (hCN0 : 0 ≤ CN)
    (hboundN : MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N CN)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
    (hS : ∀ i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : ∀ (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : ∀ i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (hswap : ∀ i : Nat, ∀ p : ℕ, p < N →
      ∀ V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _), ∀ x₀ : M,
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I) (D i).carrier (D i).regular
        ({x₀} : Set M)
        (fun r p' => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))
        (fun r p' => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) (S i) r) p) p'
          (fun a : Fin (p + 2) => V a p'))) :
    ∃ L : Real, 0 ≤ L ∧
      ∀ i : Nat, ∀ s : Real, s ∈ Set.Icc β ψ -> ∀ t : Real, t ∈ Set.Icc β ψ ->
        ∀ x : M, x ∈ K ->
          metricDerivNorm (I := I) N (gSeq i s) (gSeq i t) gRef x ≤ L * |s - t| := by
  obtain ⟨L, hL0, hLbound⟩ := evolutionNorm_bound_of_ricBound (I := I) hKc hU hKU hN
    B hequiv Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi CN hCN0 hboundN
  have hev := hevComp_of_solutions (I := I) (β := β) (ψ := ψ)
    (gSeq := gSeq) (gRef := gRef) (N := N) D S hS hmet hreg hswap
  refine ⟨L, hL0, fun i s hs t ht x hx => ?_⟩
  exact timeLipschitz_of_hasDerivAt (I := I) gRef N (gSeq i)
    (fun s' x' => (-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s' x')
    K β ψ L
    (fun x' _hx' s' hs' v => hev i x' s' hs' v)
    (fun x' hx' s' hs' => hLbound i x' hx' s' hs')
    s hs t ht x hx

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/WindowPrecompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/Bounds.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff


noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]

def SolutionTimeDerivativeCommutation
    (gRef : SmoothRiemannianMetric I M)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i)) : Prop :=
  forall i : Nat, forall N p' : Nat, p' < N ->
    forall V : Fin (p' + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _), forall x0 : M,
    FixedBaseExtDerivTimeDerivativeOnRegular (I := I) (D i).carrier (D i).regular
      ({x0} : Set M)
      (fun r y => (covDerivOfField (I := I) gRef (solutionMetricField (I := I) (S i) r) p') y
        (fun a : Fin (p' + 2) => V a y))
      (fun r y => (covDerivOfField (I := I) gRef (solutionEvolutionField (I := I) (S i) r) p') y
        (fun a : Fin (p' + 2) => V a y))

structure SolutionCovariantDerivativeBounds
    (β ψ t0 : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i)) where
  pack : forall K' : Set M, IsCompact K' -> forall N : Nat, 1 <= N ->
    exists U : Set M, IsOpen U /\ K' ⊆ U /\
      exists B : Real -> Real, exists Bmax : Real, exists KShi : Real,
      exists initialC : Nat -> Real, exists timeRadius : Real,
        MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B /\
        1 <= Bmax /\ (forall t, t ∈ Set.Icc β ψ -> B t <= Bmax) /\
        0 <= KShi /\
        (forall s : Nat, s <= N -> forall i : Nat,
          forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ U ->
            Real.sqrt
              (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x (2 + s)
                (ricCovTower (I := I) (gSeq i t) (gSeq i t) s x)) <= KShi) /\
        t0 ∈ Set.Icc β ψ /\
        (forall i : Nat, forall {t : Real}, t ∈ (D i).regular -> (D i).regular ∈ nhds t) /\
        (forall r : Nat, 0 <= initialC r) /\
        (forall r : Nat, 1 <= r -> r <= N -> forall i : Nat, forall x, x ∈ U ->
          metricCovDerivNorm (I := I) r (gSeq i t0) gRef x <= initialC r) /\
        (forall t : Real, t ∈ Set.Icc β ψ -> |t - t0| <= timeRadius)

structure SolutionMetricLipschitzBounds
    (K : Set M) (β ψ : Real) (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i)) where
  pack : forall a : Nat, 1 <= a -> a <= p ->
    exists U : Set M, IsOpen U /\ K ⊆ U /\
      exists B : Real -> Real, exists Bmax : Real, exists Cg : Nat -> Real,
      exists KShi : Real, exists CN : Real,
        MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B /\
        1 <= Bmax /\ (forall t, t ∈ Set.Icc β ψ -> B t <= Bmax) /\
        (forall r : Nat, 1 <= r -> r < a ->
          MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r)) /\
        0 <= KShi /\
        (forall s : Nat, s <= a -> forall i : Nat,
          forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ U ->
            Real.sqrt
              (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x (2 + s)
                (ricCovTower (I := I) (gSeq i t) (gSeq i t) s x)) <= KShi) /\
        0 <= CN /\
        MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef a CN

structure SolutionZeroOrderMetricBounds
    (K : Set M) (beta psiT : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) where
  U0 : Set M
  subset_domain : K ⊆ U0
  B0 : Real -> Real
  uniform_equivalence : MetricUniformEquivalentOnWindow (I := I) U0 beta psiT gRef gSeq B0
  Bmax0 : Real
  one_le_equivalenceBound : 1 <= Bmax0
  equivalence_le_bound : forall t, t ∈ Set.Icc beta psiT -> B0 t <= Bmax0
  KShi0 : Real
  curvatureBound_nonneg : 0 <= KShi0
  ricci_bound : forall i : Nat, forall t : Real, t ∈ Set.Icc beta psiT -> forall x : M,
    x ∈ U0 ->
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x 2
          (ricCovTower (I := I) (gSeq i t) (gSeq i t) 0 x)) <= KShi0

def SolutionSubsequenceMetricLowerBound
    (beta psiT : Real)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) : Prop :=
  forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
    exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v <= (gSeq (rho k) t).inner x v v

inductive SolutionWindowCompactness : Type _ where
  | mk
      (K : Set M) (hK : IsCompact K)
      (beta psiT t0 : Real) (hbeta : beta <= psiT) (p : Nat)
      (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
      (gRef : SmoothRiemannianMetric I M)
      (D : Nat -> RealTimeInterval)
      (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
      (hS : forall i : Nat, IsSolutionOn (I := I) (S i))
      (hmet : forall (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
      (hreg : forall i : Nat, Set.Icc beta psiT ⊆ (D i).regular)
      (H0 : SolutionZeroOrderMetricBounds (I := I) K beta psiT gSeq gRef)
      (hswap : SolutionTimeDerivativeCommutation (I := I) gRef D S)
      (Hcov : SolutionCovariantDerivativeBounds (I := I) beta psiT t0 gSeq gRef D S)
      (Hlip : SolutionMetricLipschitzBounds (I := I) K beta psiT p gSeq gRef D S)
      (hlow : SolutionSubsequenceMetricLowerBound (I := I) beta psiT gSeq gRef)

def HasMetricWindowSubsequence : Prop :=
  ∃ (K : Set M) (beta psiT : Real) (p : Nat)
      (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
      (gRef : SmoothRiemannianMetric I M),
    Nonempty
      (MetricWindowSubsequence (E := E) (H := H) (I := I) (M := M)
        K beta psiT p gSeq gRef)

omit [Module.Finite ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private lemma metricTensorField_eq_metricTensor0S
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.metricTensorField (I := I) g x =
      metricTensor0S (I := I) g x := by
  ext v
  rw [Tensor0SBundle.metricTensorField_apply, metricTensor0S_apply]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem exists_uniform_zero_order_metric_covariant_derivative_bound
    [Module.Finite ℝ E]
    {K : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 <= Bmax)
    (hBmax : forall t, t ∈ Set.Icc β ψ -> B t <= Bmax) :
    exists C : Real, forall i : Nat, forall t, t ∈ Set.Icc β ψ -> forall z, z ∈ K ->
      metricCovDerivNorm (I := I) 0 (gSeq i t) gRef z <= C := by
  classical
  let n : Real := Fintype.card (Fin (Module.finrank Real E))
  refine ⟨Real.sqrt (Bmax ^ 2) * Real.sqrt n, fun i t ht z hz => ?_⟩
  have hEqBt := hequiv i t ht
  have hEqMax : MetricUniformEquivalentOn (I := I) K gRef (gSeq i t) Bmax :=
    metricUniformEquivalentOn_of_le (I := I) hEqBt (hBmax t ht)
  have hsymm := metricUniformEquivalentOn_symm (I := I) hEqMax
  have hcomp := sqrt_normSq0S_le_of_metric_equiv
    (I := I) (g := gSeq i t) (h := gRef) z 2 hBmax1
    (fun v => (hsymm.2 z hz v)) (metricTensor0S (I := I) (gSeq i t) z)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) (gSeq i t) z
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) (gSeq i t) z basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I z)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) (gSeq i t) basis hON
    intro a b
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' a b
  have hself :
      Tensor0SBundle.normSq0S (I := I) (gSeq i t) z 2
          (metricTensor0S (I := I) (gSeq i t) z) = n := by
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) (gSeq i t) basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I z)))) hinv
    have hfr : Module.finrank Real (TangentSpace I z) = Module.finrank Real E := rfl
    rw [Fintype.card_fin, hfr] at hcard
    simpa only [n, Fintype.card_fin] using hcard
  have hcov :
      metricCovDerivNorm (I := I) 0 (gSeq i t) gRef z =
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z 2
          (metricTensor0S (I := I) (gSeq i t) z)) := by
    simp only [metricCovDerivNorm, metricCovDeriv_eq_covDerivOfField]
    change Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z 2
        (Tensor0SBundle.metricTensorField (I := I) (gSeq i t) z)) =
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z 2
        (metricTensor0S (I := I) (gSeq i t) z))
    rw [metricTensorField_eq_metricTensor0S]
  rw [hcov]
  exact le_trans hcomp (by rw [hself])

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem exists_uniform_metric_covariant_derivative_bound_for_solution_subsequence
    [Module.Finite ℝ E]
    {β ψ t0 : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    {D : Nat -> RealTimeInterval}
    {S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i)}
    (hS : forall i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : forall (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : forall i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (H : SolutionCovariantDerivativeBounds (I := I) β ψ t0 gSeq gRef D S) :
    forall rho : Nat -> Nat, forall t, t ∈ Set.Icc β ψ ->
      forall q : Nat, forall K' : Set M, IsCompact K' -> exists C : Real,
        forall k : Nat, forall z, z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeq (rho k) t) gRef z <= C := by
  intro rho t ht q K' hK'
  rcases q with _ | q
  · obtain ⟨U, hU, hK'U, B, Bmax, KShi, initialC, timeRadius, hequiv,
      hBmax1, hBmax, _hKShi0, _hShi, _ht0, _hDreg, _hinitC0, _hinit, _htime⟩ :=
      H.pack K' hK' 1 (by norm_num)
    obtain ⟨C, hC⟩ := exists_uniform_zero_order_metric_covariant_derivative_bound (I := I) B
      (metricUniformEquivalentOnWindow_mono (I := I) hK'U hequiv) Bmax hBmax1 hBmax
    exact ⟨C, fun k z hz => hC (rho k) t ht z hz⟩
  · have hq : 1 <= q.succ := Nat.succ_pos q
    obtain ⟨U, hU, hK'U, B, Bmax, KShi, initialC, timeRadius, hequiv,
      hBmax1, hBmax, hKShi0, hShi, ht0, hDreg, hinitC0, hinit, htime⟩ :=
      H.pack K' hK' q.succ hq
    have horders := covOrderBound_of_solution (I := I) hK' hU hK'U q.succ
      D S hS hmet hreg B hequiv Bmax hBmax1 hBmax KShi hKShi0 hShi ht0
      hDreg initialC hinitC0 hinit timeRadius htime
    obtain ⟨C, hC⟩ := horders q.succ hq le_rfl
    exact ⟨C, fun k z hz => hC (rho k) t ht z hz⟩

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem hgLip0Solution
    [Module.Finite ℝ E]
    {K U : Set M} {β ψ : Real}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKU : K ⊆ U)
    (B : Real -> Real)
    (hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
    (Bmax : Real) (hBmax1 : 1 <= Bmax)
    (hBmax : forall t, t ∈ Set.Icc β ψ -> B t <= Bmax)
    (KShi : Real) (hKShi0 : 0 <= KShi)
    (hShi : forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ U ->
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) (gSeq i t) x 2
          (ricCovTower (I := I) (gSeq i t) (gSeq i t) 0 x)) <= KShi)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
    (hS : forall i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : forall (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : forall i : Nat, Set.Icc β ψ ⊆ (D i).regular) :
    exists L : Real, 0 <= L /\
      forall i : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
        forall x, x ∈ K ->
          metricDerivNorm (I := I) 0 (gSeq i s) (gSeq i t) gRef x <= L * |s - t| := by
  classical
  have hev := hevComp_of_solutions (I := I) (β := β) (ψ := ψ)
    (gSeq := gSeq) (gRef := gRef) (N := 0) D S hS hmet hreg
    (fun i p hp => False.elim (Nat.not_lt_zero p hp))
  refine ⟨2 * (Real.sqrt (Bmax ^ 2) * KShi), by positivity, fun i s hs t ht x hx => ?_⟩
  exact timeLipschitz_of_hasDerivAt (I := I) gRef 0 (gSeq i)
    (fun r x => (-2 : Real) • nablaRicReal (I := I) gSeq gRef 0 i r x)
    K β ψ (2 * (Real.sqrt (Bmax ^ 2) * KShi))
    (fun x _hx r hr v => hev i x r hr v)
    (fun x hx r hr => by
      rw [Tensor0SBundle.sqrt_normSq0S_smul]
      have habs : |(-2 : Real)| = 2 := by norm_num
      rw [habs]
      have hEqBt := hequiv i r hr
      have hEqMax : MetricUniformEquivalentOn (I := I) U gRef (gSeq i r) Bmax :=
        metricUniformEquivalentOn_of_le (I := I) hEqBt (hBmax r hr)
      have hsymm := metricUniformEquivalentOn_symm (I := I) hEqMax
      have hcomp := sqrt_normSq0S_le_of_metric_equiv
        (I := I) (g := gSeq i r) (h := gRef) x 2 hBmax1
        (fun v => (hsymm.2 x (hKU hx) v))
        (ricCovTower (I := I) (gSeq i r) (gSeq i r) 0 x)
      have hnabla :
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (0 + 2)
            (nablaRicReal (I := I) gSeq gRef 0 i r x)) <=
          Real.sqrt (Bmax ^ 2) *
            Real.sqrt (Tensor0SBundle.normSq0S (I := I) (gSeq i r) x 2
              (ricCovTower (I := I) (gSeq i r) (gSeq i r) 0 x)) := by
        rw [nablaRicReal_normSq]
        change Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x 2
            (ricCovTower (I := I) (gSeq i r) (gSeq i r) 0 x)) ≤ _
        exact hcomp
      have hshi := hShi i r hr x (hKU hx)
      calc
        2 * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (0 + 2)
            (nablaRicReal (I := I) gSeq gRef 0 i r x))
            <= 2 * (Real.sqrt (Bmax ^ 2) *
              Real.sqrt (Tensor0SBundle.normSq0S (I := I) (gSeq i r) x 2
                (ricCovTower (I := I) (gSeq i r) (gSeq i r) 0 x))) := by
              exact mul_le_mul_of_nonneg_left hnabla (by norm_num)
        _ <= 2 * (Real.sqrt (Bmax ^ 2) * KShi) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hshi (Real.sqrt_nonneg _)) (by norm_num))
    s hs t ht x hx

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hgLipFinSolution
    [Module.Finite ℝ E]
    {K : Set M} {β ψ : Real} {p : Nat}
    {gSeq : Nat -> Real -> SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    {D : Nat -> RealTimeInterval}
    {S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i)}
    (hK : IsCompact K)
    (hS : forall i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : forall (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : forall i : Nat, Set.Icc β ψ ⊆ (D i).regular)
    (hswap : SolutionTimeDerivativeCommutation (I := I) gRef D S)
    (h0 : exists L0 : Real, 0 <= L0 /\
      forall i : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
        forall x, x ∈ K ->
          metricDerivNorm (I := I) 0 (gSeq i s) (gSeq i t) gRef x <= L0 * |s - t|)
    (H : SolutionMetricLipschitzBounds (I := I) K β ψ p gSeq gRef D S) :
    exists L : Real, 0 <= L /\
      forall i : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
        forall a : Nat, a <= p -> forall x, x ∈ K ->
          metricDerivNorm (I := I) a (gSeq i s) (gSeq i t) gRef x <= L * |s - t| := by
  classical
  obtain ⟨L0, hL00, hLip0⟩ := h0
  have hLipPos : forall a : Nat, 1 <= a -> a <= p ->
      exists L : Real, 0 <= L /\
        forall i : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
          forall x, x ∈ K ->
            metricDerivNorm (I := I) a (gSeq i s) (gSeq i t) gRef x <= L * |s - t| := by
    intro a ha1 hap
    obtain ⟨U, hU, hKU, B, Bmax, Cg, KShi, CN, hequiv,
      hBmax1, hBmax, hBprev, hKShi0, hShi, hCN0, hboundN⟩ :=
      H.pack a ha1 hap
    exact hgLip_orderN_of_solutions (I := I) hK hU hKU ha1 B hequiv
      Bmax hBmax1 hBmax Cg hBprev KShi hKShi0 hShi CN hCN0 hboundN
      D S hS hmet hreg (fun i p' hp => hswap i a p' hp)
  let Lof : Nat -> Real := fun a =>
    if hzero : a = 0 then L0
    else if hle : a <= p then Classical.choose (hLipPos a (Nat.pos_of_ne_zero hzero) hle)
    else 0
  let L : Real := (Finset.range (p + 1)).sup' (by refine ⟨0, ?_⟩; simp) Lof
  have hL0le : L0 <= L := by
    have hmem : 0 ∈ Finset.range (p + 1) := by simp
    have hsup := Finset.le_sup' Lof hmem
    simpa [L, Lof] using hsup
  have hL_nonneg : 0 <= L := le_trans hL00 hL0le
  refine ⟨L, hL_nonneg, fun i s hs t ht a ha x hx => ?_⟩
  have habs_nonneg : 0 <= |s - t| := abs_nonneg _
  by_cases hzero : a = 0
  · subst a
    exact le_trans (hLip0 i s hs t ht x hx)
      (mul_le_mul_of_nonneg_right hL0le habs_nonneg)
  · have ha1 : 1 <= a := Nat.pos_of_ne_zero hzero
    have hspec := Classical.choose_spec (hLipPos a ha1 ha)
    have hmem : a ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
    have hLofle : Lof a <= L := by
      exact Finset.le_sup' Lof hmem
    have hchosen :
        Classical.choose (hLipPos a ha1 ha) <= L := by
      have hLof : Lof a = Classical.choose (hLipPos a ha1 ha) := by
        simp [Lof, hzero, ha]
      simpa [hLof] using hLofle
    exact le_trans (hspec.2 i s hs t ht x hx)
      (mul_le_mul_of_nonneg_right hchosen habs_nonneg)

theorem denseIccSeq {beta psiT : Real} (hbeta : beta <= psiT) :
    exists e : Nat -> Real,
      (forall n : Nat, e n ∈ Set.Icc beta psiT) /\
      forall t, t ∈ Set.Icc beta psiT -> forall delta : Real, 0 < delta ->
        exists n : Nat, |t - e n| < delta := by
  classical
  let X := {t : Real // t ∈ Set.Icc beta psiT}
  have hneX : Nonempty X := ⟨⟨beta, by exact ⟨le_rfl, hbeta⟩⟩⟩
  let eX : Nat -> X := TopologicalSpace.denseSeq X
  have hdenseX : DenseRange eX := TopologicalSpace.denseRange_denseSeq X
  refine ⟨fun n => (eX n).1, ?_, ?_⟩
  · intro n
    exact (eX n).2
  · intro t ht delta hdelta
    let tx : X := ⟨t, ht⟩
    obtain ⟨n, hn⟩ := hdenseX.exists_dist_lt tx hdelta
    refine ⟨n, ?_⟩
    simpa [tx, eX, X, Subtype.dist_eq, Real.dist_eq] using hn

omit [Module.Finite ℝ E] in
theorem metricWindowSubsequence_of_solution
    [Module.Finite ℝ E]
    (hne : Nonempty M)
    (K : Set M) (hK : IsCompact K) (beta psiT t0 : Real) (hbeta : beta <= psiT)
    (p : Nat)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M)
    (D : Nat -> RealTimeInterval)
    (S : (i : Nat) -> SolutionOn (I := I) (M := M) (D i))
    (hS : forall i : Nat, IsSolutionOn (I := I) (S i))
    (hmet : forall (i : Nat) (r : Real), (S i).family.metric r = gSeq i r)
    (hreg : forall i : Nat, Set.Icc beta psiT ⊆ (D i).regular)
    (H0 : SolutionZeroOrderMetricBounds (I := I) K beta psiT gSeq gRef)
    (hswap : SolutionTimeDerivativeCommutation (I := I) gRef D S)
    (Hcov : SolutionCovariantDerivativeBounds (I := I) beta psiT t0 gSeq gRef D S)
    (Hlip : SolutionMetricLipschitzBounds (I := I) K beta psiT p gSeq gRef D S)
    (hlow : SolutionSubsequenceMetricLowerBound (I := I) beta psiT gSeq gRef) :
    MetricWindowSubsequence (E := E) (H := H) (I := I) (M := M) K beta psiT p gSeq gRef := by
  classical
  obtain ⟨e, he, hdense⟩ := denseIccSeq hbeta
  have h0 := hgLip0Solution (I := I) H0.subset_domain H0.B0 H0.uniform_equivalence H0.Bmax0 H0.one_le_equivalenceBound
    H0.equivalence_le_bound H0.KShi0 H0.curvatureBound_nonneg H0.ricci_bound D S hS hmet hreg
  obtain ⟨L, hL, hgLip⟩ :=
    hgLipFinSolution (I := I) hK hS hmet hreg hswap h0 Hlip
  have hlow' :
      forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc beta psiT ->
        exists c : Real, 0 < c /\ forall (k : Nat) (x : M) (v : TangentSpace I x),
          c * gRef.inner x v v <= (gSeq (rho k) t).inner x v v := by
    simpa [SolutionSubsequenceMetricLowerBound] using hlow
  exact metricWindowSubsequence_of_bounds (E := E) (H := H) (I := I) (M := M)
    hne K hK beta psiT p gSeq gRef e he hdense
    L hL hgLip
    (fun rho _hrho =>
      exists_uniform_metric_covariant_derivative_bound_for_solution_subsequence
        (I := I) hS hmet hreg Hcov rho)
    hlow'

theorem hasMetricWindowSubsequence_of_solution (hne : Nonempty M)
    (W : SolutionWindowCompactness (I := I) (M := M)) :
    HasMetricWindowSubsequence (E := E) (H := H) (I := I) (M := M) := by
  classical
  cases W with
  | mk K hK beta psiT t0 hbeta p gSeq gRef D S hS hmet hreg H0 hswap Hcov Hlip hlow =>
      exact ⟨K, beta, psiT, p, gSeq, gRef,
        ⟨metricWindowSubsequence_of_solution (I := I) hne K hK beta psiT t0 hbeta p gSeq gRef
          D S hS hmet hreg H0 hswap Hcov Hlip hlow⟩⟩

end

end CheegerGromovCompactness
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Metric/Solution/Bounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/SourceDomain.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.PDE.RicciFlow (SolutionOn IsSolutionOn)

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

noncomputable def sourceFlowOf
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k))
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      SolutionOn (I := I) (M := (X.term (subseq k)).M) D) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
      sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k)
      infer_instance
    SolutionOn (I := I) (M := SourceDomain (I := I) Φ k) D := by
  letI : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  letI : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  letI : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  letI : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k hσsource
  letI : SigmaCompactSpace ↥(targetOpen (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  letI : T2Space ↥(targetOpen (I := I) Φ k) := targetDomT2 (I := I) Φ k
  letI : IsManifold I 1 ↥(targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(targetOpen (I := I) Φ k)
    infer_instance
  letI : TopologicalSpace (TargetDomain (I := I) Φ k) := targetDomTop (I := I) Φ k
  letI : ChartedSpace H (TargetDomain (I := I) Φ k) := targetDomCharted (I := I) Φ k
  letI : IsManifold I ∞ (TargetDomain (I := I) Φ k) := targetDomSmooth (I := I) Φ k
  letI : IsManifold I 1 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (TargetDomain (I := I) Φ k)
    infer_instance
  letI : SigmaCompactSpace (TargetDomain (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  letI : T2Space (TargetDomain (I := I) Φ k) := targetDomT2 (I := I) Φ k
  exact
    DifferentialGeometry.PDE.RicciFlow.solutionOnPullback (I := I)
      (solutionOnRestrictOpen (I := I) S (targetOpen (I := I) Φ k))
      (sourceTargetDiff (I := I) Φ k)

noncomputable def sourceFlow
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k)) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
      sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k)
      infer_instance
    SolutionOn (I := I) (M := SourceDomain (I := I) Φ k) X.D := by
  letI : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  letI : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  letI : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  letI : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  letI : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  letI : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k hσsource
  letI : SigmaCompactSpace ↥(targetOpen (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  letI : T2Space ↥(targetOpen (I := I) Φ k) := targetDomT2 (I := I) Φ k
  letI : IsManifold I 1 ↥(targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(targetOpen (I := I) Φ k)
    infer_instance
  letI : TopologicalSpace (TargetDomain (I := I) Φ k) := targetDomTop (I := I) Φ k
  letI : ChartedSpace H (TargetDomain (I := I) Φ k) := targetDomCharted (I := I) Φ k
  letI : IsManifold I ∞ (TargetDomain (I := I) Φ k) := targetDomSmooth (I := I) Φ k
  letI : IsManifold I 1 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (TargetDomain (I := I) Φ k)
    infer_instance
  letI : SigmaCompactSpace (TargetDomain (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  letI : T2Space (TargetDomain (I := I) Φ k) := targetDomT2 (I := I) Φ k
  exact
    DifferentialGeometry.PDE.RicciFlow.solutionOnPullback (I := I)
      (solutionOnRestrictOpen (I := I) (X.term (subseq k)).S (targetOpen (I := I) Φ k))
      (sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] in
theorem isSolutionOn_sourceFlowOf
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k))
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      SolutionOn (I := I) (M := (X.term (subseq k)).M) D)
    (hS :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M :=
        (X.term (subseq k)).charted
      letI : T2Space (X.term (subseq k)).M :=
        (X.term (subseq k)).t2
      letI : IsManifold I ∞ (X.term (subseq k)).M :=
        (X.term (subseq k)).smooth
      letI : SigmaCompactSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).sigmaCompact
      IsSolutionOn (I := I) S) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
      sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k)
      infer_instance
    IsSolutionOn (I := I) (sourceFlowOf (I := I) Φ k hσsource hσtarget S) := by
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k hσsource
  let : SigmaCompactSpace ↥(targetOpen (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  let : T2Space ↥(targetOpen (I := I) Φ k) := targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (TargetDomain (I := I) Φ k) := targetDomTop (I := I) Φ k
  let : ChartedSpace H (TargetDomain (I := I) Φ k) := targetDomCharted (I := I) Φ k
  let : T2Space (TargetDomain (I := I) Φ k) := targetDomT2 (I := I) Φ k
  let : IsManifold I ∞ (TargetDomain (I := I) Φ k) := targetDomSmooth (I := I) Φ k
  let : IsManifold I 1 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (TargetDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (TargetDomain (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  exact
    DifferentialGeometry.PDE.RicciFlow.isSolutionOn_pullback (I := I)
      (solutionOnRestrictOpen (I := I) S (targetOpen (I := I) Φ k))
      (isSolutionOn_restrictOpen (I := I) S hS (targetOpen (I := I) Φ k))
      (sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] in
theorem isSolutionOn_sourceFlow
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k)) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
      sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k)
      infer_instance
    IsSolutionOn (I := I) (sourceFlow (I := I) Φ k hσsource hσtarget) := by
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : T2Space (X.term (subseq k)).M := (X.term (subseq k)).t2
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I 1 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (X.term (subseq k)).M :=
    IsManifold.of_le (I := I) (M := (X.term (subseq k)).M) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k hσsource
  let : SigmaCompactSpace ↥(targetOpen (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  let : T2Space ↥(targetOpen (I := I) Φ k) := targetDomT2 (I := I) Φ k
  let : IsManifold I 1 ↥(targetOpen (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := ↥(targetOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(targetOpen (I := I) Φ k) := by
    change IsManifold I ∞ ↥(targetOpen (I := I) Φ k)
    infer_instance
  let : TopologicalSpace (TargetDomain (I := I) Φ k) := targetDomTop (I := I) Φ k
  let : ChartedSpace H (TargetDomain (I := I) Φ k) := targetDomCharted (I := I) Φ k
  let : T2Space (TargetDomain (I := I) Φ k) := targetDomT2 (I := I) Φ k
  let : IsManifold I ∞ (TargetDomain (I := I) Φ k) := targetDomSmooth (I := I) Φ k
  let : IsManifold I 1 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 (TargetDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := TargetDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (TargetDomain (I := I) Φ k) := by
    change IsManifold I ∞ (TargetDomain (I := I) Φ k)
    infer_instance
  let : SigmaCompactSpace (TargetDomain (I := I) Φ k) :=
    targetDomSigmaOf (I := I) Φ k hσtarget
  exact
    DifferentialGeometry.PDE.RicciFlow.isSolutionOn_pullback (I := I)
      (solutionOnRestrictOpen (I := I) (X.term (subseq k)).S (targetOpen (I := I) Φ k))
      (isSolutionOn_restrictOpen (I := I) (X.term (subseq k)).S
        (X.term (subseq k)).isSolution (targetOpen (I := I) Φ k))
      (sourceTargetDiff (I := I) Φ k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem sourceFlow_metric_eq
    {X : PointedFlowSeq (I := I)}
    {P : PointedRiemannianManifold (I := I)}
    {subseq : Nat -> Nat}
    (Φ : PointedCGHMaps (I := I) X P subseq) (k : Nat)
    (hσsource : letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k))
    (hσtarget :
      letI : TopologicalSpace (X.term (subseq k)).M :=
        (X.term (subseq k)).topology
      IsSigmaCompact (Φ.target k))
    (referenceMetric :
      letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
      letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
      letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
      Real -> SmoothRiemannianMetric I (SourceDomain (I := I) Φ k))
    (gInf : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      Real -> SmoothRiemannianMetric I P.M)
    (t : Real) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
      sourceDomSigmaOf (I := I) Φ k hσsource
    letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k)
      infer_instance
    (sourceFlow (I := I) Φ k hσsource hσtarget).family.metric t
      = (SourceDomainMetricData.ofRestrictPullback (I := I) hσsource referenceMetric
        gInf).pullbackMetric t := by
  rfl

section RestrictOpenEquiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem metricUniformEquivalentOn_restrictOpen
    (K : Set M) (gRef h : SmoothRiemannianMetric I M) (C : Real)
    (hEq : MetricUniformEquivalentOn (I := I) K gRef h C)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] [T2Space U]
    {V : Set U} (hV : ∀ x ∈ V, (x : M) ∈ K) :
    MetricUniformEquivalentOn (I := I) V
      (gRef.restrictOpen (I := I) U) (h.restrictOpen (I := I) U) C := by
  let _ := (inferInstance : (SigmaCompactSpace ↥U))
  refine ⟨hEq.1, fun x hx v => ?_⟩
  simp only [SmoothRiemannianMetric.restrictOpen_inner]
  exact hEq.2 (x : M) (hV x hx) v

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem metricUniformEquivalentOnWindow_restrictOpen
    (K : Set M) (β ψ : Real) (gRef : SmoothRiemannianMetric I M)
    (gSeq : Nat -> Real -> SmoothRiemannianMetric I M) (B : Real -> Real)
    (hEq : MetricUniformEquivalentOnWindow (I := I) K β ψ gRef gSeq B)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] [T2Space U]
    {V : Set U} (hV : ∀ x ∈ V, (x : M) ∈ K) :
    MetricUniformEquivalentOnWindow (I := I) V β ψ
      (gRef.restrictOpen (I := I) U)
      (fun i t => (gSeq i t).restrictOpen (I := I) U) B := by
  intro i t ht
  exact metricUniformEquivalentOn_restrictOpen (I := I) K gRef (gSeq i t) (B t)
    (hEq i t ht) U hV

end RestrictOpenEquiv

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Solutions/SourceDomain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/MetricExtension.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.PDE.RicciFlow (SolutionOn IsSolutionOn)

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section ConvergenceField

variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat -> Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

def SourceIsSigmaCompact : Prop :=
  forall k : Nat, letI : TopologicalSpace P.M := P.topology; IsSigmaCompact (Φ.source k)

def TargetIsSigmaCompact : Prop :=
  forall k : Nat,
    letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
    IsSigmaCompact (Φ.target k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem SourceIsSigmaCompact.compSubseq (hsrc : SourceIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    SourceIsSigmaCompact (Φ.compSubseq ρ hρ) :=
  fun k => hsrc (ρ k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem TargetIsSigmaCompact.compSubseq (htgt : TargetIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    TargetIsSigmaCompact (Φ.compSubseq ρ hρ) :=
  fun k => htgt (ρ k)

noncomputable def sourceMetric (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ) (k : Nat) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    Real -> SmoothRiemannianMetric I (SourceDomain (I := I) Φ k) :=
  letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) := sourceDomSigmaOf (I := I) Φ k (hsrc k)
  letI : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k); infer_instance
  fun t => (sourceFlow (I := I) Φ k (hsrc k) (htgt k)).family.metric t

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem sourceMetric_compSubseq
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) :
    sourceMetric (I := I) (Φ.compSubseq ρ hρ)
        (SourceIsSigmaCompact.compSubseq (I := I) Φ hsrc ρ hρ)
        (TargetIsSigmaCompact.compSubseq (I := I) Φ htgt ρ hρ) k =
      sourceMetric (I := I) Φ hsrc htgt (ρ k) :=
  rfl

noncomputable def sourceMetricRestriction (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (k : Nat) :
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    SmoothRiemannianMetric I (SourceDomain (I := I) Φ k) :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  let sourceT2 : T2Space ↥(sourceOpen (I := I) Φ k) := by
    change T2Space (SourceDomain (I := I) Φ k)
    exact sourceDomT2 (I := I) Φ k
  @SmoothRiemannianMetric.restrictOpen E inferInstance inferInstance H inferInstance I
    P.M P.topology P.charted P.smooth inferInstance
    R (sourceOpen (I := I) Φ k) sourceT2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem refRes_compSubseq
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) :
    sourceMetricRestriction (I := I) (Φ.compSubseq ρ hρ) R k =
      sourceMetricRestriction (I := I) Φ R (ρ k) :=
  rfl

structure BumpFamily where
  grow : Nat -> Set P.M
  grow_compact : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    IsCompact (grow k)
  grow_subset : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    grow k ⊆ Φ.source k
  grow_cover : forall K : Set P.M,
    letI : TopologicalSpace P.M := P.topology
    IsCompact K -> exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ grow k
  chi : Nat -> P.M -> Real
  chi_smooth : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi k)
  chi01 : forall (k : Nat) (x : P.M), chi k x ∈ Set.Icc (0 : Real) 1
  chi_support : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    tsupport (chi k) ⊆ Φ.source k

  chi_one : forall k : Nat,
    letI : TopologicalSpace P.M := P.topology
    exists W : Set P.M, IsOpen W /\ grow k ⊆ W /\ forall x : P.M, x ∈ W -> chi k x = 1

def BumpFamily.compSubseq (bf : BumpFamily (I := I) Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) :
    BumpFamily (I := I) (Φ.compSubseq ρ hρ) where
  grow k := bf.grow (ρ k)
  grow_compact k := bf.grow_compact (ρ k)
  grow_subset k := bf.grow_subset (ρ k)
  grow_cover K hK := by
    obtain ⟨k0, hk0⟩ := bf.grow_cover K hK
    exact ⟨k0, fun k hk => hk0 (ρ k) (hk.trans (hρ.id_le k))⟩
  chi k := bf.chi (ρ k)
  chi_smooth k := bf.chi_smooth (ρ k)
  chi01 k x := bf.chi01 (ρ k) x
  chi_support k := bf.chi_support (ρ k)
  chi_one k := bf.chi_one (ρ k)

noncomputable def gSeqExt (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (k : Nat) (t : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    SmoothRiemannianMetric I P.M :=
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  letI : T2Space P.M := P.t2
  letI : IsManifold I ∞ P.M := P.smooth
  letI : SigmaCompactSpace P.M := P.sigmaCompact
  letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) := sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceSigma : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (SourceDomain (I := I) Φ k)
    exact sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceT2 : T2Space ↥(sourceOpen (I := I) Φ k) := by
    change T2Space (SourceDomain (I := I) Φ k)
    exact sourceDomT2 (I := I) Φ k
  @SmoothRiemannianMetric.bumpExtendOpen E _ _ _ H _ I P.M _ _ _ R
    (sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ hsrc htgt k t)
    (bf.chi k) (bf.chi_smooth k) (bf.chi01 k) (bf.chi_support k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem gSeqExt_compSubseq
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) (k : Nat) (t : Real) :
    gSeqExt (I := I) (Φ.compSubseq ρ hρ) R
        (BumpFamily.compSubseq (I := I) Φ bf ρ hρ)
        (SourceIsSigmaCompact.compSubseq (I := I) Φ hsrc ρ hρ)
        (TargetIsSigmaCompact.compSubseq (I := I) Φ htgt ρ hρ) k t =
      gSeqExt (I := I) Φ R bf hsrc htgt (ρ k) t :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem nonempty_bumpFamily : Nonempty (BumpFamily (I := I) Φ) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : T2Space P.M := P.t2
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have : LocallyCompactSpace E := inferInstance
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  have : WeaklyLocallyCompactSpace P.M := inferInstance
  have : NormalSpace P.M := inferInstance
  set Kx : CompactExhaustion P.M := CompactExhaustion.choice P.M with hKxdef
  let Pfit : Nat -> Nat -> Prop := fun k j => (Kx j : Set P.M) ⊆ Φ.source k
  let bidx : Nat -> Nat := fun k => Nat.findGreatest (Pfit k) k
  let fits : Nat -> Prop := fun k => (Kx (bidx k) : Set P.M) ⊆ Φ.source k
  let grow : Nat -> Set P.M := fun k => if fits k then (Kx (bidx k) : Set P.M) else ∅
  have hgrow_subset : forall k, grow k ⊆ Φ.source k := by
    intro k
    simp only [grow]
    by_cases h : fits k
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact Set.empty_subset _
  have hgrow_compact : forall k, IsCompact (grow k) := by
    intro k
    simp only [grow]
    by_cases h : fits k
    · rw [ite_eq_left h]; exact Kx.isCompact _
    · rw [ite_eq_right h]; exact isCompact_empty
  have hgrow_cover : forall K : Set P.M, IsCompact K ->
      exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ grow k := by
    intro K hK
    obtain ⟨j0, hj0⟩ := Kx.exists_superset_of_isCompact hK
    obtain ⟨m0, hm0⟩ := Φ.source_subset (K := (Kx j0 : Set P.M)) (Kx.isCompact j0)
    refine ⟨max j0 m0, fun k hk => ?_⟩
    have hj0k : j0 <= k := le_trans (le_max_left j0 m0) hk
    have hm0k : m0 <= k := le_trans (le_max_right j0 m0) hk
    have hPj0 : Pfit k j0 := hm0 k hm0k
    have hle : j0 <= bidx k := Nat.le_findGreatest hj0k hPj0
    have hPbidx : Pfit k (bidx k) := Nat.findGreatest_spec hj0k hPj0
    have hfitsk : fits k := hPbidx
    have hsub : (Kx j0 : Set P.M) ⊆ grow k := by
      simp only [grow]; rw [ite_eq_left hfitsk]; exact Kx.subset hle
    exact hj0.trans hsub
  have hchoice : forall k : Nat, exists f : P.M -> Real,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f /\ (forall x : P.M, f x ∈ Set.Icc (0 : Real) 1) /\
        tsupport f ⊆ Φ.source k /\
        (exists W : Set P.M, IsOpen W /\ grow k ⊆ W /\ forall x : P.M, x ∈ W -> f x = 1) := by
    intro k
    have hgc : IsClosed (grow k) := (hgrow_compact k).isClosed
    obtain ⟨V, hVopen, hgV, hVcl⟩ :=
      normal_exists_closure_subset hgc (Φ.source_open k) (hgrow_subset k)
    obtain ⟨f, hf1, hfsupp, hf01⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := I) (M := P.M) (n := (⊤ : ℕ∞))
        hgc (s := grow k) (t := V)
        (hgV.trans hVopen.interior_eq.ge)
    refine ⟨fun x => f x, f.contMDiff, hf01, ?_, ?_⟩
    · have hsupp : Function.support (fun x => f x) ⊆ V := by
        intro x hx
        by_contra hxV
        exact hx (hfsupp x hxV)
      calc tsupport (fun x => f x) ⊆ closure V := closure_mono hsupp
        _ ⊆ Φ.source k := hVcl
    · have hev : {x : P.M | f x = 1} ∈ nhdsSet (grow k) :=
        hf1.mono fun x hx => by simpa using hx
      obtain ⟨W, hWopen, hgrowW, hWsub⟩ := mem_nhdsSet_iff_exists.mp hev
      exact ⟨W, hWopen, hgrowW, fun x hx => hWsub hx⟩
  choose chi hchi_smooth hchi01 hchi_support hchi_one using hchoice
  exact ⟨{
    grow := grow
    grow_compact := hgrow_compact
    grow_subset := hgrow_subset
    grow_cover := hgrow_cover
    chi := chi
    chi_smooth := hchi_smooth
    chi01 := hchi01
    chi_support := hchi_support
    chi_one := hchi_one }⟩

section Eval

variable (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
  (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_inner_of_mem (k : Nat) (t : Real)
    (x : P.M) (hx : letI : TopologicalSpace P.M := P.topology; x ∈ Φ.source k)
    (v w : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; TangentSpace I x) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    (gSeqExt (I := I) Φ R bf hsrc htgt k t).inner x v w =
      bf.chi k x • (sourceMetric (I := I) Φ hsrc htgt k t).inner ⟨x, hx⟩ v w
        + (1 - bf.chi k x) • R.inner x v w := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) := sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let sourceSigma : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (SourceDomain (I := I) Φ k); exact sourceDomSigmaOf (I := I) Φ k
      (hsrc k)
  let sourceT2 : T2Space ↥(sourceOpen (I := I) Φ k) := by
    change T2Space (SourceDomain (I := I) Φ k); exact sourceDomT2 (I := I) Φ k
  exact @bumpExtendOpen_inner_of_mem E _ _ _ H _ I P.M _ _ _ R
    (sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ hsrc htgt k t) (bf.chi k) (bf.chi_smooth k) (bf.chi01 k)
    (bf.chi_support k) x hx v w

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_inner_of_notMem (k : Nat) (t : Real)
    (x : P.M) (hx : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      x ∉ tsupport (bf.chi k))
    (v w : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; TangentSpace I x) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    (gSeqExt (I := I) Φ R bf hsrc htgt k t).inner x v w = R.inner x v w := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let sourceSigma : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) := by
    change SigmaCompactSpace (SourceDomain (I := I) Φ k); exact sourceDomSigmaOf (I := I) Φ k
      (hsrc k)
  let sourceT2 : T2Space ↥(sourceOpen (I := I) Φ k) := by
    change T2Space (SourceDomain (I := I) Φ k); exact sourceDomT2 (I := I) Φ k
  exact @bumpExtendOpen_inner_of_notMem_tsupport E _ _ _ H _ I P.M _ _ _ R
    (sourceOpen (I := I) Φ k) sourceSigma sourceT2
    (sourceMetric (I := I) Φ hsrc htgt k t) (bf.chi k) (bf.chi_smooth k) (bf.chi01 k)
    (bf.chi_support k) x hx v w

omit [NeZero (Module.finrank ℝ E)] in
theorem gSeqExt_gram_cont (k : Nat) (x₀ : P.M)
    (i j : Fin (Module.finrank ℝ E)) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          (gSeqExt (I := I) Φ R bf hsrc htgt k p.1) x₀ p.2 i j)
      (X.D.carrier ×ˢ
        (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
  let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
  let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
  let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
  let : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
    sourceDomSigmaOf (I := I) Φ k (hsrc k)
  let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
    IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k)
      (n := (∞ : WithTop ℕ∞)) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
    change IsManifold I ∞ (SourceDomain (I := I) Φ k)
    infer_instance
  let baseSet :=
    (trivializationAt E (TangentSpace I) x₀).baseSet
  let s : Set (ℝ × P.M) := X.D.carrier ×ˢ baseSet
  let sU : Set (ℝ × P.M) := X.D.carrier ×ˢ (baseSet ∩ Φ.source k)
  let b : ↥sU → SourceDomain (I := I) Φ k :=
    fun q => ⟨q.1.2, q.2.2.2⟩
  have hb₀ : Continuous (fun q : ↥sU => q.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hb : Continuous b := by
    exact hb₀.subtype_mk _
  have chartVec_sub_at
      (a : Fin (Module.finrank ℝ E)) {x : P.M}
      (hxb : x ∈ baseSet) (hxU : x ∈ Φ.source k) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun z : SourceDomain (I := I) Φ k =>
          TotalSpace.mk' E
            (E := fun z : SourceDomain (I := I) Φ k => TangentSpace I z) z
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ a (z : P.M)))
        ⟨x, hxU⟩ := by
    have hf' :
        (mfderiv I I
          (Subtype.val : SourceDomain (I := I) Φ k → P.M) ⟨x, hxU⟩).IsInvertible := by
      have hmf :
          mfderiv I I
              (Subtype.val : SourceDomain (I := I) Φ k → P.M) ⟨x, hxU⟩ =
            ContinuousLinearMap.id ℝ E := by
        simpa only using
          mfderiv_subtype_val (I := I) (sourceOpen (I := I) Φ k) ⟨x, hxU⟩
      rw [hmf]
      change (ContinuousLinearMap.id ℝ E).IsInvertible
      exact ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl ℝ E)
    have hpull :
        ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
          (T% (VectorField.mpullback I I
            (Subtype.val : SourceDomain (I := I) Φ k → P.M)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ a)))
          (⟨x, hxU⟩ : SourceDomain (I := I) Φ k) :=
      ContMDiffAt.mpullback_vectorField_preimage
        (I := I) (I' := I)
        (f := (Subtype.val : SourceDomain (I := I) Φ k → P.M))
        (V := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ a)
        (x₀ := ⟨x, hxU⟩) (m := ∞) (n := ∞)
        ((DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x₀ a).contMDiffAt
          ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hxb))
        (contMDiff_subtype_val (I := I)
          (U := sourceOpen (I := I) Φ k)).contMDiffAt
        hf' (by simp)
    refine hpull.congr_of_eventuallyEq ?_
    filter_upwards with z
    change TotalSpace.mk' E
        (E := fun z : SourceDomain (I := I) Φ k => TangentSpace I z) z _ =
      TotalSpace.mk' E
        (E := fun z : SourceDomain (I := I) Φ k => TangentSpace I z) z _
    congr 1
    have hfz :
        (mfderiv I I
          (Subtype.val : SourceDomain (I := I) Φ k → P.M) z).IsInvertible := by
      have hmf :
          mfderiv I I
              (Subtype.val : SourceDomain (I := I) Φ k → P.M) z =
            ContinuousLinearMap.id ℝ E := by
        simpa only using
          mfderiv_subtype_val (I := I) (sourceOpen (I := I) Φ k) z
      rw [hmf]
      change (ContinuousLinearMap.id ℝ E).IsInvertible
      exact ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.refl ℝ E)
    rw [VectorField.mpullback_apply]
    refine ((ContinuousLinearMap.IsInvertible.inverse_apply_eq hfz).mpr ?_).symm
    simpa only using
      (mfderiv_subtype_val_apply (I := I) (sourceOpen (I := I) Φ k) z
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ a (z : P.M))).symm
  let v : Fin 2 → (q : ↥sU) → TangentSpace I (b q) :=
    fun a q =>
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀
        (if a = 0 then i else j) q.1.2
  have hτ : Continuous (fun q : ↥sU => q.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hτK : ∀ q : ↥sU, q.1.1 ∈ X.D.carrier :=
    fun q => q.2.1
  have hv : ∀ a : Fin 2, Continuous (fun q : ↥sU =>
      TotalSpace.mk' E
        (E := fun z : SourceDomain (I := I) Φ k => TangentSpace I z)
        (b q) (v a q)) := by
    intro a
    rw [continuous_iff_continuousAt]
    intro q
    have ha :=
      (chartVec_sub_at (if a = 0 then i else j) q.2.2.1 q.2.2.2).continuousAt
    exact ContinuousAt.comp
      (g := fun z : SourceDomain (I := I) Φ k =>
        TotalSpace.mk' E
          (E := fun z : SourceDomain (I := I) Φ k => TangentSpace I z) z
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀
            (if a = 0 then i else j) (z : P.M)))
      ha hb.continuousAt
  have hS :=
    isSolutionOn_sourceFlow (I := I) Φ k (hsrc k) (htgt k)
  have heval :=
    hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := ↥sU) (τ := fun q => q.1.1) (b := b)
      hτ hτK hb hv
  have hsrcC : Continuous (fun q : ↥sU =>
      (sourceMetric (I := I) Φ hsrc htgt k q.1.1).inner (b q)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i q.1.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j q.1.2)) := by
    refine heval.congr ?_
    intro q
    rw [Tensor0SBundle.metricTensorField_apply]
    simp [v, sourceMetric, SolutionOn.family]
  have hχ : Continuous (fun q : ↥sU => bf.chi k q.1.2) :=
    (bf.chi_smooth k).continuous.comp
      (continuous_snd.comp continuous_subtype_val)
  have hRsrc : Continuous (fun q : ↥sU =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) R x₀ q.1.2 i j) :=
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn
      (I := I) R x₀ i j).continuousOn.comp_continuous
        (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2.1)
  have hblend : Continuous (fun q : ↥sU =>
      bf.chi k q.1.2 *
          (sourceMetric (I := I) Φ hsrc htgt k q.1.1).inner (b q)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i q.1.2)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j q.1.2)
        + (1 - bf.chi k q.1.2) *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) R x₀ q.1.2 i j) :=
    (hχ.mul hsrcC).add ((continuous_const.sub hχ).mul hRsrc)
  have hinside : Continuous (fun q : ↥sU =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        (gSeqExt (I := I) Φ R bf hsrc htgt k q.1.1) x₀ q.1.2 i j) := by
    refine hblend.congr ?_
    intro q
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [
      gSeqExt_inner_of_mem (I := I) Φ R bf hsrc htgt k q.1.1
        q.1.2 q.2.2.2]
    simp only [smul_eq_mul, b]
  have hinsideOn : ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          (gSeqExt (I := I) Φ R bf hsrc htgt k p.1) x₀ p.2 i j) sU := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hinside
  have hROn : ContinuousOn
      (fun p : ℝ × P.M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) R x₀ p.2 i j) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn
        (I := I) R x₀ i j).continuousOn.comp_continuous
          (continuous_snd.comp continuous_subtype_val) (fun q => q.2.2)
  intro p hp
  by_cases hxU : p.2 ∈ Φ.source k
  · have hpU : p ∈ sU := by
      exact ⟨hp.1, hp.2, hxU⟩
    have hopen :
        {q : ℝ × P.M | q.2 ∈ Φ.source k} ∈ 𝓝 p :=
      ((Φ.source_open k).preimage continuous_snd).mem_nhds hxU
    have hmem₀ :=
      inter_mem_nhdsWithin s (a := p) hopen
    have hset :
        s ∩ {q : ℝ × P.M | q.2 ∈ Φ.source k} = sU := by
      ext q
      simp only [s, sU, mem_inter_iff, mem_prod, mem_ofPred_eq]
      tauto
    have hmem : sU ∈ 𝓝[s] p := by
      rwa [hset] at hmem₀
    exact (hinsideOn p hpU).mono_of_mem_nhdsWithin hmem
  · have hxNotSupport : p.2 ∉ tsupport (bf.chi k) :=
      fun hx => hxU (bf.chi_support k hx)
    have hopen :
        {q : ℝ × P.M | q.2 ∈ (tsupport (bf.chi k))ᶜ} ∈ 𝓝 p :=
      (((isClosed_tsupport (bf.chi k)).isOpen_compl.preimage
        continuous_snd).mem_nhds hxNotSupport)
    have heq :
        (fun q : ℝ × P.M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (gSeqExt (I := I) Φ R bf hsrc htgt k q.1) x₀ q.2 i j)
          =ᶠ[𝓝[s] p]
        (fun q : ℝ × P.M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) R x₀ q.2 i j) := by
      filter_upwards [nhdsWithin_le_nhds hopen] with q hq
      simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
      rw [
        gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc htgt k q.1 q.2 hq]
    refine (hROn p hp).congr_of_eventuallyEq heq ?_
    simp only [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [
      gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc htgt k p.1 p.2 hxNotSupport]

end Eval

section Low

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem gSeqExt_lower
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (cLow β ψ : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k;
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k;
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
      forall (x : P.M) (v : TangentSpace I x),
        min cLow 1 * R.inner x v v <=
          (gSeqExt (I := I) Φ R bf hsrc htgt k t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro k t ht x v
  set c := min cLow 1 with hc
  have hc0 : 0 <= c := (lt_min hcLow one_pos).le
  have hc1 : c <= 1 := min_le_right _ _
  have hccLow : c <= cLow := min_le_left _ _
  have hRnn : 0 <= R.inner x v v := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (R.pos x v hv).le
  by_cases hx : x ∈ Φ.source k
  · let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc htgt k t x hx v v]
    set χ := bf.chi k x with hχdef
    have hχ01 := bf.chi01 k x
    have hχ0 : 0 <= χ := hχ01.1
    have hχ1 : χ <= 1 := hχ01.2
    have hsrc_low := hbound k t ht ⟨x, hx⟩ v
    set S := (sourceMetric (I := I) Φ hsrc htgt k t).inner ⟨x, hx⟩ v v with hSdef
    set r := R.inner x v v with hrdef
    have hsrc_low' : cLow * r <= S := hsrc_low
    rw [smul_eq_mul, smul_eq_mul]
    have h1 : χ * (cLow * r) <= χ * S := mul_le_mul_of_nonneg_left hsrc_low' hχ0
    have hterm2 : c * ((1 - χ) * r) <= (1 - χ) * r := by
      have h1χ : 0 <= 1 - χ := by linarith
      calc c * ((1 - χ) * r) <= 1 * ((1 - χ) * r) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg h1χ hRnn)
        _ = (1 - χ) * r := one_mul _
    nlinarith [hc0, h1, hterm2, mul_le_mul_of_nonneg_left hccLow hχ0, hRnn, hχ0, hRnn]
  · have hxsupp : x ∉ tsupport (bf.chi k) := fun h => hx (bf.chi_support k h)
    rw [gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc htgt k t x hxsupp v v]
    calc c * R.inner x v v <= 1 * R.inner x v v :=
          mul_le_mul_of_nonneg_right hc1 hRnn
      _ = R.inner x v v := one_mul _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hlow_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (cLow β ψ : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k;
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k;
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    forall rho : Nat -> Nat, forall t, t ∈ Set.Icc β ψ ->
      exists c : Real, 0 < c /\ forall (k : Nat) (x : P.M) (v : TangentSpace I x),
        c * R.inner x v v <= (gSeqExt (I := I) Φ R bf hsrc htgt (rho k) t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro rho t ht
  refine ⟨min cLow 1, lt_min hcLow one_pos, fun k x v => ?_⟩
  exact gSeqExt_lower (I := I) Φ R bf hsrc htgt cLow β ψ hcLow hbound (rho k) t ht x v

end Low

section Bdd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hbdd_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real)
    (hcovTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall q : Nat, exists C : Real, forall (k : Nat) (t : Real), t ∈ Set.Icc β ψ ->
        forall z : P.M, z ∈ bf.grow k ->
          metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z <= C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall rho : Nat -> Nat, StrictMono rho -> forall t, t ∈ Set.Icc β ψ ->
      forall q : Nat, forall K' : Set P.M, IsCompact K' -> exists C : Real,
        forall (k : Nat) (z : P.M), z ∈ K' ->
          metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc htgt (rho k) t) R z <= C := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro rho hrho t ht q K' hK'
  obtain ⟨Ctail, hCtail⟩ := hcovTail q
  obtain ⟨k0, hk0⟩ := bf.grow_cover K' hK'
  have hhead : forall k : Nat, exists Ck : Real, forall z : P.M, z ∈ K' ->
      metricCovDerivNorm (I := I) q (gSeqExt (I := I) Φ R bf hsrc htgt (rho k) t) R z <= Ck := by
    intro k
    exact metricCovDerivNorm_bddOn (I := I) hK' q
      (gSeqExt (I := I) Φ R bf hsrc htgt (rho k) t) R
  choose Chead hChead using hhead
  have hne : (Finset.range (k0 + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos k0)⟩
  refine ⟨max Ctail ((Finset.range (k0 + 1)).sup' hne Chead), fun k z hz => ?_⟩
  by_cases hk : k0 <= k
  · have hk' : k0 <= rho k := le_trans hk (hrho.id_le k)
    exact le_trans (hCtail (rho k) t ht z (hk0 (rho k) hk' hz)) (le_max_left _ _)
  · have hklt : k < k0 := Nat.lt_of_not_le hk
    refine le_trans (hChead k z hz) (le_trans ?_ (le_max_right _ _))
    exact Finset.le_sup' Chead (Finset.mem_range.2 (by omega))

end Bdd

section Lip

open DifferentialGeometry.Tensor0SBundle in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hgLip_gSeqExt
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted; letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (β ψ : Real)
    (hlipTail : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p -> forall z : P.M, z ∈ bf.grow k ->
            metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc htgt k s)
              (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z <= Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace P.M := P.topology;
        letI : ChartedSpace H P.M := P.charted; letI : T2Space P.M := P.t2;
        letI : IsManifold I ∞ P.M := P.smooth; letI : SigmaCompactSpace P.M := P.sigmaCompact;
      forall k : Nat,
        letI : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
        letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : T2Space ↥(sourceOpen (I := I) Φ k) := sourceDomT2 (I := I) Φ k
        forall C : Set (SourceDomain (I := I) Φ k), IsCompact C -> forall p : Nat,
          exists Ls : Real, 0 <= Ls /\
            forall (s t : Real), s ∈ Set.Icc β ψ -> t ∈ Set.Icc β ψ ->
              forall b : Nat, b <= p -> forall y : SourceDomain (I := I) Φ k, y ∈ C ->
                metricDerivNorm (I := I) b (sourceMetric (I := I) Φ hsrc htgt k s)
                  (sourceMetric (I := I) Φ hsrc htgt k t)
                  (sourceMetricRestriction (I := I) Φ R k) y <= Ls * |s - t|) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    forall K' : Set P.M, IsCompact K' -> forall p : Nat,
      exists Lp : Real, 0 <= Lp /\
        forall k : Nat, forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
          forall a : Nat, a <= p -> forall x, x ∈ K' ->
            metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc htgt k s)
              (gSeqExt (I := I) Φ R bf hsrc htgt k t) R x <= Lp * |s - t| := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro K' hK' p
  obtain ⟨Lt, hLt0, hLt⟩ := hlipTail p
  obtain ⟨k0, hk0⟩ := bf.grow_cover K' hK'
  have hhead : forall k : Nat, exists Lk : Real, 0 <= Lk /\
      forall s, s ∈ Set.Icc β ψ -> forall t, t ∈ Set.Icc β ψ ->
        forall a : Nat, a <= p -> forall x, x ∈ K' ->
          metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc htgt k s)
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R x <= Lk * |s - t| := by
    intro k
    let : TopologicalSpace (SourceDomain (I := I) Φ k) := sourceDomTop (I := I) Φ k
    let : ChartedSpace H (SourceDomain (I := I) Φ k) := sourceDomCharted (I := I) Φ k
    let : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    let : IsManifold I ∞ (SourceDomain (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    let : SigmaCompactSpace (SourceDomain (I := I) Φ k) := sourceDomSigmaOf (I := I) Φ k (hsrc k)
    let : IsManifold I 1 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) <= ∞)
    let : IsManifold I 2 (SourceDomain (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := SourceDomain (I := I) Φ k) (n := (∞ : WithTop ℕ∞))
        (by decide : (2 : WithTop ℕ∞) <= ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1) (SourceDomain (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k); infer_instance
    let : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) := sourceDomSigmaOf (I := I) Φ k (hsrc k)
    let : T2Space ↥(sourceOpen (I := I) Φ k) := sourceDomT2 (I := I) Φ k
    let : IsManifold I ∞ ↥(sourceOpen (I := I) Φ k) := sourceDomSmooth (I := I) Φ k
    let : IsManifold I 1 ↥(sourceOpen (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := ↥(sourceOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) <= ∞)
    let : IsManifold I 2 ↥(sourceOpen (I := I) Φ k) :=
      IsManifold.of_le (I := I) (M := ↥(sourceOpen (I := I) Φ k)) (n := (∞ : WithTop ℕ∞))
        (by decide : (2 : WithTop ℕ∞) <= ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥(sourceOpen (I := I) Φ k) := by
      change IsManifold I ∞ (SourceDomain (I := I) Φ k); infer_instance
    have hKTc : IsCompact (K' ∩ tsupport (bf.chi k)) :=
      hK'.inter_right (isClosed_tsupport (bf.chi k))
    have hKTsub : K' ∩ tsupport (bf.chi k) ⊆ Φ.source k := fun z hz => bf.chi_support k hz.2
    have hCc : IsCompact (sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k))) :=
      sourceCompactSet_isCompact (I := I) Φ k hKTc hKTsub
    obtain ⟨Ls, hLs0, hLs⟩ :=
      hlipSource k (sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k))) hCc p
    set χ' : SourceDomain (I := I) Φ k -> Real :=
      fun y => bf.chi k (y : P.M) with hχ'def
    have hχ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ' :=
      (bf.chi_smooth k).comp (contMDiff_subtype_val (I := I) (U := sourceOpen (I := I) Φ k))
    have hχB : forall c : Nat, exists Cc : Real, 0 <= Cc /\
        forall y, y ∈ sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k)) ->
          Real.sqrt (normSq0S (I := I)
            (sourceMetricRestriction (I := I) Φ R k) y (0 + c)
            (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
              (Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c y)) <= Cc :=
      fun c => sqrtNormSq0S_bddOn (I := I) hCc (0 + c)
        (sourceMetricRestriction (I := I) Φ R k)
        (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
          (Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
            (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c)
    choose Cχ hCχ0 hCχ using hχB
    have hrange : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos p)⟩
    set Cx : Real := (Finset.range (p + 1)).sup' hrange Cχ with hCxdef
    have hCx0 : 0 <= Cx :=
      le_trans (hCχ0 0) (Finset.le_sup' Cχ (Finset.mem_range.2 (Nat.succ_pos p)))
    have hCxge : forall c : Nat, c <= p -> Cχ c <= Cx := fun c hc =>
      Finset.le_sup' Cχ (Finset.mem_range.2 (Nat.lt_succ_of_le hc))
    refine ⟨2 ^ p * Cx * Ls,
      mul_nonneg (mul_nonneg (by positivity) hCx0) hLs0, fun s hs t ht a ha x hx => ?_⟩
    by_cases hxsupp : x ∈ tsupport (bf.chi k)
    · have hxU : x ∈ Φ.source k := bf.chi_support k hxsupp
      have hyC : (⟨x, hxU⟩ : SourceDomain (I := I) Φ k) ∈
          sourceCompactSet (I := I) Φ k (K' ∩ tsupport (bf.chi k)) := ⟨hx, hxsupp⟩
      obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I)
        (sourceMetricRestriction (I := I) Φ R k)
        (⟨x, hxU⟩ : SourceDomain (I := I) Φ k)
      have hinv : MetricInverseInBasis (I := I)
          (sourceMetricRestriction (I := I) Φ R k)
          (⟨x, hxU⟩ : SourceDomain (I := I) Φ k) basis
          (identityInvMetric (Idx := Fin (Module.finrank Real
            (TangentSpace I (⟨x, hxU⟩ : SourceDomain (I := I) Φ k))))) := by
        have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I)
          (sourceMetricRestriction (I := I) Φ R k) basis hON
        intro i j
        simpa [identityInvMetric, diagonalInvMetric] using h' i j
      have hsmul : metricTensorField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I)
              (sourceOpen (I := I) Φ k))
          - metricTensorField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I)
              (sourceOpen (I := I) Φ k))
          = tensor0SFieldSmulByFun (𝕜 := Real) (E := E) (H := H) (I := I)
              (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ'
              (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
                - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t)) := by
        refine DFunLike.ext _ _ (fun y => ?_)
        refine ContinuousMultilinearMap.ext (fun v => ?_)
        change (metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I)
                (sourceOpen (I := I) Φ k)) y
            - metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I)
                (sourceOpen (I := I) Φ k)) y) v
          = (χ' y • (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s) y
              - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t) y)) v
        rw [sub_apply, smul_apply,
          sub_apply]
        rw [metricTensorField_apply, metricTensorField_apply,
          metricTensorField_apply, metricTensorField_apply]
        rw [SmoothRiemannianMetric.restrictOpen_inner,
          SmoothRiemannianMetric.restrictOpen_inner]
        rw [gSeqExt_inner_of_mem (I := I) Φ R bf hsrc htgt k s (y : P.M) y.2 (v 0) (v 1),
          gSeqExt_inner_of_mem (I := I) Φ R bf hsrc htgt k t (y : P.M) y.2 (v 0) (v 1)]
        simp only [hχ'def, smul_eq_mul]
        ring
      have hres : metricDerivNorm (I := I) a
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I)
              (sourceOpen (I := I) Φ k))
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I)
              (sourceOpen (I := I) Φ k))
            (sourceMetricRestriction (I := I) Φ R k)
            (⟨x, hxU⟩ : SourceDomain (I := I) Φ k)
          = metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc htgt k s)
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R x :=
        metricDerivNorm_restrictOpen (I := I) _ _ _ (sourceOpen (I := I) Φ k) a ⟨x, hxU⟩
      rw [← hres,
        metricDerivNorm_eq_iterCov (I := I)
          ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I)
            (sourceOpen (I := I) Φ k))
          ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I)
            (sourceOpen (I := I) Φ k))
          (sourceMetricRestriction (I := I) Φ R k) a basis hinv,
        hsmul]
      refine le_trans (iterCov_smulF_le (I := I)
        (sourceMetricRestriction (I := I) Φ R k)
        (⟨x, hxU⟩ : SourceDomain (I := I) Φ k) basis hinv a χ' hχ'
        (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
          - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t))) ?_
      have hterm : forall c : Nat, c ∈ Finset.range (a + 1) ->
          (a.choose c : Real) *
            Real.sqrt (normSq0S (I := I)
              (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                SourceDomain (I := I) Φ k) (0 + c)
              (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                (Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                  (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩)) *
            Real.sqrt (normSq0S (I := I)
              (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                SourceDomain (I := I) Φ k) (2 + (a - c))
              (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
                  - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t))
                (a - c) ⟨x, hxU⟩))
          <= (a.choose c : Real) * Cx * (Ls * |s - t|) := by
        intro c hc
        have hcp : c <= p := le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hc)) ha
        have hχle : Real.sqrt (normSq0S (I := I)
            (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
              SourceDomain (I := I) Φ k) (0 + c)
            (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
              (Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩))
            <= Cx := le_trans (hCχ c ⟨x, hxU⟩ hyC) (hCxge c hcp)
        have hsle : Real.sqrt (normSq0S (I := I)
            (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
              SourceDomain (I := I) Φ k) (2 + (a - c))
            (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
              (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
                - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t))
              (a - c) ⟨x, hxU⟩)) <= Ls * |s - t| := by
          rw [← metricDerivNorm_eq_iterCov (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
            (sourceMetric (I := I) Φ hsrc htgt k t)
            (sourceMetricRestriction (I := I) Φ R k) (a - c) basis hinv]
          exact hLs s t hs ht (a - c) (le_trans (Nat.sub_le a c) ha) ⟨x, hxU⟩ hyC
        calc (a.choose c : Real) *
              Real.sqrt (normSq0S (I := I)
                (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                  SourceDomain (I := I) Φ k) (0 + c)
                (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 0
                  (Tensor0SField.fromScalarField (𝕜 := Real) (E := E) (H := H) (I := I)
                    (M := SourceDomain (I := I) Φ k) (∞ : WithTop ℕ∞) χ' hχ') c ⟨x, hxU⟩)) *
              Real.sqrt (normSq0S (I := I)
                (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                  SourceDomain (I := I) Φ k) (2 + (a - c))
                (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                  (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
                    - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t))
                  (a - c) ⟨x, hxU⟩))
            <= (a.choose c : Real) * Cx *
              Real.sqrt (normSq0S (I := I)
                (sourceMetricRestriction (I := I) Φ R k) (⟨x, hxU⟩ :
                  SourceDomain (I := I) Φ k) (2 + (a - c))
                (iterCov (I := I) (sourceMetricRestriction (I := I) Φ R k) 2
                  (metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k s)
                    - metricTensorField (I := I) (sourceMetric (I := I) Φ hsrc htgt k t))
                  (a - c) ⟨x, hxU⟩)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hχle (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
          _ <= (a.choose c : Real) * Cx * (Ls * |s - t|) :=
              mul_le_mul_of_nonneg_left hsle (mul_nonneg (Nat.cast_nonneg _) hCx0)
      refine le_trans (Finset.sum_le_sum hterm) ?_
      have hsum : (∑ c ∈ Finset.range (a + 1), (a.choose c : Real) * Cx * (Ls * |s - t|))
          = (2 : Real) ^ a * Cx * (Ls * |s - t|) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      rw [hsum]
      have h2 : (2 : Real) ^ a <= (2 : Real) ^ p := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 <= 2) ha
      have hnn : 0 <= Cx * (Ls * |s - t|) :=
        mul_nonneg hCx0 (mul_nonneg hLs0 (abs_nonneg _))
      calc (2 : Real) ^ a * Cx * (Ls * |s - t|)
          = (2 : Real) ^ a * (Cx * (Ls * |s - t|)) := by ring
        _ <= (2 : Real) ^ p * (Cx * (Ls * |s - t|)) := mul_le_mul_of_nonneg_right h2 hnn
        _ = 2 ^ p * Cx * Ls * |s - t| := by ring
    · set U₀ : TopologicalSpace.Opens P.M :=
        ⟨(tsupport (bf.chi k))ᶜ, (isClosed_tsupport (bf.chi k)).isOpen_compl⟩ with hU₀def
      let : ChartedSpace H ↥U₀ :=
        TopologicalSpace.Opens.instChartedSpace (H := H) (M := P.M) (s := U₀)
      let : IsManifold I ∞ ↥U₀ := { U₀.instHasGroupoid (contDiffGroupoid ∞ I) with }
      let : SigmaCompactSpace ↥U₀ := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U₀.isOpen)
      let : IsManifold I 1 ↥U₀ :=
        IsManifold.of_le (I := I) (M := ↥U₀) (n := (∞ : WithTop ℕ∞))
          (by decide : (1 : WithTop ℕ∞) <= ∞)
      let : IsManifold I 2 ↥U₀ :=
        IsManifold.of_le (I := I) (M := ↥U₀) (n := (∞ : WithTop ℕ∞))
          (by decide : (2 : WithTop ℕ∞) <= ∞)
      let : IsManifold I ((∞ : WithTop ℕ∞) + 1) ↥U₀ := by
        change IsManifold I ∞ ↥U₀; infer_instance
      have hx0 : x ∈ U₀ := hxsupp
      have hres : metricDerivNorm (I := I) a
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀)
            (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀)
          = metricDerivNorm (I := I) a (gSeqExt (I := I) Φ R bf hsrc htgt k s)
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R x :=
        metricDerivNorm_restrictOpen (I := I) _ _ _ U₀ a ⟨x, hx0⟩
      have hmTF : metricTensorField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀)
          = metricTensorField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀) := by
        refine DFunLike.ext _ _ (fun y => ?_)
        refine ContinuousMultilinearMap.ext (fun v => ?_)
        calc
          metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀) y v =
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀).inner
              y (v 0) (v 1) := metricTensorField_apply _ _ _
          _ = (gSeqExt (I := I) Φ R bf hsrc htgt k s).inner
              (y : P.M) (v 0) (v 1) := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
          _ = R.inner (y : P.M) (v 0) (v 1) :=
            gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc htgt k s
              (y : P.M) y.2 (v 0) (v 1)
          _ = (gSeqExt (I := I) Φ R bf hsrc htgt k t).inner
              (y : P.M) (v 0) (v 1) :=
            (gSeqExt_inner_of_notMem (I := I) Φ R bf hsrc htgt k t
              (y : P.M) y.2 (v 0) (v 1)).symm
          _ = ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀).inner
              y (v 0) (v 1) := by
            rw [SmoothRiemannianMetric.restrictOpen_inner]
          _ = metricTensorField (I := I)
              ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀) y v :=
            (metricTensorField_apply _ _ _).symm
      have hswap : metricDerivNorm (I := I) a
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀)
            (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀)
          = metricDerivNorm (I := I) a
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀)
            (R.restrictOpen (I := I) U₀) (⟨x, hx0⟩ : ↥U₀) := by
        unfold metricDerivNorm metricDiffCovDerivAt
        rw [metricCovDeriv_eq_covDerivOfField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k s).restrictOpen (I := I) U₀)
            (R.restrictOpen (I := I) U₀) a,
          metricCovDeriv_eq_covDerivOfField (I := I)
            ((gSeqExt (I := I) Φ R bf hsrc htgt k t).restrictOpen (I := I) U₀)
            (R.restrictOpen (I := I) U₀) a,
          hmTF]
      rw [← hres, hswap, metricDerivNorm_self]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCx0) hLs0) (abs_nonneg _)
  choose Lk hLk0 hLk using hhead
  have hne : (Finset.range (k0 + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos k0)⟩
  refine ⟨max Lt ((Finset.range (k0 + 1)).sup' hne Lk),
    le_trans hLt0 (le_max_left _ _), fun k s hs t ht a ha x hx => ?_⟩
  by_cases hk : k0 <= k
  · exact le_trans (hLt k s t hs ht a ha x (hk0 k hk hx))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · refine le_trans (hLk k s hs t ht a ha x hx)
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact le_trans (Finset.le_sup' Lk (Finset.mem_range.2 (by omega)))
      (le_max_right _ _)

end Lip

end ConvergenceField

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/MetricExtension.lean ======
