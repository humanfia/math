-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonJetDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialJetBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialErrorTower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TimePolynomialField
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
import Submission.DG.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormalizedTimeJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonJetDerivative.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric I3 M}
  {F : N → M} {U : Set N} {times : Set ℝ} {order : ℕ} {eps : ℝ}

theorem MetricComparisonOn.hasDerivWithinAt_jet
    (c : MetricComparisonOn h g F U times order eps) {b : ℕ} {s : ℝ} {x : N}
    (hs : s ∈ times) (hx : x ∈ U)
    (hdiff : ∀ v : Fin 2 → TangentSpace I x,
      DifferentiableWithinAt ℝ (fun a => c.jet b a x v) times s) :
    HasDerivWithinAt (fun a => c.jet b a x) (c.jet (b + 1) s x) times s := by
  let basis := Module.finBasis ℝ (TangentSpace I x)
  apply Tensor0SBundle.tensor0S_hasDerivWithinAt_of_components basis
  intro slots
  change HasDerivWithinAt (fun a => c.jet b a x (fun j => basis (slots j)))
    (c.jet (b + 1) s x (fun j => basis (slots j))) times s
  rw [c.jet_succ b s hs x hx]
  exact (hdiff (fun j => basis (slots j))).hasDerivWithinAt

theorem MetricComparisonOn.jet_succ_eq_derivWithin
    (c : MetricComparisonOn h g F U times order eps) {b : ℕ} {s : ℝ} {x : N}
    (hs : s ∈ times) (hx : x ∈ U) (hunique : UniqueDiffWithinAt ℝ times s)
    (hdiff : ∀ v : Fin 2 → TangentSpace I x,
      DifferentiableWithinAt ℝ (fun a => c.jet b a x v) times s) :
    c.jet (b + 1) s x = derivWithin (fun a => c.jet b a x) times s :=
  ((c.hasDerivWithinAt_jet hs hx hdiff).derivWithin hunique).symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/ComparisonJetDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialJetBound.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]

private local instance partialJetSourceC1 : IsManifold J 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance partialJetTargetC1 : IsManifold I3 1 P :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace P] in
theorem tensor02CovDerivNormWith_le_of_partial_pullback_comparison
    {h : ℝ → SmoothRiemannianMetric J N} {k : ℝ → SmoothRiemannianMetric I3 P}
    (Phi : PartialDiffeomorph J I3 N P ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ Phi.source)
    {times : Set ℝ} {order : ℕ} {alpha : ℝ}
    (c : MetricComparisonOn h k Phi U times order alpha)
    (halpha : 0 < alpha) (hsmall : alpha ≤ backgroundJetSmallness E order)
    {s : ℝ} (hs : s ∈ times)
    (A : Tensor0SField (I := I3) (M := P) (n := ∞) 2)
    (B : Tensor0SField (I := J) (M := N) (n := ∞) 2)
    (hB : ∀ y ∈ (U : Set N), ∀ v : Fin 2 → TangentSpace J y,
      B y v = A (Phi y) (fun q => mfderiv J I3 Phi y (v q)))
    {a : ℕ} (ha : a ≤ order) {y : N} (hy : y ∈ U) :
    tensor02CovDerivNormWith a B (h s) (h s) y ≤
      backgroundJetConstant E order * ∑ j ∈ Finset.range (a + 1),
        tensor02CovDerivNormWith j A (k s) (k s) (Phi y) := by
  let V : TopologicalSpace.Opens P := ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩
  let psi : Diffeomorph J I3 U V ∞ :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Phi hU
  let href : SmoothRiemannianMetric J U := (h s).restrictOpen U
  let kref : SmoothRiemannianMetric I3 V := (k s).restrictOpen V
  let pulled : SmoothRiemannianMetric J U :=
    DifferentialGeometry.Diffeomorph.pullbackMetricCross kref psi
  let B' : Tensor0SField (I := J) (M := U) (n := ∞) 2 :=
    restrictOpen0S (I := J) 2 (V := U) B
  let A' : Tensor0SField (I := I3) (M := V) (n := ∞) 2 :=
    restrictOpen0S (I := I3) 2 (V := V) A
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  have hpull (z : U) (v w : TangentSpace J z) :
      pulled.inner z v w = (k s).inner (Phi z)
        (mfderiv J I3 Phi (z : N) v) (mfderiv J I3 Phi (z : N) w) := by
    rw [DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner]
    change (k s).inner (Phi z) (mfderiv J I3 psi z v) (mfderiv J I3 psi z w) = _
    rw [DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU z v,
      DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU z w]
  have hmetric : metricTensorField (I := J) pulled - metricTensorField (I := J) href =
      restrictOpen0S (I := J) 2 (V := U) (c.jet 0 s) := by
    ext z v
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
      metricTensorField_apply]
    rw [hpull]
    change _ = c.jet 0 s (z : N) v
    have hp := c.pullback_eq s (z : N) z.property
      (show Fin 2 → TangentSpace J (z : N) from v)
    have hz := c.jet_zero s (z : N) (show Fin 2 → TangentSpace J (z : N) from v)
    exact (congrArg (fun q => q - (h s).inner (z : N) (v 0) (v 1)) hp.symm).trans hz.symm
  have hequiv : ∀ z ∈ (Set.univ : Set U), ∀ v : TangentSpace J z,
      (1 - alpha) * href.inner z v v ≤ pulled.inner z v v ∧
        pulled.inner z v v ≤ (1 + alpha) * href.inner z v v := by
    intro z _hz v
    rw [hpull]
    have hh := c.equivalence s hs (z : N) z.property (show TangentSpace J (z : N) from v)
    have hp := c.pullback_eq s (z : N) z.property
      (fun _ => (show TangentSpace J (z : N) from v))
    rw [hp] at hh
    exact hh
  have hjets : ∀ j ≤ order, ∀ z ∈ (Set.univ : Set U),
      tensor02CovDerivNormWith j
        (metricTensorField (I := J) pulled - metricTensorField (I := J) href)
        href href z ≤ alpha := by
    intro j hj z _hz
    rw [hmetric]
    rw [tensor02CovDerivNormWith_restrictOpen0S U (h s) (h s) (c.jet 0 s) j z]
    exact c.close j 0 (by omega) s hs z z.property
  have hnatural (j : ℕ) (z : U) :
      tensor02CovDerivNormWith j B' pulled pulled z =
        tensor02CovDerivNormWith j A (k s) (k s) (Phi z) := by
    have hcompat : ∀ z : U, ∀ v : Fin 2 → TangentSpace J z,
        B' z v = A' (psi z) (fun q => mfderiv J I3 psi z (v q)) := by
      intro z v
      change B (z : N) v = A (Phi z) (fun q => mfderiv J I3 psi z (v q))
      refine (hB (z : N) z.property (show Fin 2 → TangentSpace J (z : N) from v)).trans ?_
      congr 1
      funext q
      exact (DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
        Phi hU z (v q)).symm
    rw [tensor02CovDerivNormWith_pullbackCross kref kref psi B' A' hcompat j z]
    exact tensor02CovDerivNormWith_restrictOpen0S V (k s) (k s) A j (psi z)
  have hbound := tensor02CovDerivNormWith_le_of_metric_close order halpha hsmall
    href pulled isOpen_univ hequiv hjets B' a ha (Set.mem_univ (⟨y, hy⟩ : U))
  rw [tensor02CovDerivNormWith_restrictOpen0S U (h s) (h s) B a ⟨y, hy⟩] at hbound
  simpa only [hnatural] using hbound

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialJetBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialErrorTower.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold I3 ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance partialErrorSourceC1 : IsManifold J 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance partialErrorTargetC1 : IsManifold I3 1 P :=
  IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] [SigmaCompactSpace M] in
theorem TransportedErrorTower.nonempty_of_partial_pullback
    {k : ℝ → SmoothRiemannianMetric I3 P} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : P → M} {V : Set P} {times : Set ℝ} {order' : ℕ} {eps : ℝ}
    (c : MetricComparisonOn k g F V times order' eps)
    (h : ℝ → SmoothRiemannianMetric J N) (Phi : PartialDiffeomorph J I3 N P ∞)
    (U W : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ Phi.source)
    (hWU : (W : Set N) ⊆ U) (hUV : MapsTo Phi U V)
    (chi : N → ℝ) (hchi : ContMDiff J 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ (U : Set N)) (hone : EqOn chi (fun _ => 1) W)
    {order : ℕ} {alpha : ℝ} (c₁ : MetricComparisonOn h k Phi W times order alpha)
    (horder : order ≤ order') (heps : 0 ≤ eps)
    (halpha : 0 < alpha) (hsmall : alpha ≤ backgroundJetSmallness E order)
    (hdiff : ∀ b s, s ∈ times → ∀ z ∈ Phi '' (U : Set N),
      ∀ v : Fin 2 → TangentSpace I3 z,
        DifferentiableWithinAt ℝ (fun a => c.jet b a z v) times s) :
    Nonempty (TransportedErrorTower c h Phi W times order
      (backgroundJetConstant E order * ((order : ℝ) + 1))) := by
  have himage : Phi '' (U : Set N) ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hUV hy
  have hjet : ∀ b s, s ∈ times → ∀ z ∈ Phi '' (U : Set N),
      HasDerivWithinAt (fun a => c.jet b a z) (c.jet (b + 1) s z) times s := by
    intro b s hs z hz
    exact c.hasDerivWithinAt_jet hs (himage hz) (hdiff b s hs z hz)
  obtain ⟨B, hvalue, _hout, hderiv⟩ :=
    DifferentialGeometry.exists_partial_pullback_tensor_time_tower Phi U hU c.jet
      chi hchi hsupp times hjet
  have hvalueCore (b : ℕ) (s : ℝ) (y : N) (hy : y ∈ W)
      (v : Fin 2 → TangentSpace J y) :
      B b s y v = c.jet b s (Phi y) (fun q => mfderiv J I3 Phi y (v q)) := by
    rw [hvalue b s y (hWU hy) v, hone hy, one_mul]
  refine ⟨{
    tower := B
    zero_eq := hvalueCore 0
    succ_eq := ?_
    differentiableWithinAt := ?_
    close := ?_ }⟩
  · intro b s hs y hy v
    by_cases hu : UniqueDiffWithinAt ℝ times s
    · have hh := (tensor0SEvalCLM (I := J) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
        s (hderiv b s hs y)
      exact (hh.derivWithin hu).symm
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
      rw [hvalueCore (b + 1) s y hy v, c.jet_succ b s hs (Phi y) (hUV (hWU hy))]
      exact derivWithin_zero_of_not_uniqueDiffWithinAt hu
  · intro b s hs _hu y _hy v
    exact ((tensor0SEvalCLM (I := J) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
      s (hderiv b s hs y)).differentiableWithinAt
  · intro a b hab s hs y hy
    have hale : a ≤ order := by omega
    have hchange := tensor02CovDerivNormWith_le_of_partial_pullback_comparison
      Phi W (hWU.trans hU) c₁ halpha hsmall hs (c.jet b s) (B b s)
      (hvalueCore b s) hale hy
    have hterm : ∀ j ∈ Finset.range (a + 1),
        tensor02CovDerivNormWith j (c.jet b s) (k s) (k s) (Phi y) ≤ eps := by
      intro j hj
      have hjle : j ≤ a := by have := Finset.mem_range.mp hj; omega
      exact c.close j b (by omega) s hs (Phi y) (hUV (hWU hy))
    have hsum : (∑ j ∈ Finset.range (a + 1),
        tensor02CovDerivNormWith j (c.jet b s) (k s) (k s) (Phi y)) ≤
          ((a : ℝ) + 1) * eps := by
      have hh := Finset.sum_le_card_nsmul (Finset.range (a + 1)) _ eps hterm
      rw [Finset.card_range, nsmul_eq_mul] at hh
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    have hcast : ((a : ℝ) + 1) * eps ≤ ((order : ℝ) + 1) * eps := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hale 1) heps
    calc
      _ ≤ backgroundJetConstant E order * ((a : ℝ) + 1) * eps := by
        exact hchange.trans (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum
            (backgroundJetConstant_pos E order).le)
      _ ≤ backgroundJetConstant E order * ((order : ℝ) + 1) * eps := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcast
          (backgroundJetConstant_pos E order).le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PartialErrorTower.lean ======
