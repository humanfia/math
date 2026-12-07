-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Naturality/PartialTensorPullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessPullbackTimeTower.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedTimeJets.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import Submission.DG.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import Submission.DG.Geometry.Metric.Construction.TensorBumpTimeJets
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ComparisonTimeJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Naturality/PartialTensorPullback.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private local instance partialTensorSourceC1 : IsManifold J 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance partialTensorTargetC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace F] [T2Space M] in
theorem exists_partial_pullback_tensor_time_tower
    (Phi : PartialDiffeomorph J I N M ∞)
    (U : TopologicalSpace.Opens N) (hU : (U : Set N) ⊆ Phi.source)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (chi : N → ℝ) (hchi : ContMDiff J 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ (U : Set N)) (times : Set ℝ)
    (hA : ∀ q t, t ∈ times → ∀ x ∈ Phi '' (U : Set N),
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) times t) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := J) (M := N) (n := ∞) 2,
      (∀ q t, ∀ y ∈ (U : Set N), ∀ v : Fin 2 → TangentSpace J y,
        B q t y v = chi y * A q t (Phi y) (fun j => mfderiv J I Phi y (v j))) ∧
      (∀ q t, ∀ y : N, y ∉ (U : Set N) → B q t y = 0) ∧
      ∀ q t, t ∈ times → ∀ y : N,
        HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) times t := by
  let V : TopologicalSpace.Opens M := ⟨Phi '' (U : Set N), image_opens_isOpen Phi hU⟩
  let psi : Diffeomorph J I U V ∞ :=
    DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Phi hU
  let C : ℕ → ℝ → Tensor0SField (I := J) (M := U) (n := ∞) 2 :=
    fun q t => pullbackTensor02FieldCross psi (restrictOpen0S (I := I) 2 (V := V) (A q t))
  have hC (q : ℕ) (t : ℝ) (ht : t ∈ times) (y : U) :
      HasDerivWithinAt (fun s => C q s y) (C (q + 1) t y) times t := by
    apply hasDerivWithinAt_pullbackTensor02FieldCross psi
      (fun s => restrictOpen0S (I := I) 2 (V := V) (A q s))
      (restrictOpen0S (I := I) 2 (V := V) (A (q + 1) t)) y
    let basis := Module.finBasis ℝ (TangentSpace I (psi y))
    apply tensor0S_hasDerivWithinAt_of_components basis
    intro slots
    apply hasDerivWithinAt_restrictOpenTensor02Field V (fun s => A q s) (A (q + 1) t)
      (psi y) (fun j => basis (slots j))
    exact (tensor0SEvalCLM (I := I) (M := M) (x := (psi y : M))
      (fun j => basis (slots j))).hasFDerivAt.comp_hasDerivWithinAt t (hA q t ht (psi y : M) (psi y).property)
  obtain ⟨B, hvalue, hout, hderiv⟩ :=
    exists_tensor_bump_time_tower U 2 C chi hchi hsupp times hC
  refine ⟨B, ?_, hout, hderiv⟩
  intro q t y hy v
  have hc : C q t ⟨y, hy⟩ v =
      A q t (Phi y) (fun j => mfderiv J I Phi y (v j)) := by
    change pullbackTensor02FieldCross psi
      (restrictOpen0S (I := I) 2 (V := V) (A q t)) ⟨y, hy⟩ v = _
    refine (pullbackTensor02FieldCross_apply psi
      (restrictOpen0S (I := I) 2 (V := V) (A q t)) (⟨y, hy⟩ : U) v).trans ?_
    refine (restrictOpenTensor02Field_apply V (A q t) (psi (⟨y, hy⟩ : U))
      (fun j => mfderiv J I psi (⟨y, hy⟩ : U) (v j))).trans ?_
    change A q t (Phi y) (fun j => mfderiv J I psi (⟨y, hy⟩ : U) (v j)) = _
    congr 1
    funext j
    exact DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
      Phi hU (⟨y, hy⟩ : U) (v j)
  exact (hvalue q t y hy v).trans (congrArg (fun z => chi y * z) hc)


end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Naturality/PartialTensorPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessPullbackTimeTower.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private local instance pullbackTimeSourceC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance pullbackTimeTargetC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
theorem exists_partial_pullback_time_tower
    (Phi : PartialDiffeomorph I I N M ∞)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (chi : N → ℝ) (hchi : ContMDiff I 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ Phi.source) (J : Set ℝ)
    (hA : ∀ q t, t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s => A q s x) (A (q + 1) t x) J t) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2,
      (∀ q t, ∀ y ∈ Phi.source, ∀ v : Fin 2 → TangentSpace I y,
        B q t y v = chi y * A q t (Phi y) (fun j => mfderiv I I Phi y (v j))) ∧
      (∀ q t, ∀ y : N, y ∉ Phi.source → B q t y = 0) ∧
      ∀ q t, t ∈ J → ∀ y : N,
        HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) J t := by
  exact DifferentialGeometry.exists_partial_pullback_tensor_time_tower Phi
    ⟨Phi.source, Phi.open_source⟩ Subset.rfl A chi hchi hsupp J
    (fun q t ht x _hx => hA q t ht x)


theorem exists_closedWindow_pullback_metric_time_tower
    [I.Boundaryless] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph I I N M ∞)
    (chi : N → ℝ) (hchi : ContMDiff I 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ Phi.source) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2,
      (∀ t, ∀ y ∈ Phi.source, ∀ v : Fin 2 → TangentSpace I y,
        B 0 t y v = chi y * (S.base.metric t).inner (Phi y)
          (mfderiv I I Phi y (v 0)) (mfderiv I I Phi y (v 1))) ∧
      (∀ q t, ∀ y : N, y ∉ Phi.source → B q t y = 0) ∧
      ∀ q t, t ∈ Icc c b → ∀ y : N,
        HasDerivWithinAt (fun s => B q s y) (B (q + 1) t y) (Icc c b) t := by
  obtain ⟨A, hzero, hA⟩ := exists_closedWindow_metric_time_fields S hS hac hcb hslab hreg
  obtain ⟨B, hvalue, hout, hderiv⟩ := exists_partial_pullback_time_tower Phi A chi hchi hsupp
    (Icc c b) (fun q t ht x => (hA q t ht x).2)
  refine ⟨B, ?_, hout, hderiv⟩
  intro t y hy v
  rw [hvalue 0 t y hy v, hzero t, metricTensorField_apply]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessPullbackTimeTower.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedTimeJets.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section ChainRule


theorem hasDerivWithinAt_rescaled_time_tower
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → ℝ → V) (t Q : ℝ) {J K : Set ℝ}
    (hmap : MapsTo (parabolicTime t Q) J K)
    (hA : ∀ q r, r ∈ K → HasDerivWithinAt (A q) (A (q + 1) r) K r)
    (q : ℕ) (s : ℝ) (hs : s ∈ J) :
    HasDerivWithinAt (fun r => (Q * Q⁻¹ ^ q) • A q (parabolicTime t Q r))
      ((Q * Q⁻¹ ^ (q + 1)) • A (q + 1) (parabolicTime t Q s)) J s := by
  have htime : HasDerivAt (parabolicTime t Q) Q⁻¹ s := by
    have hd := ((hasDerivAt_id s).div_const Q).const_add t
    simp only [one_div] at hd
    exact hd
  have hd := ((hA q (parabolicTime t Q s) (hmap hs)).scomp s
    htime.hasDerivWithinAt hmap).const_smul (Q * Q⁻¹ ^ q)
  simpa only [Function.comp_def, Pi.smul_def, smul_smul, pow_succ, mul_assoc] using hd

end ChainRule

section Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private local instance normalizedTimeSourceC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance normalizedTimeTargetC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


def rescaledTensorTimeTower
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2)
    (t Q : ℝ) (q : ℕ) (s : ℝ) : Tensor0SField (I := I) (M := N) (n := ∞) 2 :=
  (Q * Q⁻¹ ^ q) • A q (parabolicTime t Q s)

omit [CompleteSpace E] [T2Space N] in
theorem hasDerivWithinAt_rescaledTensorTimeTower
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2)
    (t Q : ℝ) {J K : Set ℝ} (hmap : MapsTo (parabolicTime t Q) J K)
    (hA : ∀ q r, r ∈ K → ∀ y : N,
      HasDerivWithinAt (fun s => A q s y) (A (q + 1) r y) K r)
    (q : ℕ) (s : ℝ) (hs : s ∈ J) (y : N) :
    HasDerivWithinAt (fun r => rescaledTensorTimeTower A t Q q r y)
      (rescaledTensorTimeTower A t Q (q + 1) s y) J s := by
  have hd := hasDerivWithinAt_rescaled_time_tower (fun q r => A q r y) t Q hmap
    (fun q r hr => hA q r hr y) q s hs
  exact hd


theorem exists_uniform_rescaled_pullback_time_tower
    [I.Boundaryless] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (Phi : PartialDiffeomorph I I N M ∞)
    (chi : N → ℝ) (hchi : ContMDiff I 𝓘(ℝ) ∞ chi)
    (hsupp : tsupport chi ⊆ Phi.source) :
    ∃ A : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2,
      (∀ t Q (hQ : 0 < Q) s, ∀ y ∈ Phi.source, ∀ v : Fin 2 → TangentSpace I y,
        rescaledTensorTimeTower A t Q 0 s y v =
          chi y * (rescaledMetric S t Q hQ s).inner (Phi y)
            (mfderiv I I Phi y (v 0)) (mfderiv I I Phi y (v 1))) ∧
      ∀ t Q (J : Set ℝ), MapsTo (parabolicTime t Q) J (Icc c b) →
        ∀ q s, s ∈ J → ∀ y : N,
          HasDerivWithinAt (fun r => rescaledTensorTimeTower A t Q q r y)
            (rescaledTensorTimeTower A t Q (q + 1) s y) J s := by
  obtain ⟨A, hzero, _hout, hA⟩ := exists_closedWindow_pullback_metric_time_tower
    S hS hac hcb hslab hreg Phi chi hchi hsupp
  refine ⟨A, ?_, ?_⟩
  · intro t Q hQ s y hy v
    simp only [rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, hzero _ y hy v,
      rescaledMetric, scaleMetric_inner]
    ring
  · intro t Q J hmap q s hs y
    exact hasDerivWithinAt_rescaledTensorTimeTower A t Q hmap hA q s hs y

end Fields

section Comparison

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance comparisonTowerC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace N] in
theorem quadratic_comparison_of_error_norm
    (g : SmoothRiemannianMetric I N)
    (P A : Tensor0SField (I := I) (M := N) (n := ∞) 2) (x : N) {eps : ℝ}
    (hzero : ∀ v : Fin 2 → TangentSpace I x,
      A x v = P x v - g.inner x (v 0) (v 1))
    (hbound : tensor02CovDerivNormWith (I := I) 0 A g g x ≤ eps)
    (v : TangentSpace I x) :
    (1 - eps) * g.inner x v v ≤ P x (fun _ => v) ∧
      P x (fun _ => v) ≤ (1 + eps) * g.inner x v v := by
  have hnonneg : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with hv | hv
    · rw [hv]; simp
    · exact (g.pos x v hv).le
  have habs := abs_apply_le_norm0S g x 2 (A x) (fun _ => v)
  have hproduct : (∏ _j : Fin 2, Real.sqrt (g.inner x v v)) = g.inner x v v := by
    simp only [Fin.prod_univ_two, Real.mul_self_sqrt hnonneg]
  rw [hproduct, hzero (fun _ => v)] at habs
  have hn : Real.sqrt (normSq0S (I := I) g x 2 (A x)) ≤ eps := hbound
  have hh := abs_le.mp (habs.trans (mul_le_mul_of_nonneg_right hn hnonneg))
  constructor <;> nlinarith [hh.1, hh.2]

omit [T2Space M] [SigmaCompactSpace M] in
theorem MetricComparisonOn.jet_eq_of_genuine_towers
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric I3 M}
    {F : N → M} {U : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U J order eps) (hJ : UniqueDiffOn ℝ J)
    (A B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2)
    (hA : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) J s)
    (hzero : ∀ s ∈ J, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I y,
      C.pullback s y v - (h s).inner y (v 0) (v 1) = A 0 s y v - B 0 s y v) :
    ∀ q s, s ∈ J → ∀ y ∈ U, C.jet q s y = A q s y - B q s y := by
  intro q s hs y hy
  ext v
  apply derivWithin_tower_eq_of_genuine hJ
    (fun j r => C.jet j r y v) (fun j r => A j r y v - B j r y v)
    (fun j r hr => C.jet_succ j r hr y hy v) ?_ ?_ q s hs
  · intro j r hr
    exact ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
      r (hA j r hr y hy)).sub
      ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
        r (hB j r hr y hy))
  · intro r hr
    exact (C.jet_zero r y v).trans (hzero r hr y hy v)

end Comparison

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessNormalizedTimeJets.lean ======
