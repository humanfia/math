-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricCompatibility/Alternating.lean, DifferentialGeometry/Geometry/Metric/BundleMusical.lean, DifferentialGeometry/Geometry/Metric/ExteriorPowerMusicalBundle.lean, DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorPower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.ExteriorPowerDualityBundle
import Submission.DG.Geometry.Connection.MetricCompatibility.Multilinear
import Submission.DG.Geometry.Connection.TensorNabla.Alternating
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Submission.DG.Geometry.Metric.ExteriorPowerRiemannian
import Submission.DG.Tensor.Alternating.Bundle.Defs
import Submission.DG.Bundle.Hom.Regularity
import Submission.DG.Geometry.Connection.TensorNabla.ExteriorPower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/Alternating.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

theorem IsMetricCompatible.alternating_mvfderiv_inner
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ)
    {a b : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ} {x : M}
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (hb : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, b y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x)
    (X : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ)
        (fun y => (alternatingRiemannianMetric (F := F) V k).inner y (a y) (b y)) x X =
      (alternatingRiemannianMetric (F := F) V k).inner x (alternating cov k a x X) (b x) +
      (alternatingRiemannianMetric (F := F) V k).inner x (a x) (alternating cov k b x X) := by
  simp only [alternatingRiemannianMetric_inner, alternating_toMultilinear cov k ha X,
    alternating_toMultilinear cov k hb X]
  exact hcov.multilinear_mvfderiv_inner k ha.alternating_bundle_toMultilinear
    hb.alternating_bundle_toMultilinear X

theorem IsMetricCompatible.alternating {cov : CovariantDerivative I F V}
    (hcov : cov.IsMetricCompatible) (k : ℕ) :
    letI : RiemannianBundle
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) :=
      ⟨(alternatingContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V k).toRiemannianMetric⟩
    let alternatingNorm : ∀ x, NormedAddCommGroup (V x [⋀^Fin k]→L[ℝ] ℝ) :=
      fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x
    let _ : ∀ x, SeminormedAddCommGroup (V x [⋀^Fin k]→L[ℝ] ℝ) :=
      fun x => (alternatingNorm x).toSeminormedAddCommGroup
    let _ : ∀ x, InnerProductSpace ℝ (V x [⋀^Fin k]→L[ℝ] ℝ) :=
      fun x => Bundle.instInnerProductSpaceReal
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x
    let _ : IsContMDiffRiemannianBundle I 1 (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) :=
      ⟨(alternatingRiemannianMetric (F := F) V k).inner,
        contMDiff_alternatingRiemannianMetric_inner (IB := I) (n := 1) V k,
        fun _ _ _ => rfl⟩
    let _ : FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
        (Module.finBasis ℝ F)).finiteDimensional_of_finite
    (alternating cov k).IsMetricCompatible := by
  let _ : FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
      (Module.finBasis ℝ F)).finiteDimensional_of_finite
  let _ : RiemannianBundle
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) :=
    ⟨(alternatingContMDiffRiemannianMetric (IB := I) (n := 1) (F := F) V k).toRiemannianMetric⟩
  let alternatingNorm : ∀ x, NormedAddCommGroup (V x [⋀^Fin k]→L[ℝ] ℝ) :=
    fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x
  let _ : ∀ x, SeminormedAddCommGroup (V x [⋀^Fin k]→L[ℝ] ℝ) :=
    fun x => (alternatingNorm x).toSeminormedAddCommGroup
  let _ : ∀ x, InnerProductSpace ℝ (V x [⋀^Fin k]→L[ℝ] ℝ) :=
    fun x => Bundle.instInnerProductSpaceReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)) x
  dsimp only
  apply (isMetricCompatible_iff _).mpr
  intro x X a b _ ha hb
  exact hcov.alternating_mvfderiv_inner k ha hb (X x)

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/Alternating.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/BundleMusical.lean ======
section


open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω}
  {b : P → M} {σ : ∀ p, V (b p)} {s : Set P} {p₀ : P}

section ContMDiff

variable [IsContMDiffRiemannianBundle I n F V]

theorem ContMDiffWithinAt.innerSL_bundle
    (hσ : ContMDiffWithinAt J (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) s p₀) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) s p₀ := by
  obtain ⟨g, hg, heq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I n F V).exists_contMDiff
  have hb := ((contMDiffWithinAt_totalSpace (F := F)).mp hσ).1
  have hgc : ContMDiffWithinAt J (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun p => (⟨b p, g (b p)⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] V x →L[ℝ] ℝ))) s p₀ :=
    (hg (b p₀)).comp_contMDiffWithinAt p₀ hb
  have h := hgc.clm_bundle_apply (F₂ := F →L[ℝ] ℝ)
    (E₂ := fun x => V x →L[ℝ] ℝ) hσ
  convert h using 1
  funext p
  congr 1
  ext w
  exact heq (b p) (σ p) w

theorem ContMDiffAt.innerSL_bundle
    (hσ : ContMDiffAt J (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) p₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) p₀ :=
  ContMDiffWithinAt.innerSL_bundle hσ

theorem ContMDiffOn.innerSL_bundle
    (hσ : ContMDiffOn J (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) s) :
    ContMDiffOn J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) s :=
  fun p hp => (hσ p hp).innerSL_bundle

theorem ContMDiff.innerSL_bundle
    (hσ : ContMDiff J (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V))) :
    ContMDiff J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) :=
  fun p => (hσ p).innerSL_bundle

end ContMDiff

section MDifferentiable

variable [IsContMDiffRiemannianBundle I 1 F V]

theorem MDifferentiableWithinAt.innerSL_bundle
    (hσ : MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F))
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) s p₀) :
    MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) s p₀ := by
  obtain ⟨g, hg, heq⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I 1 F V).exists_contMDiff
  have hb := ((mdifferentiableWithinAt_totalSpace (F := F) I _).mp hσ).1
  have hgc : MDifferentiableWithinAt J (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ))
      (fun p => (⟨b p, g (b p)⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] V x →L[ℝ] ℝ))) s p₀ :=
    ((hg (b p₀)).mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt p₀ hb
  have h := hgc.clm_bundle_apply (F₂ := F →L[ℝ] ℝ)
    (E₂ := fun x => V x →L[ℝ] ℝ) hσ
  convert h using 1
  funext p
  congr 1
  ext w
  exact heq (b p) (σ p) w

theorem MDifferentiableAt.innerSL_bundle
    (hσ : MDifferentiableAt J (I.prod 𝓘(ℝ, F))
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) p₀) :
    MDifferentiableAt J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) p₀ :=
  MDifferentiableWithinAt.innerSL_bundle hσ

theorem MDifferentiableOn.innerSL_bundle
    (hσ : MDifferentiableOn J (I.prod 𝓘(ℝ, F))
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V)) s) :
    MDifferentiableOn J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) s :=
  fun p hp => (hσ p hp).innerSL_bundle

theorem MDifferentiable.innerSL_bundle
    (hσ : MDifferentiable J (I.prod 𝓘(ℝ, F))
      (fun p => (⟨b p, σ p⟩ : TotalSpace F V))) :
    MDifferentiable J (I.prod 𝓘(ℝ, F →L[ℝ] ℝ))
      (fun p => (⟨b p, innerSL ℝ (σ p)⟩ : TotalSpace (F →L[ℝ] ℝ)
        (fun x => V x →L[ℝ] ℝ))) :=
  fun p => (hσ p).innerSL_bundle

end MDifferentiable
end
-- ====== end DifferentialGeometry/Geometry/Metric/BundleMusical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorPowerMusicalBundle.lean ======
section


noncomputable section

open scoped Bundle Manifold ContDiff RealInnerProductSpace Topology

namespace exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def dualToAlternating (k : ℕ) :
    ((⋀[ℝ]^k E) →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ := by
  let : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.complete ℝ _
  exact (musicalEquiv k).toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ (⋀[ℝ]^k E)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem dualToAlternating_apply (k : ℕ)
    (a : (⋀[ℝ]^k E) →L[ℝ] ℝ) (v : Fin k → E) :
    dualToAlternating k a v = a (ιMulti ℝ k v) := by
  let : CompleteSpace (⋀[ℝ]^k E) := FiniteDimensional.complete ℝ _
  change musicalEquiv k ((InnerProductSpace.toDual ℝ (⋀[ℝ]^k E)).symm a) v = _
  rw [musicalEquiv_apply, InnerProductSpace.toDual_symm_apply]

end exteriorPower

namespace Bundle.ExteriorPower

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem musicalEquiv_inCoordinates (k : ℕ) (x y : B)
    (hy : y ∈ (trivializationAt F V x).baseSet) (u : ⋀[ℝ]^k (V y)) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) x
        ⟨y, exteriorPower.musicalEquiv k u⟩).2 =
      exteriorPower.dualToAlternating k
        ((trivializationAt ((⋀[ℝ]^k F) →L[ℝ] ℝ)
          (fun x => (⋀[ℝ]^k (V x)) →L[ℝ] ℝ) x ⟨y, innerSL ℝ u⟩).2) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply, hom_trivializationAt_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [exteriorPower.dualToAlternating_apply]
  simp only [ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  change (trivializationAt ℝ (Bundle.Trivial B ℝ) x).continuousLinearMapAt ℝ y
      (exteriorPower.musicalEquiv k u
        (fun i => (trivializationAt F V x).symmL ℝ y (v i))) = _
  apply congrArg ((trivializationAt ℝ (Bundle.Trivial B ℝ) x).continuousLinearMapAt ℝ y)
  rw [exteriorPower.musicalEquiv_apply]
  change ⟪u, _⟫ = ⟪u, _⟫
  congr 1
  rw [Trivialization.symmL_apply _ (show y ∈
      (trivializationAt (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) x).baseSet from hy),
    trivializationAt_eq F V k x,
    trivialization_symm_apply F V k (trivializationAt F V x) hy,
    exteriorPower.map_apply_ιMulti]
  rfl

variable
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  [IsContMDiffRiemannianBundle IB n F V]

theorem contMDiff_musicalEquiv_map (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) (IB.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun p : TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) =>
        (⟨p.1, exteriorPower.musicalEquiv k p.2⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  let := isContMDiffRiemannianBundle (IB := IB) (n := n) F V k
  have hdual := (contMDiff_id :
    ContMDiff (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) n
      (fun p : TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) => p)).innerSL_bundle
  intro p
  have hd := hdual p
  rw [contMDiffAt_totalSpace] at hd ⊢
  refine ⟨hd.1, ?_⟩
  have hL : ContMDiff 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] ℝ) 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ) n
      (exteriorPower.dualToAlternating (E := F) k) :=
    (exteriorPower.dualToAlternating (E := F) k).contMDiff
  have h := hL.contMDiffAt.comp p hd.2
  apply h.congr_of_eventuallyEq
  let e := trivializationAt F V p.1
  have hx : p.1 ∈ e.baseSet := mem_baseSet_trivializationAt F V p.1
  have hbase := hd.1.continuousAt (e.open_baseSet.mem_nhds hx)
  filter_upwards [hbase] with q hq
  exact musicalEquiv_inCoordinates F V k p.1 q.1 hq q.2

theorem contMDiff_musicalEquiv (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff IB (IB.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] F [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun x => (⟨x, (exteriorPower.musicalEquiv (E := V x) k).toContinuousLinearMap⟩ :
        TotalSpace ((⋀[ℝ]^k F) →L[ℝ] F [⋀^Fin k]→L[ℝ] ℝ)
          (fun x => (⋀[ℝ]^k (V x)) →L[ℝ] V x [⋀^Fin k]→L[ℝ] ℝ))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  exact ContMDiff.clm_bundle_of_map (contMDiff_musicalEquiv_map F V k)

theorem contMDiff_musicalEquiv_symm (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k F)) n
      (fun x => (⟨x, (exteriorPower.musicalEquiv (E := V x) k).symm.toContinuousLinearMap⟩ :
        TotalSpace ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k F)
          (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k (V x)))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  let : CompleteSpace (⋀[ℝ]^k F) := FiniteDimensional.complete ℝ _
  have h := (contMDiff_musicalEquiv (IB := IB) (n := n) F V k).clm_bundle_inverse
    (fun _ => ContinuousLinearMap.isInvertible_equiv)
  simpa using h

theorem contMDiff_musicalEquiv_symm_map (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff (IB.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ)) (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) n
      (fun p : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) =>
        (⟨p.1, (exteriorPower.musicalEquiv k).symm p.2⟩ :
          TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  exact (contMDiff_musicalEquiv_symm F V k).clm_bundle_map

end Bundle.ExteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorPowerMusicalBundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorPower.lean ======
section


noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]

private instance alternatingFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ F)).finiteDimensional_of_finite

theorem IsMetricCompatible.exteriorPower_musicalEquiv
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ)
    (u : ∀ x, ⋀[ℝ]^k (V x)) (x : M) (X : TangentSpace I x) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    MDifferentiableAt I (I.prod 𝓘(ℝ, ⋀[ℝ]^k F))
      (fun y => (⟨y, u y⟩ : TotalSpace (⋀[ℝ]^k F) (fun z => ⋀[ℝ]^k (V z)))) x →
      _root_.exteriorPower.musicalEquiv k (cov.exteriorPower k u x X) =
        CovariantDerivative.alternating cov k
          (fun y => _root_.exteriorPower.musicalEquiv k (u y)) x X := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  intro hu
  classical
  have hmus := Bundle.ExteriorPower.contMDiff_musicalEquiv_map (IB := I) (n := 1) F V k
  have hmu := (hmus.mdifferentiableAt one_ne_zero).comp x hu
  have heval := Bundle.ExteriorPower.contMDiff_alternatingDualEquiv_map (IB := I) F V k 1
  have heu := (heval.mdifferentiableAt one_ne_zero).comp x hu
  have hc : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  apply (_root_.exteriorPower.musicalEquiv k).symm.injective
  apply ext_inner_right ℝ
  intro w
  apply mul_left_cancel₀ hc
  let a := _root_.exteriorPower.musicalEquiv k w
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := F [⋀^Fin k]→L[ℝ] ℝ)
    (V := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ))
    (n := (⊤ : ℕ∞)) x a
  have hg := hcov.alternating_mvfderiv_inner k hmu A.mdifferentiableAt X
  have hfun : (fun y => (alternatingRiemannianMetric (F := F) V k).inner y
      (_root_.exteriorPower.musicalEquiv k (u y)) (A y)) =
      (fun y => (k.factorial : ℝ) * _root_.exteriorPower.alternatingDualEquiv k (u y) (A y)) := by
    funext y
    exact alternatingRiemannianMetric_musicalEquiv_left V k y (u y) (A y)
  have hderiv := congrArg (fun f : M → ℝ => mfderiv I 𝓘(ℝ, ℝ) f x X) hfun
  have hg := hderiv.symm.trans hg
  have hgterm := alternatingRiemannianMetric_musicalEquiv_left (F := F) V k x (u x)
    (CovariantDerivative.alternating cov k A x X)
  have hg := hg.trans (congrArg (fun z : ℝ =>
    (alternatingRiemannianMetric (F := F) V k).inner x
      (CovariantDerivative.alternating cov k
        (fun y => _root_.exteriorPower.musicalEquiv k (u y)) x X) (A x) + z) hgterm)
  have heua : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => _root_.exteriorPower.alternatingDualEquiv k (u y) (A y)) x := by
    have h := heu.clm_bundle_apply A.mdifferentiableAt
    simp only [mdifferentiableAt_totalSpace] at h
    exact h.2
  have hd := mvfderiv_smul (I := I) (a := fun _ : M => (k.factorial : ℝ))
    (mdifferentiableAt_const (c := (k.factorial : ℝ))) heua
  simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hd
  change mvfderiv (I := I)
      (fun y => (k.factorial : ℝ) * _root_.exteriorPower.alternatingDualEquiv k (u y) (A y)) x =
    (k.factorial : ℝ) • mvfderiv (I := I)
      (fun y => _root_.exteriorPower.alternatingDualEquiv k (u y) (A y)) x at hd
  change mvfderiv (I := I)
      (fun y => (k.factorial : ℝ) * _root_.exteriorPower.alternatingDualEquiv k (u y) (A y)) x X =
    (alternatingRiemannianMetric (F := F) V k).inner x
      (CovariantDerivative.alternating cov k
        (fun y => _root_.exteriorPower.musicalEquiv k (u y)) x X) (A x) +
      (k.factorial : ℝ) * _root_.exteriorPower.alternatingDualEquiv k (u x)
        (CovariantDerivative.alternating cov k A x X) at hg
  rw [hd, smul_apply, smul_eq_mul] at hg
  have hp := alternatingRiemannianMetric_musicalEquiv_left (F := F) V k x
    (cov.exteriorPower k u x X) (A x)
  rw [exteriorPower_alternatingDualEquiv_apply cov k u A x X A.mdifferentiableAt hu] at hp
  have hpair : (alternatingRiemannianMetric (F := F) V k).inner x
      (_root_.exteriorPower.musicalEquiv k (cov.exteriorPower k u x X)) (A x) =
    (alternatingRiemannianMetric (F := F) V k).inner x
      (CovariantDerivative.alternating cov k
        (fun y => _root_.exteriorPower.musicalEquiv k (u y)) x X) (A x) := by
    linear_combination hp + hg
  rw [alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner,
    alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner, hA] at hpair
  simpa only [a, ContinuousLinearEquiv.symm_apply_apply] using hpair

theorem IsMetricCompatible.exteriorPower_musicalEquiv_symm
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ)
    (a : ∀ x, V x [⋀^Fin k]→L[ℝ] ℝ) (x : M) (X : TangentSpace I x)
    (ha : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) x) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    cov.exteriorPower k (fun y => (_root_.exteriorPower.musicalEquiv k).symm (a y)) x X =
      (_root_.exteriorPower.musicalEquiv k).symm (CovariantDerivative.alternating cov k a x X) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  have hm := Bundle.ExteriorPower.contMDiff_musicalEquiv_symm_map (IB := I) (n := 1) F V k
  have hu := (hm.mdifferentiableAt one_ne_zero).comp x ha
  have h := hcov.exteriorPower_musicalEquiv k
    (fun y => (_root_.exteriorPower.musicalEquiv k).symm (a y)) x X hu
  apply (_root_.exteriorPower.musicalEquiv k).injective
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

theorem IsMetricCompatible.exteriorPower
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) (k : ℕ) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := 1) F V k
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := 1) F V k
    (cov.exteriorPower k).IsMetricCompatible := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := 1) F V k
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := 1) F V k
  apply (isMetricCompatible_iff _).mpr
  intro x X σ τ _ hσ hτ
  have hm := Bundle.ExteriorPower.contMDiff_musicalEquiv_map (IB := I) (n := 1) F V k
  have hmσ := (hm.mdifferentiableAt one_ne_zero).comp x hσ
  have hmτ := (hm.mdifferentiableAt one_ne_zero).comp x hτ
  have hg := hcov.alternating_mvfderiv_inner k hmσ hmτ (X x)
  have hinner (y : M) (v w : ⋀[ℝ]^k (V y)) :
      (alternatingRiemannianMetric (F := F) V k).inner y
        (_root_.exteriorPower.musicalEquiv k v) (_root_.exteriorPower.musicalEquiv k w) =
          (k.factorial : ℝ) * inner ℝ v w := by
    rw [alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hfun : (fun y => (alternatingRiemannianMetric (F := F) V k).inner y
      (_root_.exteriorPower.musicalEquiv k (σ y)) (_root_.exteriorPower.musicalEquiv k (τ y))) =
      (fun y => (k.factorial : ℝ) * inner ℝ (σ y) (τ y)) := by
    funext y
    exact hinner y (σ y) (τ y)
  have hderiv := congrArg (fun f : M → ℝ => mfderiv I 𝓘(ℝ, ℝ) f x (X x)) hfun
  have hg := hderiv.symm.trans hg
  have hDσ := hcov.exteriorPower_musicalEquiv k σ x (X x) hσ
  have hDτ := hcov.exteriorPower_musicalEquiv k τ x (X x) hτ
  have hterms : (alternatingRiemannianMetric (F := F) V k).inner x
      (CovariantDerivative.alternating cov k
        (fun y => _root_.exteriorPower.musicalEquiv k (σ y)) x (X x))
      (_root_.exteriorPower.musicalEquiv k (τ x)) +
      (alternatingRiemannianMetric (F := F) V k).inner x
        (_root_.exteriorPower.musicalEquiv k (σ x))
        (CovariantDerivative.alternating cov k
          (fun y => _root_.exteriorPower.musicalEquiv k (τ y)) x (X x)) =
      (k.factorial : ℝ) * inner ℝ (cov.exteriorPower k σ x (X x)) (τ x) +
        (k.factorial : ℝ) * inner ℝ (σ x) (cov.exteriorPower k τ x (X x)) := by
    exact congrArg₂ (fun v w =>
      (alternatingRiemannianMetric (F := F) V k).inner x v
        (_root_.exteriorPower.musicalEquiv k (τ x)) +
      (alternatingRiemannianMetric (F := F) V k).inner x
        (_root_.exteriorPower.musicalEquiv k (σ x)) w) hDσ.symm hDτ.symm |>.trans
      (congrArg₂ (· + ·) (hinner x (cov.exteriorPower k σ x (X x)) (τ x))
        (hinner x (σ x) (cov.exteriorPower k τ x (X x))))
  have hg := hg.trans hterms
  have hd := mvfderiv_smul (I := I) (a := fun _ : M => (k.factorial : ℝ))
    (mdifferentiableAt_const (c := (k.factorial : ℝ))) (hσ.inner_bundle hτ)
  simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hd
  change mvfderiv (I := I) (fun y => (k.factorial : ℝ) * inner ℝ (σ y) (τ y)) x =
    (k.factorial : ℝ) • mvfderiv (I := I) (fun y => inner ℝ (σ y) (τ y)) x at hd
  change mvfderiv (I := I) (fun y => (k.factorial : ℝ) * inner ℝ (σ y) (τ y)) x (X x) =
    (k.factorial : ℝ) * inner ℝ (cov.exteriorPower k σ x (X x)) (τ x) +
      (k.factorial : ℝ) * inner ℝ (σ x) (cov.exteriorPower k τ x (X x)) at hg
  rw [hd, smul_apply, smul_eq_mul, ← mul_add] at hg
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero) hg

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/ExteriorPower.lean ======
