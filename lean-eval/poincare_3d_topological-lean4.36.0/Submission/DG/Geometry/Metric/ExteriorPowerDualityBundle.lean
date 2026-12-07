-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/BundleAlternating.lean, DifferentialGeometry/Geometry/Metric/ExteriorPowerDuality.lean, DifferentialGeometry/Geometry/Metric/ExteriorPowerDualityBundle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Metric.ExteriorPowerSmooth
import Submission.DG.Tensor.Alternating.BundleMaps
import Submission.DG.Tensor.Alternating.Coordinates.Basis
import Submission.DG.Geometry.Metric.ExteriorPowerBundle
import Submission.DG.Analysis.InnerProductSpace.HilbertSchmidt
import Submission.DG.Tensor.Alternating.Bundle.Defs
import Submission.DG.Bundle.Hom.Regularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/BundleAlternating.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private def alternatingToMultilinear (k : ℕ) (x : B) :
    (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] Bundle.continuousMultilinearMap ℝ k F V x :=
  (Bundle.continuousMultilinearMap.fiberContinuousLinearEquiv (F := F) k x).symm.toContinuousLinearMap.comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

def alternatingRiemannianMetric (k : ℕ) :
    RiemannianMetric (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) where
  inner x := (ContinuousLinearMap.precomp ℝ (alternatingToMultilinear V k x)).comp
    (((multilinearRiemannianMetric V k).inner x).comp (alternatingToMultilinear V k x))
  symm x a b := (multilinearRiemannianMetric V k).symm x _ _
  pos x a ha := (multilinearRiemannianMetric V k).pos x _ (by
    intro h
    apply ha
    exact ContinuousAlternatingMap.toContinuousMultilinearMap_injective h)
  continuousAt x := by
    have hg : ContinuousAt
        (fun T => (multilinearRiemannianMetric (F := F) V k).inner x T T)
        (alternatingToMultilinear (F := F) V k x 0) := by
      simpa only [map_zero] using (multilinearRiemannianMetric (F := F) V k).continuousAt x
    exact hg.comp (alternatingToMultilinear V k x).continuous.continuousAt
  isVonNBounded x := by
    let p : Bundle.continuousMultilinearMap ℝ k F V x →L[ℝ] V x [⋀^Fin k]→L[ℝ] ℝ :=
      ContinuousMultilinearMap.alternatizationCLM.comp
        (Bundle.continuousMultilinearMap.fiberContinuousLinearEquiv (F := F) k x).toContinuousLinearMap
    apply ((multilinearRiemannianMetric V k).isVonNBounded x).image p |>.subset
    intro a ha
    refine ⟨a.toContinuousMultilinearMap, ha, ?_⟩
    exact ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap a

@[simp]
theorem alternatingRiemannianMetric_inner (k : ℕ) (x : B)
    (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingRiemannianMetric (F := F) V k).inner x a b =
      (multilinearRiemannianMetric (F := F) V k).inner x
        a.toContinuousMultilinearMap b.toContinuousMultilinearMap := rfl

theorem alternatingRiemannianMetric_inner_eq_sum {ι : Type*} [Fintype ι]
    (k : ℕ) (x : B) (e : OrthonormalBasis ι ℝ (V x))
    (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingRiemannianMetric (F := F) V k).inner x a b =
      ∑ j : Fin k → ι, a (fun i => e (j i)) * b (fun i => e (j i)) :=
  multilinearRiemannianMetric_inner_eq_sum V k x e _ _

theorem alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner
    (k : ℕ) (x : B) (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (alternatingRiemannianMetric (F := F) V k).inner x a b =
      (k.factorial : ℝ) * inner ℝ ((exteriorPower.musicalEquiv k).symm a)
        ((exteriorPower.musicalEquiv k).symm b) := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  rw [alternatingRiemannianMetric_inner_eq_sum V k x (stdOrthonormalBasis ℝ (V x))]
  exact exteriorPower.sum_mul_eq_factorial_mul_inner k (stdOrthonormalBasis ℝ (V x)) a b

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  [IsContMDiffRiemannianBundle IB n F V]

theorem contMDiff_alternatingRiemannianMetric_inner (k : ℕ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) n
      (fun x => (⟨x, (alternatingRiemannianMetric (F := F) V k).inner x⟩ :
        TotalSpace ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
          (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ))) := by
  let _ : FiniteDimensional ℝ (F [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
      (Module.finBasis ℝ F)).finiteDimensional_of_finite
  let _ : RiemannianBundle (Bundle.continuousMultilinearMap ℝ k F V) :=
    ⟨multilinearRiemannianMetric V k⟩
  let tensorNorm : ∀ x, NormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
    fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousMultilinearMap ℝ k F V) x
  let _ : ∀ x, SeminormedAddCommGroup (Bundle.continuousMultilinearMap ℝ k F V x) :=
    fun x => (tensorNorm x).toSeminormedAddCommGroup
  let _ : ∀ x, InnerProductSpace ℝ (Bundle.continuousMultilinearMap ℝ k F V x) :=
    fun x => Bundle.instInnerProductSpaceReal (E := Bundle.continuousMultilinearMap ℝ k F V) x
  have hi : ContMDiff IB
      (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)) n
      (fun x => (⟨x, alternatingToMultilinear V k x⟩ : TotalSpace
        ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
          (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
            Bundle.continuousMultilinearMap ℝ k F V x))) :=
    ContMDiff.clm_bundle_of_map (ContMDiff.alternating_bundle_toMultilinear contMDiff_id)
  have h := (contMDiff_multilinearRiemannianMetric_inner V k).clm_bundle_bilinearComp
    (F₁ := ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ)
    (F₂ := ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ) (F₃ := ℝ)
    (F₄ := F [⋀^Fin k]→L[ℝ] ℝ) (F₅ := F [⋀^Fin k]→L[ℝ] ℝ)
    (U₁ := Bundle.continuousMultilinearMap ℝ k F V)
    (U₂ := Bundle.continuousMultilinearMap ℝ k F V) (U₃ := Bundle.Trivial B ℝ)
    (U₄ := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ))
    (U₅ := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) hi hi
  exact h.congr fun x => by
    apply TotalSpace.mk_inj.mpr
    ext a b
    rfl

def alternatingContMDiffRiemannianMetric (k : ℕ) :
    ContMDiffRiemannianMetric IB n (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) where
  inner := (alternatingRiemannianMetric V k).inner
  symm := (alternatingRiemannianMetric V k).symm
  pos := (alternatingRiemannianMetric V k).pos
  isVonNBounded := (alternatingRiemannianMetric V k).isVonNBounded
  contMDiff := contMDiff_alternatingRiemannianMetric_inner V k

@[simp]
theorem alternatingContMDiffRiemannianMetric_toRiemannianMetric (k : ℕ) :
    (alternatingContMDiffRiemannianMetric (IB := IB) (n := n) (F := F) V k).toRiemannianMetric =
      alternatingRiemannianMetric V k := rfl

end Bundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/BundleAlternating.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorPowerDuality.lean ======
section


noncomputable section

open scoped Bundle Manifold ContDiff RealInnerProductSpace Topology

namespace exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private instance alternatingFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def evaluationLinearMap (k : ℕ) :
    (⋀[ℝ]^k E) →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  (alternatingMapLinearEquiv.toLinearMap.comp
    (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ))).flip

private theorem evaluationLinearMap_injective (k : ℕ) :
    Function.Injective (evaluationLinearMap (E := E) k) := by
  intro u v h
  have heq (w : ⋀[ℝ]^k E) : ⟪w, u⟫ = ⟪w, v⟫ := by
    have ht := LinearMap.congr_fun h (musicalEquiv k w)
    change alternatingMapLinearEquiv (musicalEquiv k w).toAlternatingMap u =
      alternatingMapLinearEquiv (musicalEquiv k w).toAlternatingMap v at ht
    simpa only [alternatingMapLinearEquiv_musicalEquiv] using ht
  exact ext_inner_left ℝ heq

def alternatingDualEquiv (k : ℕ) :
    (⋀[ℝ]^k E) ≃L[ℝ] ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let L := (LinearEquiv.ofInjectiveOfFinrankEq (evaluationLinearMap (E := E) k)
    (evaluationLinearMap_injective (E := E) k) (by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one,
        ContinuousAlternatingMap.finrank_continuousAlternatingMap, exteriorPower.finrank_eq])).trans
      LinearMap.toContinuousLinearMap
  exact L.toContinuousLinearEquiv

theorem alternatingDualEquiv_apply (k : ℕ) (u : ⋀[ℝ]^k E) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingDualEquiv k u a = alternatingMapLinearEquiv a.toAlternatingMap u := rfl

theorem alternatingDualEquiv_ιMulti_apply (k : ℕ) (u : Fin k → E)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) : alternatingDualEquiv k (ιMulti ℝ k u) a = a u :=
  alternatingMapLinearEquiv_apply_ιMulti _ u

theorem alternatingDualEquiv_map_apply
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (k : ℕ) (f : E →L[ℝ] F) (u : ⋀[ℝ]^k E) (a : F [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingDualEquiv k (map k f.toLinearMap u) a =
      alternatingDualEquiv k u (a.compContinuousLinearMap f) := by
  have h : (alternatingMapLinearEquiv a.toAlternatingMap).comp (map k f.toLinearMap) =
      alternatingMapLinearEquiv (a.compContinuousLinearMap f).toAlternatingMap := by
    apply linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      map_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  exact LinearMap.congr_fun h u

end exteriorPower

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem alternatingRiemannianMetric_musicalEquiv_left (k : ℕ) (x : B)
    (u : ⋀[ℝ]^k (V x)) (a : V x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (alternatingRiemannianMetric (F := F) V k).inner x (exteriorPower.musicalEquiv k u) a =
      (k.factorial : ℝ) * exteriorPower.alternatingDualEquiv k u a := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  rw [alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner,
    ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  rw [real_inner_comm, exteriorPower.alternatingDualEquiv_apply]
  have h := exteriorPower.alternatingMapLinearEquiv_musicalEquiv k
    ((exteriorPower.musicalEquiv k).symm a) u
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm


theorem hilbertSchmidtInner_musicalEquiv_conjugate (k : ℕ) (x : B) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI : RiemannianBundle
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) :=
      ⟨alternatingRiemannianMetric (F := F) V k⟩
    letI alternatingNorm : ∀ y, NormedAddCommGroup (V y [⋀^Fin k]→L[ℝ] ℝ) :=
      fun y => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) y
    letI : ∀ y, SeminormedAddCommGroup (V y [⋀^Fin k]→L[ℝ] ℝ) :=
      fun y => (alternatingNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y [⋀^Fin k]→L[ℝ] ℝ) :=
      fun y => Bundle.instInnerProductSpaceReal
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) y
    let e := exteriorPower.musicalEquiv (E := V x) k
    ∀ A C : (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x),
      @ContinuousLinearMap.hilbertSchmidtInner _ _ (alternatingNorm x) _ _ (alternatingNorm x) _
          (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap))
          (e.toContinuousLinearMap.comp (C.comp e.symm.toContinuousLinearMap)) =
        ContinuousLinearMap.hilbertSchmidtInner A C := by
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let : RiemannianBundle
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) :=
    ⟨alternatingRiemannianMetric (F := F) V k⟩
  let alternatingNorm : ∀ y, NormedAddCommGroup (V y [⋀^Fin k]→L[ℝ] ℝ) :=
    fun y => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) y
  let : ∀ y, SeminormedAddCommGroup (V y [⋀^Fin k]→L[ℝ] ℝ) :=
    fun y => (alternatingNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y [⋀^Fin k]→L[ℝ] ℝ) :=
    fun y => Bundle.instInnerProductSpaceReal
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) y
  let : FiniteDimensional ℝ (V x [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
      (Module.finBasis ℝ (V x))).finiteDimensional_of_finite
  dsimp only
  intro A C
  have hinner (u v : ⋀[ℝ]^k (V x)) :
      @inner ℝ _ (by infer_instance : Inner ℝ (V x [⋀^Fin k]→L[ℝ] ℝ))
        (exteriorPower.musicalEquiv k u) (exteriorPower.musicalEquiv k v) =
        (k.factorial : ℝ) * inner ℝ u v := by
    change (alternatingRiemannianMetric (F := F) V k).inner x
      (exteriorPower.musicalEquiv k u) (exteriorPower.musicalEquiv k v) = _
    rw [alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact @ContinuousLinearMap.hilbertSchmidtInner_conjugate_of_inner_eq_mul
    (⋀[ℝ]^k (V x)) (V x [⋀^Fin k]→L[ℝ] ℝ) _ _ _ (alternatingNorm x) _ _
    (exteriorPower.musicalEquiv k) (k.factorial : ℝ) (Nat.cast_pos.mpr k.factorial_pos)
    hinner A C

end Bundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorPowerDuality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ExteriorPowerDualityBundle.lean ======
section


noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff Topology

namespace Bundle.ExteriorPower

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [FiniteDimensional ℝ F] in
private theorem alternating_symmL_apply (k : ℕ) (x y : B)
    (hy : y ∈ (trivializationAt F V x).baseSet) (a : F [⋀^Fin k]→L[ℝ] ℝ) :
    (trivializationAt (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) x).symmL ℝ y a =
      a.compContinuousLinearMap ((trivializationAt F V x).continuousLinearMapAt ℝ y) := by
  rw [Trivialization.symmL_apply _ (by simpa using hy)]
  change (Pretrivialization.continuousAlternatingMap ℝ (Fin k)
    (trivializationAt F V x) (trivializationAt ℝ (Bundle.Trivial B ℝ) x)).symm y a = _
  rw [Pretrivialization.continuousAlternatingMap_symm_apply' ⟨hy, by simp⟩]
  ext v
  simp

private theorem alternatingDualEquiv_inCoordinates (k : ℕ) (x y : B)
    (hy : y ∈ (trivializationAt F V x).baseSet) (u : ⋀[ℝ]^k (V y)) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    (trivializationAt ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) x
        ⟨y, exteriorPower.alternatingDualEquiv k u⟩).2 =
      exteriorPower.alternatingDualEquiv k
        ((trivializationAt (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) x ⟨y, u⟩).2) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  rw [hom_trivializationAt_apply, trivializationAt_eq F V k x,
    trivialization_apply F V k (trivializationAt F V x) y u]
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [alternating_symmL_apply F V k x y hy]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp)]
  exact (exteriorPower.alternatingDualEquiv_map_apply k
    ((trivializationAt F V x).continuousLinearMapAt ℝ y) u a).symm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B]

theorem mdifferentiableAt_ιMulti (k : ℕ) (Y : Fin k → ∀ x, V x) {x : B}
    (hY : ∀ i, MDifferentiableAt IB (IB.prod 𝓘(ℝ, F))
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F))
      (fun y => (⟨y, exteriorPower.ιMulti ℝ k (fun i => Y i y)⟩ :
        TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)))) x := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  rw [mdifferentiableAt_section]
  have hYc := fun i => (mdifferentiableAt_section _ _).mp (hY i)
  have hpi : MDifferentiableAt IB 𝓘(ℝ, Fin k → F)
      (fun y i => (trivializationAt F V x ⟨y, Y i y⟩).2) x := by
    simpa only [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff,
      continuousWithinAt_pi, differentiableWithinAt_pi, forall_and,
      extChartAt_model_space_eq_id, Function.comp_def, PartialEquiv.refl_coe, id] using hYc
  have h := Differentiable.comp_mdifferentiableAt
    ((exteriorPower.contDiff_ιMulti (E := F) k 1).differentiable one_ne_zero) hpi
  apply h.congr_of_eventuallyEq
  let e := trivializationAt F V x
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)] with y hy
  rw [trivializationAt_eq F V k x, trivialization_apply,
    exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℝ k
      (fun i => e.continuousLinearMapAt ℝ y (Y i y)) =
    exteriorPower.ιMulti ℝ k (fun i => (e ⟨y, Y i y⟩).2)
  apply congrArg (exteriorPower.ιMulti ℝ k)
  funext i
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy (Y i y)

theorem contMDiff_alternatingDualEquiv_map (k : ℕ) (n : ℕ∞ω) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) n
      (fun p : TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) =>
        (⟨p.1, exteriorPower.alternatingDualEquiv k p.2⟩ :
          TotalSpace ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
            (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  intro p
  have hd := (contMDiffAt_id :
    ContMDiffAt (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) n
      (fun q : TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)) => q) p)
  rw [contMDiffAt_totalSpace] at hd ⊢
  refine ⟨hd.1, ?_⟩
  have hL : ContMDiff 𝓘(ℝ, ⋀[ℝ]^k F) 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) n
      (exteriorPower.alternatingDualEquiv (E := F) k) :=
    (exteriorPower.alternatingDualEquiv (E := F) k).contDiff.contMDiff
  have h := hL.contMDiffAt.comp p hd.2
  apply h.congr_of_eventuallyEq
  let e := trivializationAt F V p.1
  have hx : p.1 ∈ e.baseSet := mem_baseSet_trivializationAt F V p.1
  have hbase := hd.1.continuousAt (e.open_baseSet.mem_nhds hx)
  filter_upwards [hbase] with q hq
  exact alternatingDualEquiv_inCoordinates F V k p.1 q.1 hq q.2

theorem contMDiff_alternatingDualEquiv (k : ℕ) (n : ℕ∞ω) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff IB (IB.prod 𝓘(ℝ, (⋀[ℝ]^k F) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) n
      (fun x => (⟨x, (exteriorPower.alternatingDualEquiv (E := V x) k).toContinuousLinearMap⟩ :
        TotalSpace ((⋀[ℝ]^k F) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
          (fun x => (⋀[ℝ]^k (V x)) →L[ℝ] (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  exact ContMDiff.clm_bundle_of_map (contMDiff_alternatingDualEquiv_map F V k n)

theorem contMDiff_alternatingDualEquiv_symm (k : ℕ) (n : ℕ∞ω) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff IB (IB.prod 𝓘(ℝ, ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k F)) n
      (fun x => (⟨x, (exteriorPower.alternatingDualEquiv (E := V x) k).symm.toContinuousLinearMap⟩ :
        TotalSpace (((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k F)
          (fun x => ((V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] ⋀[ℝ]^k (V x)))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  let : CompleteSpace (⋀[ℝ]^k F) := FiniteDimensional.complete ℝ _
  have h := (contMDiff_alternatingDualEquiv (IB := IB) F V k n).clm_bundle_inverse
    (fun _ => ContinuousLinearMap.isInvertible_equiv)
  simpa only [ContinuousLinearMap.inverse_equiv] using h

theorem contMDiff_alternatingDualEquiv_symm_map (k : ℕ) (n : ℕ∞ω) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := totalSpaceTopology F V k
    letI := fiberBundle F V k
    letI := vector_bundle F V k
    ContMDiff (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) (IB.prod 𝓘(ℝ, ⋀[ℝ]^k F)) n
      (fun p : TotalSpace ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
        (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =>
        (⟨p.1, (exteriorPower.alternatingDualEquiv k).symm p.2⟩ :
          TotalSpace (⋀[ℝ]^k F) (fun x => ⋀[ℝ]^k (V x)))) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := totalSpaceTopology F V k
  let := fiberBundle F V k
  let := vector_bundle F V k
  exact (contMDiff_alternatingDualEquiv_symm F V k n).clm_bundle_map

end Bundle.ExteriorPower
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ExteriorPowerDualityBundle.lean ======
