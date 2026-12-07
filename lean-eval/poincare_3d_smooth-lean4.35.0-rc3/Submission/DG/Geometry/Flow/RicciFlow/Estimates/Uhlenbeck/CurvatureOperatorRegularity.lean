-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/JointRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.CoordinateRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Geometry.Coordinates.Frame.Chart
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorSmooth
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric
import Submission.DG.Tensor.Multilinear.BundleComp

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/JointRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

private theorem rm04_chart_contMDiffAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M)
    (K : Fin 4 → Fin (Module.finrank ℝ E)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => S.base.rm04 q.1 q.2
        (fun a : Fin 4 => chartBasisVecFiber (I := I) x (K a) q.2)) (t, x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨a, b, ⟨hat, htb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (D.regular_isOpen.mem_nhds ht)
  obtain ⟨c, hac, hct⟩ := exists_between hat
  let D' := RealTimeInterval.closedOpen c b (hct.trans htb)
  have hcar : D'.carrier ⊆ D.carrier := by
    intro s hs
    exact D.regular_subset (hab ⟨hac.trans_le hs.1, hs.2⟩)
  have hreg : D'.regular ⊆ D.regular := by
    intro s hs
    exact hab ⟨hac.trans hs.1, hs.2⟩
  have hS' : IsSolutionOn (S.timeRestrict D') := isSolutionOn_timeRestrict hS hcar hreg
  exact coordRmSmoothInf (I := I) hS' x ⟨t, hct, htb⟩ x
    (self_mem_chartLeviCivitaGoodSet (I := I) x) K

theorem rm04_contMDiffOn_regular_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, S.base.rm04 p.1 p.2⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I : M → Type _))))
      (D.regular ×ˢ (Set.univ : Set M)) := by
  intro p hp
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let B := continuousMultilinearMapBasis (chartModelBasis E) 4
  let f := fun q : ℝ × M =>
    (trivializationAt (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
      (Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I)) p.2
      ⟨q.2, S.base.rm04 q.1 q.2⟩).2
  change ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I)
    𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ∞ f
      (D.regular ×ˢ (Set.univ : Set M)) p
  rw [show f = fun q => B.equivFun.symm (B.equivFun (f q)) from
    funext fun q => (B.equivFun.symm_apply_apply (f q)).symm]
  refine B.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p ?_
  refine contMDiffWithinAt_pi_space.mpr fun K => ?_
  change ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun q => B.repr (f q) K) (D.regular ×ˢ (Set.univ : Set M)) p
  simp only [B, continuousMultilinearMap_basis_repr]
  change ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun q : ℝ × M => S.base.rm04 q.1 q.2
      (fun a : Fin 4 => chartBasisVecFiber (I := I) p.2 (K a) q.2))
    (D.regular ×ˢ (Set.univ : Set M)) p
  exact (rm04_chart_contMDiffAt_of_solution S hS hp.1 p.2 K).contMDiffWithinAt

omit [I.Boundaryless] in
theorem rm04_continuousOn_carrier_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) :
    ContinuousOn
      (fun p : ℝ × M => (⟨p.2, S.base.rm04 p.1 p.2⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I : M → Type _))))
      (D.carrier ×ˢ (Set.univ : Set M)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hS.rm04Cont.comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => p.property.1).prodMk
      (continuous_snd.comp continuous_subtype_val))

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/JointRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
    [I.Boundaryless] in
private theorem riemann_pullback_isAlgCurvForm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    (ι : V x ≃L[ℝ] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (S.base.rm04 t x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
  change IsAlgCurvForm (fun a b c d => S.base.rm04 t x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

theorem traceNormalizedCurvatureEndomorphism_pullback_contMDiffOnSpacetimeEndomorphism
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞)
      (fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
        (riemann_pullback_isAlgCurvForm S t x (ι t x))) (J ×ˢ (Set.univ : Set M)) := by
  apply Bundle.ExteriorPower.contMDiffOnSpacetimeEndomorphism_traceNormalizedCurvatureEndomorphism F V _
    (fun t x => riemann_pullback_isAlgCurvForm S t x (ι t x))
  exact ((rm04_contMDiffOn_regular_of_solution S hS).mono
    (Set.prod_mono hJD Set.Subset.rfl)).multilinear_bundle_comp (fun _ => hι)

omit [I.Boundaryless] in
theorem traceNormalizedCurvatureEndomorphism_pullback_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.carrier)
    (hι : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
        (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2
        (exteriorPower.traceNormalizedCurvatureEndomorphism
          ((S.base.rm04 p.1 p.2).compContinuousLinearMap
            (fun _ => (ι p.1 p.2).toContinuousLinearMap))
          (riemann_pullback_isAlgCurvForm S p.1 p.2 (ι p.1 p.2))))
      (J ×ˢ (Set.univ : Set M)) := by
  have hTzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)) 0
      (fun p : ℝ × M => (⟨p.2, S.base.rm04 p.1 p.2⟩ :
        TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I : M → Type _))))
      (J ×ˢ (Set.univ : Set M)) :=
    contMDiffOn_zero_iff.mpr ((rm04_continuousOn_carrier_of_solution S hS).mono
      (Set.prod_mono hJD Set.Subset.rfl))
  have hιzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) 0
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M)) :=
    contMDiffOn_zero_iff.mpr hι
  have hTpull := hTzero.multilinear_bundle_comp (fun _ => hιzero)
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := Bundle.ExteriorPower.vector_bundle F V 2
  intro p hp
  exact (Bundle.ExteriorPower.contMDiffWithinAt_traceNormalizedCurvatureEndomorphism
    (I := I) F V 0 (by simp)
    (fun q : ℝ × M => (S.base.rm04 q.1 q.2).compContinuousLinearMap
      (fun _ => (ι q.1 q.2).toContinuousLinearMap))
    (fun q => riemann_pullback_isAlgCurvForm S q.1 q.2 (ι q.1 q.2))
    (hTpull p hp)).continuousWithinAt

theorem exists_traceNormalizedCurvatureEndomorphism_pullback_sections_on_carrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J K : Set ℝ} (hJD : J ⊆ D.carrier) (hKJ : K ⊆ J) (hKD : K ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
      (riemann_pullback_isAlgCurvForm S t x (ι t x))
    ∃ A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
        (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯,
      (∀ t ∈ J, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
        (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞) (fun t x => A t x)
        (K ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
          (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2 (A p.1 p.2))
        (J ×ˢ (Set.univ : Set M)) := by
  dsimp only
  classical
  let _ : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
    (riemann_pullback_isAlgCurvForm S t x (ι t x))
  have hιslice (t : ℝ) (ht : t ∈ J) : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap) :=
    hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, Set.mem_univ x⟩)
  have hRslice (t : ℝ) (ht : t ∈ J) :
      ContMDiff I (I.prod 𝓘(ℝ, (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)) ∞
        (fun x => TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) x (R t x)) := by
    apply Bundle.ExteriorPower.contMDiff_traceNormalizedCurvatureEndomorphism F V ∞ le_rfl
    exact (S.base.rm04 t).contMDiff.multilinear_bundle_comp (fun _ => hιslice t ht)
  let A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
      (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯ :=
    fun t => if ht : t ∈ J then ⟨R t, hRslice t ht⟩ else 0
  have hAeq (t : ℝ) (ht : t ∈ J) (x : M) : A t x = R t x := by
    simp only [A, dite_eq_left ht, ContMDiffSection.coeFn_mk]
  have hAsym (t : ℝ) (x : M) : (A t x).toLinearMap.IsSymmetric := by
    by_cases ht : t ∈ J
    · rw [hAeq t ht x]
      exact exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric _ _
    · simp only [A, dite_eq_right ht, ContMDiffSection.coe_zero, Pi.zero_apply]
      exact LinearMap.IsSymmetric.zero
  have hRspace := traceNormalizedCurvatureEndomorphism_pullback_contMDiffOnSpacetimeEndomorphism
    S hS ι hKD (hι.mono (Set.prod_mono hKJ Set.Subset.rfl))
  have hRcont := traceNormalizedCurvatureEndomorphism_pullback_continuousOn
    S hS ι hJD hι.continuousOn
  refine ⟨A, hAeq, hAsym, ?_, ?_⟩
  · exact hRspace.congr (fun p hp => hAeq p.1 (hKJ hp.1) p.2)
  · exact hRcont.congr (fun p hp => congrArg
      (TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F) p.2) (hAeq p.1 hp.1 p.2))

theorem exists_traceNormalizedCurvatureEndomorphism_pullback_sections
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJD : J ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun x => V x →L[ℝ] TangentSpace I x)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (Set.univ : Set M))) :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let R := fun t x => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
      (riemann_pullback_isAlgCurvForm S t x (ι t x))
    ∃ A : ℝ → Cₛ^∞⟮I; (⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F,
        (fun x : M => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x))⟯,
      (∀ t ∈ J, ∀ x, A t x = R t x) ∧
      (∀ t x, (A t x).toLinearMap.IsSymmetric) ∧
      ContMDiffOnSpacetimeEndomorphism (I := I) (F := ⋀[ℝ]^2 F)
        (V := fun x => ⋀[ℝ]^2 (V x)) (n := ∞) (fun t x => A t x)
        (J ×ˢ (Set.univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M =>
        TotalSpace.mk' ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
          (E := fun x => (⋀[ℝ]^2 (V x)) →L[ℝ] ⋀[ℝ]^2 (V x)) p.2 (A p.1 p.2))
        (J ×ˢ (Set.univ : Set M)) := by
  exact exists_traceNormalizedCurvatureEndomorphism_pullback_sections_on_carrier S hS ι
    (fun t ht => D.regular_subset (hJD ht)) Set.Subset.rfl hJD hι

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorRegularity.lean ======
