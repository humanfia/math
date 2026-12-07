-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CompactFamilyExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersionTopology.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLoopEmbedding.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCylinderTopology.lean, DifferentialGeometry/Geometry/Metric/Family/DescentTensor.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductWindowSmoothness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyExistence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParabolicUniqueness
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.Loops
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionReduction
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Geometry.Metric.Family.Continuity
import Submission.DG.Geometry.Metric.Family.Descent
import Submission.DG.Geometry.Metric.Family.Product
import Submission.DG.Geometry.Metric.Family.Stationary
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionCorrespondence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CompactFamilyExistence.lean ======
section


section

noncomputable section

open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_compact_solution_family_of_localUniformDependence
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (hlocal : curveShorteningLocalUniformDependence (I := I) (M := M) B)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hcontinuous : @Continuous P _ inferInstance (smoothImmersionTopology e) initial) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → CurveMap M,
      @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn (I := I) B.family.metric (Icc a d) ∧
        ∀ z, solutions p z a = (initial p).map z := by
  classical
  let : TopologicalSpace (SmoothImmersion (I := I) (M := M)) := smoothImmersionTopology e
  rcases isEmpty_or_nonempty P with hP | hP
  · let := hP
    refine ⟨b, B.lt, le_rfl, (fun p => isEmptyElim p), ?_, fun p => isEmptyElim p⟩
    let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a b)
    exact continuous_of_discreteTopology
  let := hP
  choose T hTa hTb U hU hmem localSol hcont hsol hinit using
    fun p : P => exists_continuous_solution_family_on_initial_interval B hlocal e (initial p)
  let V : P → Set P := fun p => initial ⁻¹' U p
  have hVo : ∀ p, IsOpen (V p) := fun p => (hU p).preimage hcontinuous
  have hcover : (univ : Set P) ⊆ ⋃ p, V p :=
    fun p _ => mem_iUnion.mpr ⟨p, hmem p⟩
  obtain ⟨cover, hcover⟩ := isCompact_univ.elim_finite_subcover V hVo hcover
  have hcoverne : cover.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcover (mem_univ (Classical.arbitrary P)))
    exact ⟨i, hi⟩
  let d : ℝ := (cover.image T).min' (hcoverne.image T)
  have had : a < d := by
    exact (Finset.lt_min'_iff _ _).mpr (fun z hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hTa i)
  have hdT (i : P) (hi : i ∈ cover) : d ≤ T i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have hdb : d ≤ b := by
    obtain ⟨i, hi⟩ := hcoverne
    exact (hdT i hi).trans (hTb i).le
  have hselect : ∀ p : P, ∃ i, i ∈ cover ∧ p ∈ V i := by
    intro p
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hcover (mem_univ p))
    exact ⟨i, hi, hp⟩
  choose choice hchoice hmember using hselect
  let selected : P → CurveMap M := fun p => localSol (choice p) ⟨initial p, hmember p⟩
  have hselected (p : P) : (selected p).IsSolutionOn (I := I) B.family.metric (Icc a d) :=
    (hsol (choice p) ⟨initial p, hmember p⟩).mono_Icc le_rfl (hdT _ (hchoice p)) had
  have hselected_initial (p : P) (z : AddCircle (1 : ℝ)) :
      selected p z a = (initial p).map z := hinit (choice p) ⟨initial p, hmember p⟩ z
  refine ⟨d, had, hdb, selected, ?_, fun p => ⟨hselected p, hselected_initial p⟩⟩
  let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a d)
  apply continuous_iff_continuousAt.mpr
  intro p₀
  let i := choice p₀
  have hi : i ∈ cover := hchoice p₀
  have hp₀ : p₀ ∈ V i := hmember p₀
  let lift : V i → U i := fun p => ⟨initial p, p.2⟩
  have hlift : Continuous lift := (hcontinuous.comp continuous_subtype_val).subtype_mk _
  let localFamily : V i → CurveMap M := fun p => localSol i (lift p)
  have hlocalcont : Continuous localFamily := by
    have hc : @Continuous (V i) (CurveMap M) inferInstance
        (smoothCylinderTopology e (Icc a (T i))) localFamily := by
      let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a (T i))
      exact (hcont i).comp hlift
    exact smoothCylinderTopology_continuous_mono e (Icc_subset_Icc le_rfl (hdT i hi))
      (uniqueDiffOn_Icc had) (uniqueDiffOn_Icc (hTa i)) hc
      (fun p => (hsol i (lift p)).smooth)
  have hagree : ∀ p : V i, ∀ z t, t ∈ Icc a d → localFamily p z t = selected p.1 z t := by
    intro p z t ht
    exact huniq a d d le_rfl had had hdb hdb (localFamily p) (selected p.1)
      ((hsol i (lift p)).mono_Icc le_rfl (hdT i hi) had) (hselected p.1)
      (fun z => (hinit i (lift p) z).trans (hselected_initial p.1 z).symm) z t
      (by simpa only [min_self] using ht)
  have hselected_sub : ContinuousAt (selected ∘ Subtype.val : V i → CurveMap M) ⟨p₀, hp₀⟩ :=
    smoothCylinderTopology_continuousAt_congr e hagree hlocalcont.continuousAt
  exact (hVo i).isOpenEmbedding_subtypeVal.continuousAt_iff.mp hselected_sub

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end

section

open Set
open scoped ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_solution_family_of_compact
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hcontinuous : @Continuous P _ inferInstance (smoothImmersionTopology e) initial) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → CurveMap M,
      @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn (I := I) B.family.metric (Icc a d) ∧
        ∀ z, solutions p z a = (initial p).map z :=
  exists_continuous_compact_solution_family_of_localUniformDependence B
    (curveShorteningLocalUniformDependence_of_compact B)
    (curveShorteningLocalUniqueness_of_compact B) e initial hcontinuous

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CompactFamilyExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersionTopology.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_smoothImmersion_of_continuous_jets
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (c : P → SmoothImmersion (I := I) (M := M))
    (hjets : ∀ m : ℕ, Continuous (fun q : P × ℝ =>
      iteratedDeriv m (fun x : ℝ => e.map ((c q.1).map x)) q.2)) :
    @Continuous P (SmoothImmersion (I := I) (M := M)) inferInstance
      (smoothImmersionTopology e) c := by
  rw [smoothImmersionTopology, continuous_generateFrom_iff]
  rintro U ⟨d, m, ε, _, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hd : Continuous (iteratedDeriv m
      (fun x : ℝ => e.map (d.map x))) :=
    ContDiff.continuous_iteratedDeriv' m
      (contDiff_infty.mp (e.smooth.comp d.smooth).contDiff m)
  have hnorm : Continuous (fun q : P × ℝ =>
      ‖iteratedDeriv m (fun x : ℝ => e.map ((c q.1).map x)) q.2 -
        iteratedDeriv m (fun x : ℝ => e.map (d.map x)) q.2‖) :=
    ((hjets m).sub (hd.comp continuous_snd)).norm
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  exact hnorm.continuousAt.eventually_lt continuousAt_const (hp x hx)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersionTopology.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLoopEmbedding.lean ======
section


noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

private theorem isSmoothEmbedding_homeomorphCircle :
    IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun z : Surgery.Topology.Circle =>
        (AddCircle.homeomorphCircle one_ne_zero z : ℂ)) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num⟩
  have hc : IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 1) ∞ AddCircle.diffeomorphCircle :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      AddCircle.diffeomorphCircle.isLocalDiffeomorph AddCircle.diffeomorphCircle.injective
  exact (isSmoothEmbedding_coe_sphere (E := ℂ) (n := 1)).comp hc (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def QuotientProductAtlas.smoothLoopEmbedding
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N) :
    letI := A.charts
    Width.SmoothLoopEmbedding (I := I.prod 𝓘(ℝ, ℝ))
      (Q := M × Surgery.Topology.Circle) (N + 2) := by
  let κ : Surgery.Topology.Circle → ℂ := fun z =>
    (AddCircle.homeomorphCircle one_ne_zero z : ℂ)
  let φ : M × Surgery.Topology.Circle → EuclideanSpace ℝ (Fin N) × ℂ :=
    Prod.map e.map κ
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  have hκ : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ κ :=
    isSmoothEmbedding_homeomorphCircle
  have hκcoe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ => κ (t : Surgery.Topology.Circle)) :=
    hκ.contMDiff.comp AddCircle.contMDiff_coe
  have hκcoe_injective (t : ℝ) : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (fun s : ℝ => κ (s : Surgery.Topology.Circle)) t) := by
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (κ ∘ fun s : ℝ => (s : Surgery.Topology.Circle)) t)
    rw [mfderiv_comp t (hκ.contMDiff.mdifferentiableAt (by simp))
      (AddCircle.contMDiff_coe.mdifferentiableAt (by simp))]
    exact ((hκ.isImmersion.isImmersionAt (t : Surgery.Topology.Circle)).mfderiv_injective
      (by simp)).comp (AddCircle.bijective_mfderiv_coe t).injective
  have hcover : ContMDiff (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞
      (φ ∘ productCoverProjection (M := M)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact e.smooth.prodMap hκcoe
  have hcover_injective (p : M × ℝ) : Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ)
        (φ ∘ productCoverProjection (M := M)) p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    change Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, ℂ))
      (Prod.map e.map (fun t : ℝ => κ (t : Surgery.Topology.Circle))) p)
    rw [mfderiv_prodMap (e.smooth.mdifferentiableAt (by simp))
      (hκcoe.mdifferentiableAt (by simp))]
    intro u v huv
    exact Prod.ext
      (e.injective_mfderiv p.1 (congrArg Prod.fst huv))
      (hκcoe_injective p.2 (congrArg Prod.snd huv))
  letI := A.charts
  letI := A.smoothManifold
  have hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞ φ :=
    (isLocalDiffeomorph_productCoverProjection A).contMDiff_of_comp_of_surjective
      (surjective_productCoverProjection (M := M)) hcover
  have hφ_injective (q : M × Surgery.Topology.Circle) : Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) φ q) := by
    obtain ⟨p, rfl⟩ := surjective_productCoverProjection (M := M) q
    have h := hcover_injective p
    rw [mfderiv_comp p (hφ.mdifferentiableAt (by simp))
      (A.cover_smooth.mdifferentiableAt (by simp))] at h
    intro u v huv
    obtain ⟨u', rfl⟩ := (A.cover_derivative_bijective p).surjective u
    obtain ⟨v', rfl⟩ := (A.cover_derivative_bijective p).surjective v
    exact congrArg _ (h huv)
  have hclosed : _root_.Topology.IsClosedEmbedding φ :=
    e.isClosedEmbedding.prodMap
      (hκ.contMDiff.continuous.isClosedEmbedding hκ.isEmbedding.injective)
  have hemb : IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℂ) ∞ φ :=
    ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by simp) hφ hφ_injective, hclosed.isEmbedding⟩
  have hLφ := hemb.continuousLinearEquiv_comp L
  exact
    { map := L ∘ φ
      smooth := hLφ.contMDiff
      isClosedEmbedding := L.toHomeomorph.isClosedEmbedding.comp hclosed
      injective_mfderiv := fun q =>
        (hLφ.isImmersion.isImmersionAt q).mfderiv_injective (by simp) }

@[simp]
theorem QuotientProductAtlas.smoothLoopEmbedding_map
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (q : M × Surgery.Topology.Circle) :
    letI := A.charts
    (A.smoothLoopEmbedding e).map q =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
        (e.map q.1, Complex.orthonormalBasisOneI.repr
          (AddCircle.homeomorphCircle one_ne_zero q.2 : ℂ)) := rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLoopEmbedding.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCylinderTopology.lean ======
section


section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_productCurve_of_continuous_map
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {P : Type*} [TopologicalSpace P]
    (c : P → ProductCurve M)
    (hc : letI := A.charts
      @Continuous P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
        (smoothCylinderTopology (A.smoothLoopEmbedding e) J) (fun p => (c p).map)) :
    @Continuous P (ProductCurve M) inferInstance (smoothProductCylinderTopology e J) c := by
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  let := A.charts
  let eP := A.smoothLoopEmbedding e
  let K := ‖L.symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hcoordinates (d : ProductCurve M) :
      (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2) =
        L.symm ∘ (fun q : ℝ × ℝ => eP.map (d.map.lift q.1 q.2)) := by
    funext q
    have hforward : eP.map (d.map.lift q.1 q.2) =
        L (productEmbeddedCoordinates e d q.1 q.2) := rfl
    rw [Function.comp_apply, hforward, L.symm_apply_apply]
  have hbound (d d' : ProductCurve M) (m : ℕ) (q : ℝ × ℝ)
      (hq : q ∈ univ ×ˢ J) :
      ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2)
          (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => productEmbeddedCoordinates e d' q.1 q.2)
          (univ ×ˢ J) q‖ ≤
        K * ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => eP.map (d.map.lift q.1 q.2))
          (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => eP.map (d'.map.lift q.1 q.2))
          (univ ×ˢ J) q‖ := by
    rw [hcoordinates d, hcoordinates d',
      L.symm.iteratedFDerivWithin_comp_left _ (uniqueDiffOn_univ.prod hJ) hq,
      L.symm.iteratedFDerivWithin_comp_left _ (uniqueDiffOn_univ.prod hJ) hq]
    have hsub (F G : (ℝ × ℝ) [×m]→L[ℝ] EuclideanSpace ℝ (Fin (N + 2))) :
        L.symm.toContinuousLinearMap.compContinuousMultilinearMap F -
          L.symm.toContinuousLinearMap.compContinuousMultilinearMap G =
        L.symm.toContinuousLinearMap.compContinuousMultilinearMap (F - G) := by
      apply ContinuousMultilinearMap.ext
      intro v
      change L.symm (F v) - L.symm (G v) = L.symm (F v - G v)
      exact (map_sub L.symm (F v) (G v)).symm
    rw [hsub]
    exact (L.symm.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
  let : TopologicalSpace (ProductCurve M) := smoothProductCylinderTopology e J
  let : TopologicalSpace (CurveMap (M × Surgery.Topology.Circle)) :=
    smoothCylinderTopology eP J
  apply continuous_iff_continuousAt.mpr
  intro p
  have hcat := hc.continuousAt (x := p)
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff] at hcat
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro U ⟨d, m, ε, hε, rfl⟩ ⟨ρ₀, hρ₀, hb₀⟩
  have hgap : 0 < (ε - ρ₀) / K := div_pos (sub_pos.mpr hρ₀) hK
  have hW := hcat _ ⟨(c p).map, m, (ε - ρ₀) / K, hgap, rfl⟩
    ⟨0, hgap, fun q _ => by simp⟩
  filter_upwards [hW] with p' hp'
  obtain ⟨ρ, hρ, hb⟩ := hp'
  have hmax : max ρ 0 < (ε - ρ₀) / K := max_lt hρ hgap
  have hmul : K * max ρ 0 < ε - ρ₀ := by
    have h := (lt_div_iff₀ hK).mp hmax
    simpa only [mul_comm] using h
  refine ⟨K * max ρ 0 + ρ₀, by linarith, ?_⟩
  intro q hq
  have htriangle := norm_add_le
    (iteratedFDerivWithin ℝ m (fun q => productEmbeddedCoordinates e (c p') q.1 q.2)
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q => productEmbeddedCoordinates e (c p) q.1 q.2)
        (univ ×ˢ J) q)
    (iteratedFDerivWithin ℝ m (fun q => productEmbeddedCoordinates e (c p) q.1 q.2)
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q => productEmbeddedCoordinates e d q.1 q.2)
        (univ ×ˢ J) q)
  rw [sub_add_sub_cancel] at htriangle
  exact htriangle.trans (add_le_add
    ((hbound (c p') (c p) m q ⟨mem_univ q.1, hq.2⟩).trans
      (mul_le_mul_of_nonneg_left ((hb q hq).trans (le_max_left _ _)) hK.le)) (hb₀ q hq))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end

section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuous_map_of_continuous_productCurve
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {P : Type*} [TopologicalSpace P]
    (c : P → ProductCurve M)
    (hc : @Continuous P (ProductCurve M) inferInstance
      (smoothProductCylinderTopology e J) c) :
    letI := A.charts
    @Continuous P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
      (smoothCylinderTopology (A.smoothLoopEmbedding e) J) (fun p => (c p).map) := by
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  let := A.charts
  let eP := A.smoothLoopEmbedding e
  let K := ‖L.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hcoordinates (d : ProductCurve M) :
      (fun q : ℝ × ℝ => eP.map (d.map.lift q.1 q.2)) =
        L ∘ (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2) := by
    funext q
    have hforward : eP.map (d.map.lift q.1 q.2) =
        L (productEmbeddedCoordinates e d q.1 q.2) := rfl
    rw [Function.comp_apply, hforward]
  have hbound (d d' : ProductCurve M) (m : ℕ) (q : ℝ × ℝ)
      (hq : q ∈ univ ×ˢ J) :
      ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => eP.map (d.map.lift q.1 q.2))
          (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => eP.map (d'.map.lift q.1 q.2))
          (univ ×ˢ J) q‖ ≤
        K * ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => productEmbeddedCoordinates e d q.1 q.2)
            (univ ×ˢ J) q -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => productEmbeddedCoordinates e d' q.1 q.2)
            (univ ×ˢ J) q‖ := by
    rw [hcoordinates d, hcoordinates d',
      L.iteratedFDerivWithin_comp_left _ (uniqueDiffOn_univ.prod hJ) hq,
      L.iteratedFDerivWithin_comp_left _ (uniqueDiffOn_univ.prod hJ) hq]
    have hsub (F G : (ℝ × ℝ) [×m]→L[ℝ] (EuclideanSpace ℝ (Fin N) × ℂ)) :
        L.toContinuousLinearMap.compContinuousMultilinearMap F -
          L.toContinuousLinearMap.compContinuousMultilinearMap G =
        L.toContinuousLinearMap.compContinuousMultilinearMap (F - G) := by
      apply ContinuousMultilinearMap.ext
      intro v
      change L (F v) - L (G v) = L (F v - G v)
      exact (map_sub L (F v) (G v)).symm
    rw [hsub]
    exact (L.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
  let : TopologicalSpace (ProductCurve M) := smoothProductCylinderTopology e J
  let : TopologicalSpace (CurveMap (M × Surgery.Topology.Circle)) :=
    smoothCylinderTopology eP J
  apply continuous_iff_continuousAt.mpr
  intro p
  have hcat := hc.continuousAt (x := p)
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff] at hcat
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro U ⟨d, m, ε, hε, rfl⟩ ⟨ρ₀, hρ₀, hb₀⟩
  have hgap : 0 < (ε - ρ₀) / K := div_pos (sub_pos.mpr hρ₀) hK
  have hW := hcat _ ⟨c p, m, (ε - ρ₀) / K, hgap, rfl⟩
    ⟨0, hgap, fun q _ => by simp⟩
  filter_upwards [hW] with p' hp'
  obtain ⟨ρ, hρ, hb⟩ := hp'
  have hmax : max ρ 0 < (ε - ρ₀) / K := max_lt hρ hgap
  have hmul : K * max ρ 0 < ε - ρ₀ := by
    have h := (lt_div_iff₀ hK).mp hmax
    simpa only [mul_comm] using h
  refine ⟨K * max ρ 0 + ρ₀, by linarith, ?_⟩
  intro q hq
  have htriangle := norm_add_le
    (iteratedFDerivWithin ℝ m (fun q => eP.map ((c p').map.lift q.1 q.2))
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q => eP.map ((c p).map.lift q.1 q.2))
        (univ ×ˢ J) q)
    (iteratedFDerivWithin ℝ m (fun q => eP.map ((c p).map.lift q.1 q.2))
        (univ ×ˢ J) q -
      iteratedFDerivWithin ℝ m (fun q => eP.map (d.lift q.1 q.2))
        (univ ×ˢ J) q)
  rw [sub_add_sub_cancel] at htriangle
  exact htriangle.trans (add_le_add
    ((hbound (c p') (c p) m q ⟨mem_univ q.1, hq.2⟩).trans
      (mul_le_mul_of_nonneg_left ((hb q hq).trans (le_max_left _ _)) hK.le)) (hb₀ q hq))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem smoothProductCylinderTopology_continuous_mono
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] {J K : Set ℝ}
    (hJK : J ⊆ K) (hJ : UniqueDiffOn ℝ J) (hK : UniqueDiffOn ℝ K)
    (c : P → ProductCurve M)
    (hc : @Continuous P (ProductCurve M) inferInstance (smoothProductCylinderTopology e K) c)
    (hs : ∀ p, (c p).SmoothOn (I := I) K) :
    @Continuous P (ProductCurve M) inferInstance (smoothProductCylinderTopology e J) c := by
  let A : QuotientProductAtlas I M := quotientProductAtlas (I := I) (M := M)
  let := A.charts
  let := A.smoothManifold
  have hmap := continuous_map_of_continuous_productCurve A e hK c hc
  have hrestrict := smoothCylinderTopology_continuous_mono (A.smoothLoopEmbedding e)
    hJK hJ hK hmap (fun p => (c p).smoothOn_map A (hs p))
  exact continuous_productCurve_of_continuous_map A e hJ c hrestrict

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCylinderTopology.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/DescentTensor.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [IsManifold J 1 N]

namespace tensor0SFamilyContinuousOnSet

theorem of_surjective_localPullMetric
    {s : ℕ} {K : Set ℝ}
    {k : ℝ → (x : M) → Tensor0SSpace s I x}
    {A : ℝ → (y : N) → Tensor0SSpace s J y}
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hk : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K k)
    (hrel : ∀ t ∈ K, ∀ x : M, ∀ v : Fin s → TangentSpace I x,
      k t x v = A t (f x) (fun i => mfderiv I J f x (v i))) :
    tensor0SFamilyContinuousOnSet (I := J) (M := N) s K A := by
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp (A := A)
    (N := fun y₀ => (trivializationAt F (TangentSpace J) y₀).baseSet)
  · intro y₀
    exact (Trivialization.open_baseSet _).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) y₀)
  · intro y₀ idx
    obtain ⟨x₀, rfl⟩ := hsurj y₀
    let B : Set N := (trivializationAt F (TangentSpace J) (f x₀)).baseSet
    have hBopen : IsOpen B := (trivializationAt F (TangentSpace J) (f x₀)).open_baseSet
    let w : Fin s → (y : N) → TangentSpace J y := fun i y =>
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := J) (f x₀) (idx i) y
    intro q hq
    obtain ⟨x, hx⟩ := hsurj q.2
    let Y := (hf x).localInverse
    have hxmem : f x ∈ Y.source := (hf x).localInverse_mem_source
    have hqY : q.2 ∈ Y.source := by rw [← hx]; exact hxmem
    have hYsm : ContMDiffOn J I ∞ (Y : N → M) Y.source := (hf x).contMDiffOn_localInverse
    have hYopen : IsOpen Y.source := Y.open_source
    have hYDiff : ∀ y ∈ Y.source, MDifferentiableAt J I (Y : N → M) y := fun y hy =>
      (hYsm.contMDiffAt (hYopen.mem_nhds hy)).mdifferentiableAt (by simp)
    let V : Set N := Y.source ∩ B
    have hVopen : IsOpen V := hYopen.inter hBopen
    have hVnhds : {r : {t : ℝ // t ∈ K} × N | r.2 ∈ V} ∈ 𝓝 q :=
      continuous_snd.continuousAt (hVopen.mem_nhds ⟨hqY, hq⟩)
    let Gs : {t : ℝ // t ∈ K} × N → ℝ :=
      fun r => k r.1.1 (Y r.2) (fun i => mfderiv J I Y r.2 (w i r.2))
    have hsec : ∀ i : Fin s, ContinuousOn
        (fun y : N => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (Y y)
          (mfderiv J I Y y (w i y))) V := by
      intro i
      have hv : ContMDiffOn J (J.prod 𝓘(ℝ, F)) ∞
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := J) (f x₀) (idx i)) B :=
        DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (f x₀) (idx i)
      have hv' : ContMDiffOn J (J.prod 𝓘(ℝ, F)) ∞
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := J) (f x₀) (idx i)) V :=
        hv.mono inter_subset_right
      have ht : ContMDiffOn J.tangent I.tangent ∞
          (tangentMapWithin J I (Y : N → M) V) (TotalSpace.proj ⁻¹' V) :=
        (hYsm.mono inter_subset_left).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
          hVopen.uniqueMDiffOn
      have ht' : ContMDiffOn J (I.prod 𝓘(ℝ, E)) ∞
          (fun y : N => tangentMapWithin J I (Y : N → M) V
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := J) (f x₀) (idx i) y)) V :=
        ht.comp hv' (fun y hy => hy)
      have ht'' : ContMDiffOn J (I.prod 𝓘(ℝ, E)) ∞
          (fun y : N => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (Y y)
            (mfderiv J I (Y : N → M) y
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
                (I := J) (f x₀) (idx i) y))) V := by
        apply ht'.congr
        intro y hy
        change (⟨Y y, mfderiv J I (Y : N → M) y
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
              (I := J) (f x₀) (idx i) y)⟩ : TangentBundle I M) =
          ⟨Y y, mfderivWithin J I (Y : N → M) V y
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
              (I := J) (f x₀) (idx i) y)⟩
        rw [mfderivWithin_eq_mfderiv (hVopen.uniqueMDiffOn y hy) (hYDiff y hy.1)]
      exact ht''.continuousOn
    have hGs : ContinuousAt Gs q := by
      have hPcont : Continuous (fun p : {r : {t : ℝ // t ∈ K} × N // r.2 ∈ V} => Gs p.1) := by
        have hτc : Continuous (fun p : {r : {t : ℝ // t ∈ K} × N // r.2 ∈ V} => (p.1.1.1 : ℝ)) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        have hb : Continuous (fun p : {r : {t : ℝ // t ∈ K} × N // r.2 ∈ V} => Y p.1.2) :=
          (hYsm.continuousOn).comp_continuous (continuous_snd.comp continuous_subtype_val)
            (fun p => p.2.1)
        have hvec : ∀ i : Fin s, Continuous (fun p : {r : {t : ℝ // t ∈ K} × N // r.2 ∈ V} =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (Y p.1.2)
              (mfderiv J I Y p.1.2 (w i p.1.2))) := fun i =>
          (hsec i).comp_continuous (continuous_snd.comp continuous_subtype_val)
            (fun p => p.2)
        have hkey := hk.eval_continuous hτc (fun p => p.1.1.2) hb hvec
        exact hkey
      have hcontOn : ContinuousOn Gs {r : {t : ℝ // t ∈ K} × N | r.2 ∈ V} :=
        continuousOn_iff_continuous_domRestrict.mpr hPcont
      exact hcontOn.continuousAt hVnhds
    have hev : (fun r : {t : ℝ // t ∈ K} × N => A r.1.1 r.2 (fun i => w i r.2)) =ᶠ[𝓝 q] Gs := by
      have hEqOn : EqOn (f ∘ (Y : N → M)) id Y.source := (hf x).localInverse_eqOn_right
      filter_upwards [hVnhds] with r hr
      have hfr : f (Y r.2) = r.2 := hEqOn hr.1
      have hYdiff : MDifferentiableAt J I (Y : N → M) r.2 := hYDiff r.2 hr.1
      have hfdiff : MDifferentiableAt I J f (Y r.2) := (hf (Y r.2)).mdifferentiableAt (by simp)
      have heveq : f ∘ (Y : N → M) =ᶠ[𝓝 r.2] id := by
        filter_upwards [hYopen.mem_nhds hr.1] with z hz
        exact hEqOn hz
      have hchain : ∀ i : Fin s,
          mfderiv I J f (Y r.2) (mfderiv J I Y r.2 (w i r.2)) = w i r.2 := by
        intro i
        have hc := mfderiv_comp (I := J) (I' := I) (I'' := J) (x := r.2)
          (f := (Y : N → M)) (g := f) hfdiff hYdiff
        have hid : mfderiv J J (f ∘ (Y : N → M)) r.2 =
            ContinuousLinearMap.id ℝ (TangentSpace J r.2) := by
          rw [heveq.mfderiv_eq, mfderiv_id]
          rfl
        rw [hid] at hc
        exact congrArg (fun L : TangentSpace J r.2 →L[ℝ] TangentSpace J r.2 => L (w i r.2))
          hc.symm
      have hGs_eq : Gs r = A r.1.1 r.2 (fun i => w i r.2) := by
        change k r.1.1 (Y r.2) (fun i => mfderiv J I Y r.2 (w i r.2)) =
          A r.1.1 r.2 (fun i => w i r.2)
        rw [hrel r.1.1 r.1.2 (Y r.2) (fun i => mfderiv J I Y r.2 (w i r.2)), hfr]
        exact congrArg (fun z : Fin s → TangentSpace J r.2 => A r.1.1 r.2 z)
          (funext (fun i => hchain i))
      exact hGs_eq.symm
    have hFa : ContinuousAt (fun r : {t : ℝ // t ∈ K} × N => A r.1.1 r.2 (fun i => w i r.2)) q :=
      hGs.congr hev.symm
    exact hFa.continuousWithinAt

end tensor0SFamilyContinuousOnSet

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/DescentTensor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductWindowSmoothness.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

namespace MetricFamilySmoothOn

omit [FiniteDimensional ℝ F] in
private theorem inner_eq_of_localPullMetric
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J N}
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (x : M)
    (hpull : localPullMetric (I := I) (J := J) h f hf = g)
    (v w : TangentSpace J (f x)) :
    h.inner (f x) v w =
      g.inner x ((hf.mfderivToContinuousLinearEquiv (by simp) x).symm v)
        ((hf.mfderivToContinuousLinearEquiv (by simp) x).symm w) := by
  rw [← hpull, localPullMetric_inner, ← hf.mfderivToContinuousLinearEquiv_coe (by simp) x]
  simp

theorem of_surjective_localPullMetric
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {h : ℝ → SmoothRiemannianMetric J N}
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Function.Surjective f)
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    (hpull : ∀ t, localPullMetric (I := I) (J := J) (h t) f hf = g t) :
    MetricFamilySmoothOn (I := J) (M := N) D h := by
  have hreg : ContMDiffOn (𝓘(ℝ, ℝ).prod J)
      (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × N => (⟨p.2, (h p.1).inner p.2⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun y => TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)))
      (D.regular ×ˢ (Set.univ : Set N)) :=
    metricCLMSection_jointContMDiffOn_of_surjective_localPullMetric g D.regular
      (hg.metricCLMSection_contMDiffOn (Set.Subset.refl D.regular)) h f hf hsurj
      (fun t _ => hpull t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y v w
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hg.coeff x _ _).congr fun t _ => inner_eq_of_localPullMetric f hf x (hpull t) v w
  · intro y v w
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hg.coeff_cont x _ _).congr fun t _ =>
      inner_eq_of_localPullMetric f hf x (hpull t) v w
  · refine tensor0SFamilyContinuousOnSet.of_surjective_localPullMetric (I := I) (J := J)
      (s := 2) (K := D.carrier)
      (k := fun t x => metricTensorField (I := I) (g t) x) f hf hsurj
      hg.metricTensor_cont ?_
    intro t _ x v
    rw [metricTensorField_apply, metricTensorField_apply, ← hpull t, localPullMetric_inner]
  · intro Idx _ frame u hframe i j
    have hv (k : Idx) : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F)) ∞
        (fun p : ℝ × N => TotalSpace.mk' F p.2 (frame k p.2)) (D.regular ×ˢ u) :=
      (hframe.contMDiffOn k).comp contMDiffOn_snd (fun p hp => hp.2)
    have hru := hreg.mono (Set.prod_mono (Set.Subset.refl D.regular) (Set.subset_univ u))
    have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := F) (F₂ := F) (F₃ := ℝ)
      (E₁ := TangentSpace J) (E₂ := TangentSpace J) (E₃ := Bundle.Trivial N ℝ)
      (b := fun p : ℝ × N => p.2) hru (hv i) (hv j)
    intro p hp
    have h := happ p hp
    rw [Bundle.contMDiffWithinAt_totalSpace] at h
    exact h.2

end MetricFamilySmoothOn

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem metricFamilySmoothOn_quotientProductMetric (A : QuotientProductAtlas I M) [I.Boundaryless]
    [T2Space M] {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    MetricFamilySmoothOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle) D
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) := by
  let := A.charts
  let := A.smoothManifold
  have hcover : MetricFamilySmoothOn (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) D
      (fun t => coverProductMetric (B.family.metric t) lambda hlambda) :=
    MetricFamilySmoothOn.prod (g := B.family.metric)
      (h := fun _ : ℝ => DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2)
        (pow_pos hlambda 2) (DifferentialGeometry.euclideanMetric (E := ℝ)))
      B.smooth (metricFamilySmoothOn_stationary _ D)
  exact MetricFamilySmoothOn.of_surjective_localPullMetric (productCoverProjection (M := M))
    (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M))
    hcover (fun t => quotientProductMetric_localPull A (B.family.metric t) lambda hlambda)

omit [CompleteSpace E] in
theorem exists_smoothMetricWindow_quotientProduct (A : QuotientProductAtlas I M) [I.Boundaryless]
    [T2Space M] {D : RealTimeInterval} {a b : ℝ}
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∃ Bhat : SmoothMetricWindow (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) D a b,
      Bhat.family = quotientProductFamily A B.family lambda hlambda ∧
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) ∧
      Bhat.lt = B.lt := by
  let := A.charts
  let := A.smoothManifold
  refine ⟨{ family := quotientProductFamily A B.family lambda hlambda
            smooth := ?_
            lt := B.lt
            regular := B.regular }, rfl, ?_, rfl⟩
  · exact metricFamilySmoothOn_quotientProductMetric A B lambda hlambda
  · rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductWindowSmoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyExistence.lean ======
section


section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_continuous_product_solution_lifts
    (A : QuotientProductAtlas I M) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {s u : ℝ} (hsu : s < u) {P : Type*} [TopologicalSpace P]
    (c : P → CurveMap (M × Surgery.Topology.Circle))
    (hc : letI := A.charts
      letI := A.smoothManifold
      ∀ p, (c p).IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) (Icc s u))
    (hcontinuous : letI := A.charts
      @Continuous P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
        (smoothCylinderTopology (A.smoothLoopEmbedding e) (Icc s u)) c) :
    ∃ lifts : P → ProductCurve M,
      @Continuous P (ProductCurve M) inferInstance
        (smoothProductCylinderTopology e (Icc s u)) lifts ∧
      ∀ p, (lifts p).IsSolutionOn g lambda (Icc s u) ∧
        ∀ z t, t ∈ Icc s u → (lifts p).map z t = c p z t := by
  classical
  let := A.charts
  let := A.smoothManifold
  have hexists := fun p => product_solution_lift A g lambda hlambda (c p) hsu
    (Icc s u) (Or.inr rfl) (hc p)
  choose lifts hlifts hmap using hexists
  have hmapcont : @Continuous P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
      (smoothCylinderTopology (A.smoothLoopEmbedding e) (Icc s u))
      (fun p => (lifts p).map) := by
    apply (@continuous_iff_continuousAt P (CurveMap (M × Surgery.Topology.Circle))
      inferInstance (smoothCylinderTopology (A.smoothLoopEmbedding e) (Icc s u))).mpr
    intro p
    exact smoothCylinderTopology_continuousAt_congr (A.smoothLoopEmbedding e)
      (fun p z t ht => (hmap p z t ht).symm)
      (@Continuous.continuousAt P (CurveMap (M × Surgery.Topology.Circle)) inferInstance
        (smoothCylinderTopology (A.smoothLoopEmbedding e) (Icc s u)) c p hcontinuous)
  exact ⟨lifts, continuous_productCurve_of_continuous_map A e
    (uniqueDiffOn_Icc hsu) lifts hmapcont, fun p => ⟨hlifts p, hmap p⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_product_solution_family_of_compact
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (initial : P → ProductCurve M)
    (hs : ∀ p, (initial p).SmoothOn (I := I) {a})
    (hi : ∀ p, (initial p).ImmersedOn (I := I) {a})
    (hjets : ∀ m : ℕ, Continuous (fun q : P × ℝ => iteratedDeriv m
      (fun x => productEmbeddedCoordinates e (initial q.1) x a) q.2)) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → ProductCurve M,
      @Continuous P (ProductCurve M) inferInstance
        (smoothProductCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a d) ∧
        ∀ z, (solutions p).map z a = (initial p).map z a := by
  let A : QuotientProductAtlas I M := quotientProductAtlas (I := I) (M := M)
  let := A.charts
  let := A.smoothManifold
  let eP := A.smoothLoopEmbedding e
  let L : (EuclideanSpace ℝ (Fin N) × ℂ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + 2)) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))).prodCongr
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := N) (m := 2)).symm
  let initialImmersion : P → SmoothImmersion (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × Surgery.Topology.Circle) := fun p =>
    SmoothImmersion.slice (initial p).map ((initial p).smoothOn_map A (hs p))
      (((initial p).map_immersedOn_iff A (hs p)).mpr (hi p)) a (mem_singleton a)
  have hjetsP : ∀ m : ℕ, Continuous (fun q : P × ℝ => iteratedDeriv m
      (fun x : ℝ => eP.map ((initialImmersion q.1).map x)) q.2) := by
    intro m
    have hjet (p : P) (x : ℝ) :
        iteratedDeriv m (fun y : ℝ => eP.map ((initialImmersion p).map y)) x =
          L (iteratedDeriv m (fun y => productEmbeddedCoordinates e (initial p) y a) x) := by
      have hfun : (fun y : ℝ => eP.map ((initialImmersion p).map y)) =
          L ∘ (fun y => productEmbeddedCoordinates e (initial p) y a) := rfl
      rw [hfun]
      simp only [iteratedDeriv, L.iteratedFDeriv_comp_left]
      rfl
    exact (L.continuous.comp (hjets m)).congr fun q => (hjet q.1 q.2).symm
  have hinit := continuous_smoothImmersion_of_continuous_jets eP initialImmersion hjetsP
  obtain ⟨Bhat, _, hmetric, _⟩ :=
    exists_smoothMetricWindow_quotientProduct A B lambda hlambda
  obtain ⟨d, had, hdb, curves, hcontinuous, hcurves⟩ :=
    exists_continuous_solution_family_of_compact Bhat eP initialImmersion hinit
  have hsol : ∀ p, (curves p).IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) (Icc a d) := by
    rw [← hmetric]
    exact fun p => (hcurves p).1
  obtain ⟨lifts, hlifts, hmaps⟩ := exists_continuous_product_solution_lifts A e B.family.metric
    lambda hlambda had curves hsol hcontinuous
  exact ⟨d, had, hdb, lifts, hlifts, fun p => ⟨(hmaps p).1,
    fun z => ((hmaps p).2 z a ⟨le_rfl, had.le⟩).trans ((hcurves p).2 z)⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductFamilyExistence.lean ======
