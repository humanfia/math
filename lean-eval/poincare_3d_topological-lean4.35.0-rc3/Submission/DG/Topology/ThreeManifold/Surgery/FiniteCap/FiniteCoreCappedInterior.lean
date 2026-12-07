-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/ImmersionEqualDimension.lean, DifferentialGeometry/Topology/Manifold/ImmersionLiftSource.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedCollar.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Submission.DG.Topology.Manifold.SmoothLiftedCharts
import Submission.DG.Topology.Manifold.SmoothEmbeddingDiffeomorph
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarLocalDiffeomorph
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeighborhoodSmooth
import Submission.DG.Topology.Manifold.Attachment.RadialEmbedding
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CoreAmbientCoordinates
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCoreInteriorSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/ImmersionEqualDimension.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E F H H' M N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [TopologicalSpace H] [TopologicalSpace H']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
variable [TopologicalSpace M] [ChartedSpace H M]
variable [TopologicalSpace N] [ChartedSpace H' N]

theorem isImmersionAtOfComplement_unit_of_equalDimension (f : M → N) (x : M)
    (h : IsImmersionAt I J ∞ f x) (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsImmersionAtOfComplement Unit I J ∞ f x := by
  let C := h.complement
  let L : C →ₗ[ℝ] F := h.equiv.toLinearMap.comp (LinearMap.inr ℝ E C)
  have hL : Injective L := by
    intro c d he
    exact congrArg (fun p : E × C => p.2) (h.equiv.injective he)
  let : FiniteDimensional ℝ C := FiniteDimensional.of_injective L hL
  have heq := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at heq
  change Module.finrank ℝ E + Module.finrank ℝ C = Module.finrank ℝ F at heq
  have hzero : Module.finrank ℝ C = 0 := by omega
  let e : C ≃L[ℝ] Unit :=
    (LinearEquiv.ofFinrankEq (R := ℝ) C Unit (by rw [hzero]; exact (Module.finrank_zero_of_subsingleton (R := ℝ) (M := Unit)).symm)).toContinuousLinearEquiv
  exact h.isImmersionAtOfComplement_complement.trans_F e
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ImmersionEqualDimension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ImmersionLiftSource.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E F C H H' S T N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup C] [NormedSpace ℝ C]
variable [TopologicalSpace H] [TopologicalSpace H'] [Nonempty H]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
variable [TopologicalSpace S] [ChartedSpace H S]
variable [TopologicalSpace T] [ChartedSpace H T] [IsManifold I ∞ T]
variable [TopologicalSpace N] [ChartedSpace H' N]

theorem isImmersionAtOfComplement_lift_source (f : S → T)
    (hf : _root_.Topology.IsOpenEmbedding f) (hs : IsLocalDiffeomorph I I ∞ f)
    (g : T → N) (x : S) (h : IsImmersionAtOfComplement C I J ∞ (g ∘ f) x) :
    IsImmersionAtOfComplement C I J ∞ g (f x) := by
  let c := h.domChart.lift_openEmbedding hf
  have hc : c ∈ maximalAtlas I ∞ T :=
    c.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_lift_openEmbedding I I I f hf hs h.domChart
        (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas))
      (contMDiffOn_lift_openEmbedding_symm I I I f hf hs.contMDiff h.domChart
        (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas))
  have hinv : (hs x).localInverse (f x) = x :=
    (hs x).localInverse_left_inv (hs x).localInverse_mem_target
  have hg : ContinuousAt g (f x) := by
    have hgf : ContinuousAt (g ∘ f) ((hs x).localInverse (f x)) := hinv.symm ▸ h.continuousAt
    have hcomp := hgf.comp (hs x).contMDiffAt_localInverse.continuousAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hs x).localInverse_open_source.mem_nhds (hs x).localInverse_mem_source] with y hy
    exact congrArg g ((hs x).localInverse_right_inv hy).symm
  apply IsImmersionAtOfComplement.mk_of_continuousAt hg h.equiv c h.codChart
    ⟨x, h.mem_domChart_source, rfl⟩ h.mem_codChart_source hc h.codChart_mem_maximalAtlas
  intro z hz
  exact h.writtenInCharts hz
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ImmersionLiftSource.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev CappedCollarE3 := EuclideanSpace ℝ (Fin 3)
private abbrev CappedCollarE2 := EuclideanSpace ℝ (Fin 2)
private abbrev CappedCollarS2 := Metric.sphere (0 : CappedCollarE3) 1
private abbrev CappedCollarIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev CappedCollarIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev CappedCollarIH := ModelProd CappedCollarE2 (EuclideanHalfSpace 1)
private local instance : Fact (Module.finrank ℝ CappedCollarE3 = 2 + 1) := ⟨by simp⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CappedCollarIC I ∞ (f i))
local notation "CoreCappedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteCoreInclusion_collar_isSmoothEmbedding (b : ι × Bool) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
      halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsSmoothEmbedding CappedCollarIR (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj ∘
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CoreCappedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let N := finiteCapNeighborhoodOpens hL hδ f hf hdisj b
  let D := finiteCapNeighborhoodDiffeomorph I hdim hL hδ f hf hdisj hs b
  let ρ := retainedRadialMap (B := cuttingCollarWidth (precision b.1)) hL
  have hρ : IsSmoothEmbedding CappedCollarIR (𝓡 3) ∞ ρ :=
    isSmoothEmbedding_retainedRadialMap hL (cuttingCollarWidth_pos (hδ b.1))
  have hN : IsSmoothEmbedding CappedCollarIR (𝓡 3) ∞ (D.symm ∘ ρ) :=
    isSmoothEmbedding_diffeomorph_comp CappedCollarIR (𝓡 3) ρ hρ D.symm
  have hQ : IsSmoothEmbedding CappedCollarIR (𝓡 3) ∞ (Subtype.val ∘ (D.symm ∘ ρ)) :=
    isSmoothEmbedding_fromOpen CappedCollarIR (𝓡 3) N (D.symm ∘ ρ) hN
  have heq : Subtype.val ∘ (D.symm ∘ ρ) =
      finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj ∘
        cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b := by
    funext q
    let p : N := ⟨finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q), Or.inr ⟨q, rfl⟩⟩
    have hp : D p = ρ q := by
      apply Subtype.ext
      exact finiteCapNeighborhoodHomeomorph_collar hL hδ f hf hdisj b q
    change (D.symm (ρ q)).val = p.val
    rw [← hp, D.symm_apply_apply]
  exact heq ▸ hQ

include hs in
theorem finiteCoreInclusion_isImmersionAt_collar (b : ι × Bool)
    (q : CappedCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    let : ChartedSpace CappedCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsImmersionAtOfComplement Unit CappedCollarIR (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace CappedCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold CappedCollarIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace CappedCollarE3 CoreCappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  have h := (finiteCoreInclusion_collar_isSmoothEmbedding I hdim hL hδ f hf hdisj hs b).isImmersion.isImmersionAt q
  have hUnit := isImmersionAtOfComplement_unit_of_equalDimension CappedCollarIR (𝓡 3) _ q h (by simp)
  exact isImmersionAtOfComplement_lift_source CappedCollarIR (𝓡 3) _
    (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b)
    (cuttingCollarMap_isLocalDiffeomorph I hdim hδ f hf hdisj hs b) _ q hUnit
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedInterior.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev CappedInteriorE3 := EuclideanSpace ℝ (Fin 3)
private abbrev CappedInteriorE2 := EuclideanSpace ℝ (Fin 2)
private abbrev CappedInteriorIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev CappedInteriorIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev CappedInteriorIH := ModelProd CappedInteriorE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CappedInteriorIC I ∞ (f i))
local notation "CappedInteriorQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

include hs in
theorem finiteCoreInclusion_isImmersionAt_interior (x : coreInteriorDomain f) :
    let : ChartedSpace CappedInteriorIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    let : ChartedSpace CappedInteriorE3 CappedInteriorQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsImmersionAtOfComplement Unit CappedInteriorIR (𝓡 3) ∞
      (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj)
      (coreInteriorInclusion f x) := by
  let : ChartedSpace CappedInteriorIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold CappedInteriorIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let : ChartedSpace CappedInteriorE3 CappedInteriorQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CappedInteriorQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  let old := finiteCoreInteriorMap hL hδ f (fun i => (hf i).injective) hdisj
  let a := (coreInteriorModelDiffeomorph I hdim (chartAt H x x)).2 - 1
  let ψ := coreAmbientNormalizingHomeomorph I hdim a 1 (by norm_num)
  let ψ₀ := coreAmbientNormalizingHomeomorph I hdim 0 1 (by norm_num)
  let A := modelThreeDiffeomorph I hdim
  let Alinear := (LinearEquiv.ofFinrankEq (R := ℝ) E CappedInteriorE3 (by simpa using hdim)).toContinuousLinearEquiv
  let e := (chartAt H x).transHomeomorph ((ψ.symm.trans ψ₀).trans A.toHomeomorph)
  let hi := isOpenEmbedding_finiteCoreInteriorMap hL hδ f hf hdisj
  let d := e.lift_openEmbedding hi
  let c := cutCoreInteriorHalfChart I hdim f x
  have ho : IsLocalDiffeomorph I (𝓡 3) ∞ old := isLocalDiffeomorph_finiteCoreInteriorMap I hdim hL hδ f hf hdisj hs
  have hn : ContMDiff I I ∞ (ψ₀ ∘ ψ.symm) :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim 0 1 (by norm_num)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim a 1 (by norm_num))
  have hn' : ContMDiff I I ∞ (ψ ∘ ψ₀.symm) :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim a 1 (by norm_num)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim 0 1 (by norm_num))
  have he : ContMDiffOn I (𝓡 3) ∞ e e.source :=
    (A.contMDiff.comp hn).comp_contMDiffOn (contMDiffOn_chart (I := I) (n := ∞) (x := x))
  have he' : ContMDiffOn (𝓡 3) I ∞ e.symm e.target :=
    (contMDiffOn_chart_symm (I := I) (n := ∞) (x := x)).comp
      (hn'.comp A.symm.contMDiff).contMDiffOn (fun _ hz => hz)
  have hd : d ∈ maximalAtlas (𝓡 3) ∞ CappedInteriorQ :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_lift_openEmbedding I (𝓡 3) (𝓡 3) old hi ho e he)
      (contMDiffOn_lift_openEmbedding_symm I (𝓡 3) (𝓡 3) old hi ho.contMDiff e he')
  have hc : c ∈ maximalAtlas CappedInteriorIR ∞ (cutCore f) := subset_maximalAtlas (Or.inl ⟨x, rfl⟩)
  let Lnormal := (ContinuousLinearEquiv.prodUnique ℝ (CappedInteriorE2 × EuclideanSpace ℝ (Fin 1)) Unit).trans
    ((coreBoundaryAmbientLinearEquiv hdim).trans Alinear)
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (isClosedEmbedding_finiteCoreInclusion hL hδ f hf hdisj).continuous.continuousAt
    Lnormal c d (cutCoreInteriorHalfChart_mem I hdim f x)
    ⟨x, mem_chart_source H x, rfl⟩ hc hd
  intro z hz
  have hzold := hz.2
  rw [cutCoreInteriorHalfChart_target_original] at hzold
  have hchart := (chartAt H x).right_inv hzold.2
  change d (finiteCoreInclusion hL hδ f (fun i => (hf i).injective) hdisj (c.symm (CappedInteriorIR.symm z))) = Lnormal (z, 0)
  dsimp only [c]
  rw [cutCoreInteriorHalfChart_symm_original]
  change d (old ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a)))) = Lnormal (z, 0)
  dsimp only [d]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change A (ψ₀ (ψ.symm (chartAt H x ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a)))))) = Lnormal (z, 0)
  change chartAt H x ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
    ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a))) =
      (coreInteriorModelDiffeomorph I hdim).symm
        ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a) at hchart
  rw [hchart]
  have hψ : ψ.symm ((coreInteriorModelDiffeomorph I hdim).symm
      ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a)) =
        ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0) := by
    apply ψ.injective
    rw [ψ.apply_symm_apply]
    change (coreInteriorModelDiffeomorph I hdim).symm
      ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0 + a) =
        (coreInteriorModelDiffeomorph I hdim).symm
          ((CappedInteriorIR.symm z).1, a + 1 * (CappedInteriorIR.symm z).2.val 0)
    simp only [one_mul, add_comm]
  rw [hψ]
  change Alinear (I (ψ₀ ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0))) = Lnormal (z, 0)
  rw [coreAmbientNormalizingHomeomorph_extend]
  simp only [one_mul, zero_add]
  have hzcoords : ((CappedInteriorIR.symm z).1, (CappedInteriorIR.symm z).2.val 0) =
      (z.1, z.2 0) :=
    congrArg (fun v : CappedInteriorE2 × EuclideanSpace ℝ (Fin 1) => (v.1, v.2 0))
      (CappedInteriorIR.right_inv (by rw [← CappedInteriorIR.target_eq]; exact hz.1))
  rw [hzcoords]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/FiniteCoreCappedInterior.lean ======
