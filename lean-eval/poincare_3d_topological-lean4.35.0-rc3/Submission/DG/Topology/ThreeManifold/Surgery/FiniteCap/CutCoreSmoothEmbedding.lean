-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreAmbientSmooth.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorImmersion.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarImmersion.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothEmbedding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreIntrinsicBoundary
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CoreAmbientCoordinates
import Submission.DG.Topology.Manifold.SmoothLiftedCharts

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreAmbientSmooth.lean ======
section


set_option autoImplicit false
noncomputable section
open IsManifold
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev AmbientE2 := EuclideanSpace ℝ (Fin 2)
private abbrev AmbientIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev AmbientIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev AmbientIH := ModelProd AmbientE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph AmbientIC I ∞ (f i))

include hs in
theorem cutCore_ambientInclusion_contMDiff :
    let : ChartedSpace AmbientIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    ContMDiff AmbientIR I ∞ (Subtype.val : cutCore f → M) := by
  let : ChartedSpace AmbientIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold AmbientIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  intro p
  obtain ⟨e, he, hp⟩ := cutCoreBoundaryAtlas_covers I hdim hδ f hf hdisj p
  have ha : e ∈ maximalAtlas AmbientIR ∞ (cutCore f) :=
    subset_maximalAtlas he
  have hR : ContMDiffOn AmbientIR I ∞ (fun z : AmbientIH => (e.symm z).val) e.target := by
    rcases he with ⟨x, rfl⟩ | ⟨⟨b, q⟩, rfl⟩
    · exact cutCoreInteriorHalfChart_symm_ambient_contMDiffOn I hdim f x
    · exact cutCoreCollarHalfChart_symm_ambient_contMDiffOn I hδ f hdisj
        (fun i => (hs i).contMDiff) hf b q
  have hc : ContMDiffAt AmbientIR AmbientIR ∞ e p := contMDiffAt_of_mem_maximalAtlas ha hp
  have hcomp := (hR.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).comp p hc
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact (congrArg Subtype.val (e.left_inv hq)).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreAmbientSmooth.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorImmersion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ImmInteriorE2 := EuclideanSpace ℝ (Fin 2)
private abbrev ImmInteriorIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev ImmInteriorIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev ImmInteriorIH := ModelProd ImmInteriorE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph ImmInteriorIC I ∞ (f i))

include hs in
theorem cutCore_ambientInclusion_isImmersionAt_interior (x : coreInteriorDomain f) :
    let : ChartedSpace ImmInteriorIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsImmersionAtOfComplement Unit ImmInteriorIR I ∞ (Subtype.val : cutCore f → M)
      (coreInteriorInclusion f x) := by
  let : ChartedSpace ImmInteriorIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ImmInteriorIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let a := (coreInteriorModelDiffeomorph I hdim (chartAt H x x)).2 - 1
  let ψ := coreAmbientNormalizingHomeomorph I hdim a 1 (by norm_num)
  let ψ₀ := coreAmbientNormalizingHomeomorph I hdim 0 1 (by norm_num)
  let c := cutCoreInteriorHalfChart I hdim f x
  let d := (chartAt H x.val).transHomeomorph (ψ.symm.trans ψ₀)
  have hd : d ∈ maximalAtlas I ∞ M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact ((coreAmbientNormalizingHomeomorph_contMDiff I hdim 0 1 (by norm_num)).comp
        (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim a 1 (by norm_num))).comp_contMDiffOn
          (contMDiffOn_chart (I := I) (n := ∞) (x := x.val))
    · exact (contMDiffOn_chart_symm (I := I) (n := ∞) (x := x.val)).comp
        (((coreAmbientNormalizingHomeomorph_contMDiff I hdim a 1 (by norm_num)).comp
          (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim 0 1 (by norm_num))).contMDiffOn)
        (fun _ hz => hz)
  have hc : c ∈ maximalAtlas ImmInteriorIR ∞ (cutCore f) := subset_maximalAtlas (Or.inl ⟨x, rfl⟩)
  let L := (ContinuousLinearEquiv.prodUnique ℝ (ImmInteriorE2 × EuclideanSpace ℝ (Fin 1)) Unit).trans
    (coreBoundaryAmbientLinearEquiv hdim)
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt L c d
    (cutCoreInteriorHalfChart_mem I hdim f x) (mem_chart_source H x.val) hc hd
  intro z hz
  have hzcore : ImmInteriorIR.symm z ∈ c.target := by
    exact hz.2
  have hzold := hzcore
  rw [cutCoreInteriorHalfChart_target_original] at hzold
  have hchart := (chartAt H x).right_inv hzold.2
  change I (d ((c.extend ImmInteriorIR).symm z).val) = L (z, 0)
  change I (ψ₀ (ψ.symm (chartAt H x.val ((c.symm (ImmInteriorIR.symm z)).val)))) = L (z, 0)
  dsimp only [c]
  rw [cutCoreInteriorHalfChart_symm_original]
  change I (ψ₀ (ψ.symm (chartAt H x ((chartAt H x).symm
    ((coreInteriorModelDiffeomorph I hdim).symm
      ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0 + a)))))) = L (z, 0)
  rw [hchart]
  have hψ : ψ.symm ((coreInteriorModelDiffeomorph I hdim).symm
      ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0 + a)) =
        ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0) := by
    apply ψ.injective
    rw [ψ.apply_symm_apply]
    change (coreInteriorModelDiffeomorph I hdim).symm
      ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0 + a) =
        (coreInteriorModelDiffeomorph I hdim).symm
          ((ImmInteriorIR.symm z).1, a + 1 * (ImmInteriorIR.symm z).2.val 0)
    simp only [one_mul, add_comm]
  rw [hψ]
  have hext := coreAmbientNormalizingHomeomorph_extend I hdim 0 1 (by norm_num)
    (((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0) : ModelProd ImmInteriorE2 ℝ)
  change I (ψ₀ ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0)) = L (z, 0)
  rw [hext]
  simp only [one_mul, zero_add]
  have hzcoords : ((ImmInteriorIR.symm z).1, (ImmInteriorIR.symm z).2.val 0) =
      (z.1, z.2 0) :=
    congrArg (fun v : ImmInteriorE2 × EuclideanSpace ℝ (Fin 1) => (v.1, v.2 0))
      (ImmInteriorIR.right_inv (by rw [← ImmInteriorIR.target_eq]; exact hz.1))
  rw [hzcoords]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorImmersion.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarImmersion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold IsManifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ImmCollarE3 := EuclideanSpace ℝ (Fin 3)
private abbrev ImmCollarE2 := EuclideanSpace ℝ (Fin 2)
private abbrev ImmCollarS2 := Metric.sphere (0 : ImmCollarE3) 1
private abbrev ImmCollarIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev ImmCollarIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev ImmCollarIH := ModelProd ImmCollarE2 (EuclideanHalfSpace 1)
private abbrev ImmCollarH := ModelProd ImmCollarE2 ℝ
private local instance : Fact (Module.finrank ℝ ImmCollarE3 = 2 + 1) := ⟨by simp⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph ImmCollarIC I ∞ (f i))

include hs in
theorem cutCore_ambientInclusion_isImmersionAt_collar (b : ι × Bool)
    (q : ImmCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :
    let : ChartedSpace ImmCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsImmersionAtOfComplement Unit ImmCollarIR I ∞ (Subtype.val : cutCore f → M)
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) := by
  let : Nonempty H := ⟨I.symm 0⟩
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace ImmCollarIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold ImmCollarIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  let κ := cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b
  let qb := cuttingCollarCylinderMap (hδ b.1) b.2 q
  let ψ := coreAmbientNormalizingHomeomorph I hdim (-1) (cuttingSign b.2) (cuttingSign_sq b.2)
  let e := (chartAt ImmCollarH qb).transHomeomorph ψ
  let d := e.lift_openEmbedding (hf b.1)
  let c := cutCoreCollarHalfChart hδ f hf hdisj b q
  have he : ContMDiffOn ImmCollarIC I ∞ e e.source :=
    (coreAmbientNormalizingHomeomorph_contMDiff I hdim (-1) (cuttingSign b.2) (cuttingSign_sq b.2)).comp_contMDiffOn
      (contMDiffOn_chart (I := ImmCollarIC) (n := ∞) (x := qb))
  have he' : ContMDiffOn I ImmCollarIC ∞ e.symm e.target :=
    (contMDiffOn_chart_symm (I := ImmCollarIC) (n := ∞) (x := qb)).comp
      (coreAmbientNormalizingHomeomorph_symm_contMDiff I hdim (-1) (cuttingSign b.2) (cuttingSign_sq b.2)).contMDiffOn
      (fun _ hz => hz)
  have hd : d ∈ maximalAtlas I ∞ M :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_lift_openEmbedding ImmCollarIC I I (f b.1) (hf b.1) (hs b.1) e he)
      (contMDiffOn_lift_openEmbedding_symm ImmCollarIC I I (f b.1) (hf b.1) (hs b.1).contMDiff e he')
  have hc : c ∈ maximalAtlas ImmCollarIR ∞ (cutCore f) := subset_maximalAtlas (Or.inr ⟨⟨b, q⟩, rfl⟩)
  let L := (ContinuousLinearEquiv.prodUnique ℝ (ImmCollarE2 × EuclideanSpace ℝ (Fin 1)) Unit).trans
    (coreBoundaryAmbientLinearEquiv hdim)
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt L c d
    (cutCoreCollarHalfChart_mem hδ f hf hdisj b q) ⟨qb, mem_chart_source ImmCollarH qb, rfl⟩ hc hd
  intro z hz
  let r := (chartAt ImmCollarIH q).symm (ImmCollarIR.symm z)
  have hright : chartAt ImmCollarIH q r = ImmCollarIR.symm z :=
    (chartAt ImmCollarIH q).right_inv hz.2
  have hfirst : (chartAt (EuclideanSpace ℝ (Fin 2)) q.1 r.1) = (ImmCollarIR.symm z).1 :=
    congrArg (fun v : ImmCollarIH => v.1) hright
  have hheight : r.2.val = (ImmCollarIR.symm z).2.val 0 := by
    have hh := congrArg (fun v : ImmCollarIH => v.2.val 0) hright
    change (extChartAt (𝓡∂ 1) q.2 r.2) 0 = (ImmCollarIR.symm z).2.val 0 at hh
    rw [halfClosedInterval_extChartAt_apply] at hh
    simpa only [sub_zero] using hh
  change I (d ((c.extend ImmCollarIR).symm z).val) = L (z, 0)
  change I (d (f b.1 (cuttingCollarCylinderMap (hδ b.1) b.2 r))) = L (z, 0)
  dsimp only [d]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change I (ψ (chartAt ImmCollarH qb (cuttingCollarCylinderMap (hδ b.1) b.2 r))) = L (z, 0)
  rw [coreAmbientNormalizingHomeomorph_extend]
  change (coreAmbientLinearEquiv hdim).symm
    (chartAt (EuclideanSpace ℝ (Fin 2)) q.1 r.1,
      -1 + cuttingSign b.2 * (cuttingSign b.2 + cuttingSign b.2 * r.2.val)) = L (z, 0)
  have hsigned : -1 + cuttingSign b.2 * (cuttingSign b.2 + cuttingSign b.2 * r.2.val) = r.2.val := by
    calc
      _ = -1 + (cuttingSign b.2) ^ 2 * (1 + r.2.val) := by ring
      _ = r.2.val := by rw [cuttingSign_sq]; ring
  rw [hsigned, hfirst, hheight]
  have hzcoords : ((ImmCollarIR.symm z).1, (ImmCollarIR.symm z).2.val 0) =
      (z.1, z.2 0) :=
    congrArg (fun v : ImmCollarE2 × EuclideanSpace ℝ (Fin 1) => (v.1, v.2 0))
      (ImmCollarIR.right_inv (by rw [← ImmCollarIR.target_eq]; exact hz.1))
  rw [hzcoords]
  rfl
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarImmersion.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothEmbedding.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev EmbeddedE2 := EuclideanSpace ℝ (Fin 2)
private abbrev EmbeddedIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev EmbeddedIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev EmbeddedIH := ModelProd EmbeddedE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph EmbeddedIC I ∞ (f i))

include hs in
theorem cutCore_ambientInclusion_isSmoothEmbedding :
    let : ChartedSpace EmbeddedIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsSmoothEmbedding EmbeddedIR I ∞ (Subtype.val : cutCore f → M) := by
  let : ChartedSpace EmbeddedIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  refine ⟨?_, _root_.Topology.IsEmbedding.subtypeVal⟩
  suffices h : IsImmersionOfComplement Unit EmbeddedIR I ∞ (Subtype.val : cutCore f → M) from h.isImmersion
  intro p
  by_cases hp : p.val ∈ interior (cutCore f)
  · exact cutCore_ambientInclusion_isImmersionAt_interior I hdim hδ f hf hdisj hs ⟨p.val, hp⟩
  · have hfront : p ∈ range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
      rw [range_cuttingSphereAttachment hδ f hf hdisj]
      exact ⟨subset_closure p.property, hp⟩
    obtain ⟨⟨b, y⟩, he⟩ := hfront
    let q : _ × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) :=
      (y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
    have hq : cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q = p :=
      (cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y).trans he
    have h : IsImmersionAtOfComplement Unit EmbeddedIR I ∞ (Subtype.val : cutCore f → M)
        (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q) :=
      cutCore_ambientInclusion_isImmersionAt_collar I hdim hδ f hf hdisj hs b q
    exact hq ▸ h
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothEmbedding.lean ======
