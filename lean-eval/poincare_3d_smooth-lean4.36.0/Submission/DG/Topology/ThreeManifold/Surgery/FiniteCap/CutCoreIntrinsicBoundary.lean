-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCorePositiveCollar.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarToInterior.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorToCollar.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothManifold.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreIntrinsicBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.HalfClosedIntervalSmoothMaps
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarSmooth
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.PositiveCuttingCoordinates
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CoreInteriorCoordinates
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreInteriorCollar
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCorePositiveCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev PosE3 := EuclideanSpace ℝ (Fin 3)
private abbrev PosS2 := Metric.sphere (0 : PosE3) 1
private abbrev PosIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev PosIR := (𝓡 2).prod (𝓡∂ 1)
private local instance : Fact (Module.finrank ℝ PosE3 = 2 + 1) := ⟨by simp⟩

def positiveCuttingCollarInclusion (B : ℝ) : positiveCuttingCylinder B → PosS2 × Ico (0 : ℝ) B :=
  fun q => (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2⟩)

theorem positiveCuttingCollarInclusion_contMDiff {B : ℝ} (hB : 0 < B) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
    ContMDiff PosIC PosIR ∞ (positiveCuttingCollarInclusion B) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) B) := halfClosedIntervalChartedSpace hB
  have hf : ContMDiff PosIC (𝓡 2) ∞ (fun q : positiveCuttingCylinder B => q.val.1) :=
    contMDiff_fst.comp (contMDiff_subtype_val (I := PosIC) (U := positiveCuttingCylinder B))
  have ht : ContMDiff PosIC 𝓘(ℝ) ∞ (fun q : positiveCuttingCylinder B => q.val.2) :=
    contMDiff_snd.comp (contMDiff_subtype_val (I := PosIC) (U := positiveCuttingCylinder B))
  exact hf.prodMk (contMDiff_halfClosedInterval_of_val PosIC hB
    (fun q : positiveCuttingCylinder B => ⟨q.val.2, q.property.1.le, q.property.2⟩) ht)

def cuttingPositiveCylinderMap {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    positiveCuttingCylinder (cuttingCollarWidth δ) → bufferedCylinder δ :=
  cuttingCollarCylinderMap hδ b ∘ positiveCuttingCollarInclusion (cuttingCollarWidth δ)

theorem cuttingPositiveCylinderMap_contMDiff {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ContMDiff PosIC PosIC ∞ (cuttingPositiveCylinderMap hδ b) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth δ)) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  exact (cuttingCollarCylinderMap_contMDiff hδ b).comp
    (positiveCuttingCollarInclusion_contMDiff (cuttingCollarWidth_pos hδ))

theorem cuttingPositiveCylinderMap_injective {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    Injective (cuttingPositiveCylinderMap hδ b) := by
  intro q r he
  have hα := (isEmbedding_cuttingCollarCylinderMap hδ b).injective he
  have h₁ : q.val.1 = r.val.1 := congrArg
    (fun z : PosS2 × Ico (0 : ℝ) (cuttingCollarWidth δ) => z.1) hα
  have h₂ : q.val.2 = r.val.2 := congrArg
    (fun z : PosS2 × Ico (0 : ℝ) (cuttingCollarWidth δ) => z.2.val) hα
  exact Subtype.ext (Prod.ext h₁ h₂)

theorem cuttingPositiveCylinderMap_mfderiv {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (q : positiveCuttingCylinder (cuttingCollarWidth δ)) :
    mfderiv PosIC PosIC (cuttingPositiveCylinderMap hδ b) q =
      mfderiv PosIC PosIC (cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
        (cuttingSign b) (cuttingSign b) (cuttingSign_sq b)) q.val := by
  let D := cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
    (cuttingSign b) (cuttingSign b) (cuttingSign_sq b)
  have hκ := cuttingPositiveCylinderMap_contMDiff hδ b
  have hl := mfderiv_comp q
    ((contMDiff_subtype_val (I := PosIC) (U := bufferedCylinder δ) (n := ∞)).mdifferentiableAt (by simp))
    (hκ.mdifferentiableAt (by simp))
  have hr := mfderiv_comp q (D.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := PosIC) (U := positiveCuttingCylinder (cuttingCollarWidth δ)) (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val] at hl hr
  dsimp only [TangentSpace] at hl hr ⊢
  have hraw : (Subtype.val : bufferedCylinder δ → PosS2 × ℝ) ∘ cuttingPositiveCylinderMap hδ b =
      D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ) := rfl
  rw [hraw] at hl
  apply ContinuousLinearMap.ext
  intro v
  have hlv : mfderiv PosIC PosIC (D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ)) q v =
      mfderiv PosIC PosIC (cuttingPositiveCylinderMap hδ b) q v :=
    congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => L v) hl
  have hrv : mfderiv PosIC PosIC (D ∘ (Subtype.val : positiveCuttingCylinder (cuttingCollarWidth δ) → PosS2 × ℝ)) q v =
      mfderiv PosIC PosIC D q.val v := congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => L v) hr
  exact hlv.symm.trans hrv

theorem cuttingPositiveCylinderMap_isLocalDiffeomorph {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    IsLocalDiffeomorph PosIC PosIC ∞ (cuttingPositiveCylinderMap hδ b) := by
  apply isLocalDiffeomorph_of_injective_mfderiv _ (cuttingPositiveCylinderMap_contMDiff hδ b) _ rfl
  intro q
  rw [cuttingPositiveCylinderMap_mfderiv]
  exact ((cylinderAxialDiffeomorph (I := 𝓡 2) (M := PosS2)
    (cuttingSign b) (cuttingSign b) (cuttingSign_sq b)).isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q.val).injective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M]
variable {ι : Type*} {precision : ι → ℝ}

theorem cuttingPositiveAmbient_isLocalDiffeomorph
    (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hs : ∀ i, IsLocalDiffeomorph PosIC I ∞ (f i)) (b : ι × Bool) :
    IsLocalDiffeomorph PosIC I ∞ (f b.1 ∘ cuttingPositiveCylinderMap (hδ b.1) b.2) :=
  fun q => ((cuttingPositiveCylinderMap_isLocalDiffeomorph (hδ b.1) b.2) q).comp I M
    (hs b.1 (cuttingPositiveCylinderMap (hδ b.1) b.2 q))
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCorePositiveCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarToInterior.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ToInteriorE3 := EuclideanSpace ℝ (Fin 3)
private abbrev ToInteriorS2 := Metric.sphere (0 : ToInteriorE3) 1
private abbrev ToInteriorIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev ToInteriorIC := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {ι : Type*} {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCoreCollarHalfChart_to_interior_contMDiff
    (hs : ∀ i, ContMDiff ToInteriorIC I ∞ (f i)) (b : ι × Bool)
    (q : ToInteriorS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)))
    (x : coreInteriorDomain f) :
    ContMDiffOn ToInteriorIR ToInteriorIR ∞
      ((cutCoreCollarHalfChart hδ f hf hdisj b q).symm.trans (cutCoreInteriorHalfChart I hdim f x))
      ((cutCoreCollarHalfChart hδ f hf hdisj b q).symm.trans (cutCoreInteriorHalfChart I hdim f x)).source := by
  intro z hz
  have hF := (cutCoreCollarHalfChart_symm_ambient_contMDiffOn I hδ f hdisj hs hf b q).contMDiffAt
    ((cutCoreCollarHalfChart hδ f hf hdisj b q).open_target.mem_nhds hz.1)
  exact (cutCoreInteriorHalfChart_comp_contMDiffAt I hdim f ToInteriorIR
    (cutCoreCollarHalfChart hδ f hf hdisj b q).symm x z hF hz.2).contMDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreCollarToInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorToCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold Filter
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev ToCollarE3 := EuclideanSpace ℝ (Fin 3)
private abbrev ToCollarE2 := EuclideanSpace ℝ (Fin 2)
private abbrev ToCollarS2 := Metric.sphere (0 : ToCollarE3) 1
private abbrev ToCollarIH := ModelProd ToCollarE2 (EuclideanHalfSpace 1)
private abbrev ToCollarIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev ToCollarIC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ ToCollarE3 = 2 + 1) := ⟨by simp⟩
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCoreInteriorHalfChart_to_collar_contMDiff
    (hs : ∀ i, IsLocalDiffeomorph ToCollarIC I ∞ (f i)) (b : ι × Bool)
    (q : ToCollarS2 × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)))
    (x : coreInteriorDomain f) :
    ContMDiffOn ToCollarIR ToCollarIR ∞
      ((cutCoreInteriorHalfChart I hdim f x).symm.trans (cutCoreCollarHalfChart hδ f hf hdisj b q))
      ((cutCoreInteriorHalfChart I hdim f x).symm.trans (cutCoreCollarHalfChart hδ f hf hdisj b q)).source := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let c := cutCoreInteriorHalfChart I hdim f x
  let e := cutCoreCollarHalfChart hδ f hf hdisj b q
  let R : ToCollarIH → M := fun z => (c.symm z).val
  let F := f b.1 ∘ cuttingPositiveCylinderMap (hδ b.1) b.2
  let α := positiveCuttingCollarInclusion (cuttingCollarWidth (precision b.1))
  have hF : IsLocalDiffeomorph ToCollarIC I ∞ F := cuttingPositiveAmbient_isLocalDiffeomorph I hδ f hs b
  have hinj : Injective F := (hf b.1).injective.comp (cuttingPositiveCylinderMap_injective (hδ b.1) b.2)
  have hα : ContMDiff ToCollarIC ToCollarIR ∞ α :=
    positiveCuttingCollarInclusion_contMDiff (cuttingCollarWidth_pos (hδ b.1))
  have hparam (z : ToCollarIH) (hz : z ∈ (c.symm.trans e).source) :
      ∃ u : positiveCuttingCylinder (cuttingCollarWidth (precision b.1)),
        α u ∈ (chartAt ToCollarIH q).source ∧
        e (c.symm z) = chartAt ToCollarIH q (α u) ∧ F u = R z := by
    obtain ⟨r, hr, he⟩ := hz.2
    change cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b r = c.symm z at he
    have hI : (c.symm z).val ∈ interior (cutCore f) := by
      dsimp only [c]
      rw [cutCoreInteriorHalfChart_symm_original]
      exact ((chartAt H x).symm ((coreInteriorModelDiffeomorph I hdim).symm
        (z.1, z.2.val 0 + ((coreInteriorModelDiffeomorph I hdim (chartAt H x x)).2 - 1)))).property
    have hpos : 0 < r.2.val := by
      apply (cuttingCollar_interior_iff hδ f hf hdisj b r).mp
      exact (congrArg Subtype.val he).symm ▸ hI
    let u : positiveCuttingCylinder (cuttingCollarWidth (precision b.1)) :=
      ⟨(r.1, r.2.val), hpos, r.2.property.2⟩
    have hur : α u = r := rfl
    refine ⟨u, hur.symm ▸ hr, ?_, ?_⟩
    · rw [← he]
      exact (cutCoreCollarHalfChart_apply hδ f hf hdisj b q r).trans (congrArg (chartAt ToCollarIH q) hur.symm)
    · change (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b (α u)).val = (c.symm z).val
      rw [hur]
      exact congrArg Subtype.val he
  intro z hz
  obtain ⟨u, hu, he, hFu⟩ := hparam z hz
  have hR : ContMDiffAt ToCollarIR I ∞ R z :=
    (cutCoreInteriorHalfChart_symm_ambient_contMDiffOn I hdim f x).contMDiffAt
      (c.open_target.mem_nhds hz.1)
  have hlocal : ContMDiffAt I ToCollarIC ∞ (hF u).localInverse (R z) := by
    rw [← hFu]
    exact (hF u).contMDiffAt_localInverse
  have hmem : R z ∈ (hF u).localInverse.source := by
    rw [← hFu]
    exact (hF u).localInverse_mem_source
  have hInv : (hF u).localInverse (R z) = u :=
    hinj (((hF u).localInverse_right_inv hmem).trans hFu.symm)
  have hchart : ContMDiffAt ToCollarIR ToCollarIR ∞ (chartAt ToCollarIH q)
      (α ((hF u).localInverse (R z))) := by
    rw [hInv]
    exact (contMDiffOn_chart (I := ToCollarIR) (n := ∞) (x := q)).contMDiffAt
      ((chartAt ToCollarIH q).open_source.mem_nhds hu)
  let G : ToCollarIH → ToCollarIH := fun y => chartAt ToCollarIH q (α ((hF u).localInverse (R y)))
  have hG : ContMDiffAt ToCollarIR ToCollarIR ∞ G z :=
    hchart.comp z (hα.contMDiffAt.comp z (hlocal.comp z hR))
  have hn : ∀ᶠ y in 𝓝 z, R y ∈ (hF u).localInverse.source :=
    hR.continuousAt.preimage_mem_nhds ((hF u).localInverse_open_source.mem_nhds hmem)
  have heq : (fun y => e (c.symm y)) =ᶠ[𝓝 z] G := by
    filter_upwards [(c.symm.trans e).open_source.mem_nhds hz, hn] with y hy hny
    obtain ⟨v, _, hev, hFv⟩ := hparam y hy
    have hiv : (hF u).localInverse (R y) = v :=
      hinj (((hF u).localInverse_right_inv hny).trans hFv.symm)
    exact hev.trans (congrArg (fun t => chartAt ToCollarIH q (α t)) hiv.symm)
  exact (hG.congr_of_eventuallyEq heq).contMDiffWithinAt
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CoreInteriorToCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothManifold.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev CoreSmoothE2 := EuclideanSpace ℝ (Fin 2)
private abbrev CoreSmoothIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev CoreSmoothIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev CoreSmoothIH := ModelProd CoreSmoothE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))

theorem cutCore_isManifold
    (hs : ∀ i, IsLocalDiffeomorph CoreSmoothIC I ∞ (f i)) :
    let : ChartedSpace CoreSmoothIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsManifold CoreSmoothIR ∞ (cutCore f) := by
  let : ChartedSpace CoreSmoothIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  apply isManifold_of_contDiffOn CoreSmoothIR ∞ (cutCore f)
  intro e e' he he'
  have hT : ContMDiffOn CoreSmoothIR CoreSmoothIR ∞ (e.symm.trans e') (e.symm.trans e').source := by
    change e ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj at he
    change e' ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj at he'
    rcases he with ⟨p, rfl⟩ | ⟨⟨b, q⟩, rfl⟩
    · rcases he' with ⟨p', rfl⟩ | ⟨⟨b', q'⟩, rfl⟩
      · exact cutCoreInteriorHalfChart_contMDiff_transition I hdim f p p'
      · exact cutCoreInteriorHalfChart_to_collar_contMDiff I hdim hδ f hf hdisj hs b' q' p
    · rcases he' with ⟨p', rfl⟩ | ⟨⟨b', q'⟩, rfl⟩
      · exact cutCoreCollarHalfChart_to_interior_contMDiff I hdim hδ f hf hdisj (fun i => (hs i).contMDiff) b q p'
      · exact cutCoreCollarHalfChart_contMDiff_transition hδ f hf hdisj b b' q q'
  have hcoord := hT.comp
    (CoreSmoothIR.contMDiffOn_symm.mono
      (inter_subset_right : CoreSmoothIR.symm ⁻¹' (e.symm.trans e').source ∩ range CoreSmoothIR ⊆ range CoreSmoothIR))
    (fun z hz => hz.1)
  exact (CoreSmoothIR.contMDiff.comp_contMDiffOn hcoord).contDiffOn
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreSmoothManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreIntrinsicBoundary.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev CoreBoundaryE2 := EuclideanSpace ℝ (Fin 2)
private abbrev CoreBoundaryIR := (𝓡 2).prod (𝓡∂ 1)
private abbrev CoreBoundaryIC := (𝓡 2).prod 𝓘(ℝ)
private abbrev CoreBoundaryIH := ModelProd CoreBoundaryE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph CoreBoundaryIC I ∞ (f i))

private theorem coreBoundary_model_interior (z : CoreBoundaryIH) :
    CoreBoundaryIR z ∈ interior (range CoreBoundaryIR) ↔ 0 < z.2.val 0 := by
  simp only [CoreBoundaryIR, ModelWithCorners.range_prod, interior_prod_eq,
    ModelWithCorners.Boundaryless.range_eq_univ, interior_univ,
    interior_range_modelWithCornersEuclideanHalfSpace, mem_prod, mem_univ, true_and]
  rfl

include hs in
private theorem coreBoundary_chart_interior
    (e : OpenPartialHomeomorph (cutCore f) CoreBoundaryIH)
    (he : e ∈ cutCoreBoundaryAtlas I hdim hδ f hf hdisj)
    (p : cutCore f) (hp : p ∈ e.source) :
    let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    CoreBoundaryIR.IsInteriorPoint p ↔ 0 < (e p).2.val 0 := by
  let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold CoreBoundaryIR ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  dsimp only
  have ha : e ∈ atlas CoreBoundaryIH (cutCore f) := he
  rw [CoreBoundaryIR.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) ha hp]
  constructor
  · intro h
    exact (coreBoundary_model_interior (e p)).mp
      (e.interior_extend_target_subset_interior_range h)
  · intro h
    exact e.mem_interior_extend_target (e.map_source hp)
      ((coreBoundary_model_interior (e p)).mpr h)

include hs

theorem cutCore_isInteriorPoint_iff (p : cutCore f) :
    let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    CoreBoundaryIR.IsInteriorPoint p ↔ p.val ∈ interior (cutCore f) := by
  let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  constructor
  · intro h
    by_contra hp
    have hfront : p ∈ range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
      rw [range_cuttingSphereAttachment hδ f hf hdisj]
      exact ⟨subset_closure p.property, hp⟩
    obtain ⟨⟨b, y⟩, he⟩ := hfront
    let q : _ × Ico (0 : ℝ) (cuttingCollarWidth (precision b.1)) :=
      (y, ⟨0, le_rfl, cuttingCollarWidth_pos (hδ b.1)⟩)
    have hq : cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b q = p :=
      (cuttingCollarMap_zero hδ f (fun i => (hf i).injective) hdisj b y).trans he
    have hmem := cutCoreCollarHalfChart_mem hδ f hf hdisj b q
    have hheight := cutCoreCollarHalfChart_height hδ f hf hdisj b q q
    rw [hq] at hmem hheight
    have hz := (coreBoundary_chart_interior I hdim hδ f hf hdisj hs
      (cutCoreCollarHalfChart hδ f hf hdisj b q) (Or.inr ⟨⟨b, q⟩, rfl⟩) p hmem).mp h
    rw [hheight] at hz
    exact (lt_irrefl (0 : ℝ)) hz
  · intro hp
    let x : coreInteriorDomain f := ⟨p.val, hp⟩
    have hx : coreInteriorInclusion f x = p := rfl
    have hmem := cutCoreInteriorHalfChart_mem I hdim f x
    have hheight := cutCoreInteriorHalfChart_base_height I hdim f x
    rw [hx] at hmem hheight
    apply (coreBoundary_chart_interior I hdim hδ f hf hdisj hs
      (cutCoreInteriorHalfChart I hdim f x) (Or.inl ⟨x, rfl⟩) p hmem).mpr
    rw [hheight]
    norm_num

theorem cutCore_boundary_eq_frontier :
    let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    CoreBoundaryIR.boundary (cutCore f) = (Subtype.val : cutCore f → M) ⁻¹' frontier (cutCore f) := by
  let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  ext p
  change CoreBoundaryIR.IsBoundaryPoint p ↔ p.val ∈ frontier (cutCore f)
  have hInt : CoreBoundaryIR.IsInteriorPoint p ↔ p.val ∈ interior (cutCore f) :=
    cutCore_isInteriorPoint_iff I hdim hδ f hf hdisj hs p
  rw [← not_iff_not, ← CoreBoundaryIR.isInteriorPoint_iff_not_isBoundaryPoint, hInt]
  exact mem_interior_iff_notMem_frontier p.property

theorem cutCore_boundary_eq_cuttingSpheres :
    let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    CoreBoundaryIR.boundary (cutCore f) =
      range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
  let : ChartedSpace CoreBoundaryIH (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  dsimp only
  exact (cutCore_boundary_eq_frontier I hdim hδ f hf hdisj hs).trans
    (range_cuttingSphereAttachment hδ f hf hdisj).symm
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CutCoreIntrinsicBoundary.lean ======
