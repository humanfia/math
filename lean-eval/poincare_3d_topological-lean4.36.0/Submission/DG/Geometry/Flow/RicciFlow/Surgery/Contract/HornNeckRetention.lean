-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRotationCutCore.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CentralNeckReparametrization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckRetention.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedTubeSystem
import Submission.DG.Geometry.Neck.ScalarRetainedCore
import Submission.DG.Geometry.Neck.BufferedRotation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NormalizedNeckDatum
import Submission.DG.Geometry.Neck.Orientation
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTubeIndexBridge
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCutRetention

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRotationCutCore.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private theorem componentMap_setCongr_injective {M : Type*} [TopologicalSpace M]
    {S T : Set M} (h : S = T) :
    Injective (Homeomorph.setCongr h).continuous.connectedComponentsMap := by
  cases h
  intro c d he
  have hid (c : ConnectedComponents S) :
      (Homeomorph.setCongr rfl : S ≃ₜ S).continuous.connectedComponentsMap c = c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  rw [hid, hid] at he
  exact he

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {δ : ι → ℝ}
  {f f' : ∀ i, bufferedCylinder (δ i) → M}

section CuttingSphere
variable [Finite ι] [T2Space M] [LocallyPathConnectedSpace M]
  (hδ : ∀ i, 0 < δ i)
  (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hf' : ∀ i, _root_.Topology.IsOpenEmbedding (f' i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
  (hdisj' : Pairwise fun i j => Disjoint (range (f' i)) (range (f' j)))
  (e : ι → (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2 ≃
    DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2))
  (hmap : ∀ i z, f' i z = f i ⟨(e i z.val.1, z.val.2), z.property⟩)

theorem cuttingSphereComponent_map_of_sphere_reparametrization (b : ι × Bool) :
    (Homeomorph.setCongr (cutCore_eq_of_sphere_reparametrization e hmap)).continuous.connectedComponentsMap
      (cuttingSphereComponent hδ f' hf' hdisj' b) = cuttingSphereComponent hδ f hf hdisj b := by
  change ConnectedComponents.mk ((Homeomorph.setCongr (cutCore_eq_of_sphere_reparametrization e hmap))
    (cuttingSphereAttachment hδ f' (fun i => (hf' i).injective) hdisj' ⟨b, spherePoint⟩)) = _
  have he : (Homeomorph.setCongr (cutCore_eq_of_sphere_reparametrization e hmap))
      (cuttingSphereAttachment hδ f' (fun i => (hf' i).injective) hdisj' ⟨b, spherePoint⟩) =
      cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj ⟨b, e b.1 spherePoint⟩ := by
    apply Subtype.ext
    exact hmap b.1 _
  rw [he]
  exact cuttingSphere_component_eq hδ f hf hdisj b (e b.1 spherePoint)

end CuttingSphere

section Scalar
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalarSublevelComponents_preimage_of_cutCore_eq
    (U : Opens M) (g : SmoothRiemannianMetric I U) (K : ℝ)
    (hcore : cutCore f' = cutCore f) :
    scalarSublevelComponents U g f' K =
      (Homeomorph.setCongr hcore).continuous.connectedComponentsMap ⁻¹'
        scalarSublevelComponents U g f K := by
  ext c
  constructor
  · rintro ⟨x, hx, hmem, he⟩
    refine ⟨x, hx, hcore ▸ hmem, ?_⟩
    rw [← he]
    rfl
  · rintro ⟨x, hx, hmem, he⟩
    refine ⟨x, hx, hcore.symm ▸ hmem, ?_⟩
    apply componentMap_setCongr_injective hcore
    exact he

theorem retainedCore_image_of_cutCore_eq
    (U : Opens M) (g : SmoothRiemannianMetric I U) (K : ℝ)
    (hcore : cutCore f' = cutCore f) :
    (Subtype.val : cutCore f' → M) '' retainedCore f' (scalarSublevelComponents U g f' K) =
      (Subtype.val : cutCore f → M) '' retainedCore f (scalarSublevelComponents U g f K) := by
  rw [scalarSublevelComponents_preimage_of_cutCore_eq U g K hcore]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Homeomorph.setCongr hcore p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(Homeomorph.setCongr hcore).symm p, ?_, rfl⟩
    change ConnectedComponents.mk ((Homeomorph.setCongr hcore) ((Homeomorph.setCongr hcore).symm p)) ∈ scalarSublevelComponents U g f K
    rw [Homeomorph.apply_symm_apply]
    exact hp

theorem cuttingSphereComponent_mem_scalarSublevelComponents_iff_sphere_reparametrization
    [Finite ι] [T2Space M] [LocallyPathConnectedSpace M]
    (U : Opens M) (g : SmoothRiemannianMetric I U) (K : ℝ)
    (hδ : ∀ i, 0 < δ i)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hf' : ∀ i, _root_.Topology.IsOpenEmbedding (f' i))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hdisj' : Pairwise fun i j => Disjoint (range (f' i)) (range (f' j)))
    (e : ι → (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2 ≃
      DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2))
    (hmap : ∀ i z, f' i z = f i ⟨(e i z.val.1, z.val.2), z.property⟩)
    (b : ι × Bool) :
    cuttingSphereComponent hδ f' hf' hdisj' b ∈ scalarSublevelComponents U g f' K ↔
      cuttingSphereComponent hδ f hf hdisj b ∈ scalarSublevelComponents U g f K := by
  rw [scalarSublevelComponents_preimage_of_cutCore_eq U g K
    (cutCore_eq_of_sphere_reparametrization e hmap)]
  change _ ∈ scalarSublevelComponents U g f K ↔ _
  rw [cuttingSphereComponent_map_of_sphere_reparametrization hδ hf hf' hdisj hdisj' e hmap b]

end Scalar
section Rotation
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable (f : ∀ i, bufferedCylinder (δ i) → M) (e : ι → E3 ≃ₗᵢ[ℝ] E3)

omit [TopologicalSpace M] in
theorem cutCore_comp_bufferedCylinderRotation :
    cutCore (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i)) = cutCore f := by
  apply cutCore_eq_of_sphere_reparametrization (fun i => (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (e i)).toEquiv)
  intro i z
  apply congrArg (f i)
  apply Subtype.ext
  exact bufferedCylinderRotation_apply (δ i) (e i) z

theorem isOpenEmbedding_comp_bufferedCylinderRotation
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i)) (i : ι) :
    _root_.Topology.IsOpenEmbedding (f i ∘ bufferedCylinderRotation (δ i) (e i)) :=
  (hf i).comp (bufferedCylinderRotation (δ i) (e i)).toHomeomorph.isOpenEmbedding

omit [TopologicalSpace M] in
theorem pairwise_disjoint_range_comp_bufferedCylinderRotation
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) :
    Pairwise fun i j => Disjoint (range (f i ∘ bufferedCylinderRotation (δ i) (e i)))
      (range (f j ∘ bufferedCylinderRotation (δ j) (e j))) := by
  intro i j hij
  exact (hdisj hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem retainedCore_image_comp_bufferedCylinderRotation
    (U : Opens M) (g : SmoothRiemannianMetric I U) (K : ℝ) :
    (Subtype.val : cutCore (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i)) → M) ''
      retainedCore (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i))
        (scalarSublevelComponents U g (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i)) K) =
      (Subtype.val : cutCore f → M) '' retainedCore f (scalarSublevelComponents U g f K) :=
  retainedCore_image_of_cutCore_eq U g K (cutCore_comp_bufferedCylinderRotation f e)

theorem cuttingSphereComponent_mem_comp_bufferedCylinderRotation
    [Finite ι] [T2Space M] [LocallyPathConnectedSpace M]
    (U : Opens M) (g : SmoothRiemannianMetric I U) (K : ℝ) (hδ : ∀ i, 0 < δ i)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) (b : ι × Bool) :
    cuttingSphereComponent hδ (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i))
      (isOpenEmbedding_comp_bufferedCylinderRotation f e hf)
      (pairwise_disjoint_range_comp_bufferedCylinderRotation f e hdisj) b ∈
      scalarSublevelComponents U g (fun i => f i ∘ bufferedCylinderRotation (δ i) (e i)) K ↔
    cuttingSphereComponent hδ f hf hdisj b ∈ scalarSublevelComponents U g f K := by
  apply cuttingSphereComponent_mem_scalarSublevelComponents_iff_sphere_reparametrization U g K hδ hf
    (isOpenEmbedding_comp_bufferedCylinderRotation f e hf)
    hdisj (pairwise_disjoint_range_comp_bufferedCylinderRotation f e hdisj)
    (fun i => (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) (e i)).toEquiv) _ b
  intro i z
  apply congrArg (f i)
  apply Subtype.ext
  exact bufferedCylinderRotation_apply (δ i) (e i) z

end Rotation
end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold.Surgery
universe u
private instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp [ThreeSpace]⟩
private instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] {ι : Type*}
  (U : Opens M) (g : SmoothRiemannianMetric ThreeModel U)
  {δ : ι → ℝ} {k : ι → ℕ} (N : ∀ i, NormalizedNeck g (δ i) (k i))
  (e : ι → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
  (he : ∀ i, sphereDiffeo (n := 2) (e i) spherePoint = (N i).sphereMark)
  (side : ι → Bool)

theorem rotatedDatum_retainedCore_image (K : ℝ) :
    (Subtype.val : cutCore (fun i => neckAmbientMap U ((N i).rotatedDatum (e i) (he i) (side i))) → M) ''
      retainedCore (fun i => neckAmbientMap U ((N i).rotatedDatum (e i) (he i) (side i)))
        (scalarSublevelComponents U g (fun i => neckAmbientMap U ((N i).rotatedDatum (e i) (he i) (side i))) K) =
    (Subtype.val : cutCore (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) → M) ''
      retainedCore (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) (scalarSublevelComponents U g (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) K) := by
  have hf : (fun i => neckAmbientMap U ((N i).rotatedDatum (e i) (he i) (side i))) =
      (fun i => (fun q : bufferedCylinder (δ i) => ((N i).chart q).val) ∘ bufferedCylinderRotation (δ i) (e i)) := rfl
  rw [hf]
  exact retainedCore_image_comp_bufferedCylinderRotation (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) e U g K

theorem rotatedDatum_cuttingSphereComponent_mem [Finite ι] (K : ℝ)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding ((fun q : bufferedCylinder (δ i) => ((N i).chart q).val)))
    (hdisj : Pairwise fun i j => Disjoint (range ((fun q : bufferedCylinder (δ i) => ((N i).chart q).val))) (range ((fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) j)))
    (b : ι × Bool) :
    let f := (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val)
    let f' := fun i => neckAmbientMap U ((N i).rotatedDatum (e i) (he i) (side i))
    let hf' := isOpenEmbedding_comp_bufferedCylinderRotation f e hf
    let hdisj' := pairwise_disjoint_range_comp_bufferedCylinderRotation f e hdisj
    cuttingSphereComponent (fun i => (N i).delta_pos) f' hf' hdisj' b ∈ scalarSublevelComponents U g f' K ↔
      cuttingSphereComponent (fun i => (N i).delta_pos) f hf hdisj b ∈ scalarSublevelComponents U g f K := by
  let : LocallyPathConnectedSpace M :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners ThreeModel
  exact cuttingSphereComponent_mem_comp_bufferedCylinderRotation (fun i => fun q : bufferedCylinder (δ i) => ((N i).chart q).val) e U g K
    (fun i => (N i).delta_pos) hf hdisj b

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRotationCutCore.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CentralNeckReparametrization.lean ======
section


noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

variable {M : Type*} {ι : Type*} {δ : ι → ℝ}

theorem removedSlab_eq_of_central_sphere_reparametrization {d : ℝ}
    {f g : bufferedCylinder d → M}
    (e : DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2 ≃
      DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2)
    (hmap : ∀ z ∈ centralDomain d, g z = f ⟨(e z.val.1, z.val.2), z.property⟩) :
    removedSlab g = removedSlab f := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨(e z.val.1, z.val.2), z.property⟩, hz, (hmap z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    let w : bufferedCylinder d := ⟨(e.symm z.val.1, z.val.2), z.property⟩
    refine ⟨w, hz, ?_⟩
    rw [hmap w hz]
    apply congrArg f
    exact Subtype.ext (Prod.ext (e.apply_symm_apply _) rfl)

theorem cutCore_eq_of_central_sphere_reparametrization
    {f g : ∀ i : ι, bufferedCylinder (δ i) → M}
    (e : ι → (DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2 ≃
      DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Sphere 2))
    (hmap : ∀ i z, z ∈ centralDomain (δ i) → g i z = f i ⟨(e i z.val.1, z.val.2), z.property⟩) :
    cutCore g = cutCore f := by
  unfold cutCore
  congr 1
  exact iUnion_congr fun i => removedSlab_eq_of_central_sphere_reparametrization (e i) (hmap i)

section Scalar
variable [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {f g : ∀ i : ι, bufferedCylinder (δ i) → M}

theorem mem_scalarSublevelComponents_of_cutCore_eq
    (U : Opens M) (metric : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ)
    (hcore : cutCore g = cutCore f) (x : cutCore g) :
    ConnectedComponents.mk x ∈ scalarSublevelComponents U metric g K ↔
      ConnectedComponents.mk (Homeomorph.setCongr hcore x) ∈ scalarSublevelComponents U metric f K := by
  rw [scalarSublevelComponents_preimage_of_cutCore_eq U metric K hcore]
  rfl

end Scalar
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CentralNeckReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckRetention.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

private local instance : Finite P.HornCutIndex := by
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  infer_instance

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

theorem cuttingSphereComponent_mem_of_central_horn_matching
    (δ : P.HornCutIndex → ℝ) (hδ : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, 1 < a c e)
    (f : ∀ j, bufferedCylinder (δ j) → D.stage.Carrier)
    (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j q, q ∈ controlledCylinder (δ j) →
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val)
    (j : P.HornCutIndex) (side : Bool) :
    cuttingSphereComponent hδ f hf hd (j,side) ∈
      scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P.coreRadius^2)⁻¹ ↔
      side = true := by
  have hi (j : P.HornCutIndex) : 1 < (δ j)⁻¹ := (one_lt_inv₀ (hδ j)).mpr (hδ1 j)
  have hcore : cutCore f = cutCore (P.hornCutMap δ a) := by
    apply cutCore_eq_of_central_sphere_reparametrization ν
    intro j q hq
    exact hmatch j q ⟨by linarith [(hi j),hq.1],by linarith [(hi j),hq.2]⟩
  let x := cuttingSphereAttachment hδ f (fun j => (hf j).injective) hd ⟨(j,side),spherePoint⟩
  change ConnectedComponents.mk x ∈ _ ↔ _
  rw [mem_scalarSublevelComponents_of_cutCore_eq D.slab.terminalRegularOpen D.terminal.metric
    (P.coreRadius^2)⁻¹ hcore x]
  have hx : (Homeomorph.setCongr hcore x).val =
      (P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2-cuttingSign side)).val := by
    apply hmatch j _
    cases side <;> constructor <;> norm_num [cuttingSign] <;> linarith [hi j]
  cases side
  · obtain ⟨hz,hn⟩ := (P.hornCutMap_retains_exactly_inner_side δ hδ a ha j).2 (ν j spherePoint)
    have heq : Homeomorph.setCongr hcore x =
        (⟨(P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2+1)).val,hz⟩ : cutCore (P.hornCutMap δ a)) := by
      apply Subtype.ext
      simpa [cuttingSign] using hx
    rw [heq]
    exact iff_of_false hn (by decide)
  · obtain ⟨hz,hm⟩ := (P.hornCutMap_retains_exactly_inner_side δ hδ a ha j).1 (ν j spherePoint)
    have heq : Homeomorph.setCongr hcore x =
        (⟨(P.horn j.1.val j.2 (ν j spherePoint,a j.1.val j.2-1)).val,hz⟩ : cutCore (P.hornCutMap δ a)) := by
      apply Subtype.ext
      exact hx
    rw [heq]
    exact iff_of_true hm rfl

theorem retainedCore_terminal_of_central_horn_matching
    (δ : P.HornCutIndex → ℝ) (hδ : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, 0 < a c e)
    (f : ∀ j, bufferedCylinder (δ j) → D.stage.Carrier)
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j q, q ∈ controlledCylinder (δ j) →
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val) :
    MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
      (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
        (P.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  have hi (j : P.HornCutIndex) : 1 < (δ j)⁻¹ := (one_lt_inv₀ (hδ j)).mpr (hδ1 j)
  have hcore : cutCore f = cutCore (P.hornCutMap δ a) := by
    apply cutCore_eq_of_central_sphere_reparametrization ν
    intro j q hq
    exact hmatch j q ⟨by linarith [hi j,hq.1],by linarith [hi j,hq.2]⟩
  intro x hx
  have hret : (Homeomorph.setCongr hcore x) ∈ retainedCore (P.hornCutMap δ a)
      (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric (P.hornCutMap δ a)
        (P.coreRadius^2)⁻¹) := by
    exact (mem_scalarSublevelComponents_of_cutCore_eq D.slab.terminalRegularOpen D.terminal.metric
      (P.coreRadius^2)⁻¹ hcore x).mp hx
  exact P.hornCutMap_retained_terminal δ hδ a ha hret


theorem retained_oriented_neck_family_of_horn_matching
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ∀ c, P.hornIndex c → ℝ) (ha : ∀ c e, δ⁻¹ + 1 < a c e)
    (x : P.HornCutIndex → D.slab.terminalRegularOpen) (k : P.HornCutIndex → ℕ)
    (d : ∀ j, normalizedDatum D.terminal.metric (x j) δ (k j))
    (ν : P.HornCutIndex → Sphere 2 ≃ Sphere 2)
    (hmatch : ∀ j (q : bufferedCylinder δ),
      (d j).oriented.map q = P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)) :
    let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
    ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
      (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
      (∀ j side, cuttingSphereComponent (fun _ => hδ) f hf hd (j,side) ∈
        scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P.coreRadius^2)⁻¹ ↔ side = true) ∧
      MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
        (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
          (P.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
  have hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j) :=
    fun j => isOpenEmbedding_neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
  have hnonneg (j : P.HornCutIndex) (q : bufferedCylinder δ) : 0 < a j.1.val j.2-q.val.2 := by
    have hq : q.val.2 < δ⁻¹ + 1 := q.property.2
    linarith [ha j.1.val j.2]
  have hsubset (j : P.HornCutIndex) : range ((d j).oriented.map) ⊆ hornHalfRange P j.1.val j.2 := by
    rintro x ⟨q,rfl⟩
    rw [hmatch]
    exact ⟨⟨(ν j q.val.1, a j.1.val j.2 - q.val.2),(hnonneg j q).le⟩,rfl⟩
  have hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i j hij
    rw [disjoint_left]
    rintro x ⟨q,rfl⟩ ⟨q',heq⟩
    have hindices : (⟨i.1.val,i.2⟩ : (c : ConnectedComponents D.slab.terminalRegularOpen) × P.hornIndex c) ≠
        ⟨j.1.val,j.2⟩ := by
      intro hh
      apply hij
      cases i with
      | mk c e =>
        cases j with
        | mk c' e' =>
          have hcc := congrArg Sigma.fst hh
          have hc : c = c' := Subtype.ext hcc
          subst c'
          exact congrArg (Sigma.mk c) (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
    exact (P.hornHalfRange_pairwise_disjoint hindices).le_bot
      ⟨hsubset i ⟨q,rfl⟩,hsubset j ⟨q',Subtype.ext heq⟩⟩
  have ham (c) (e : P.hornIndex c) : 1 < a c e := by linarith [ha c e,inv_pos.mpr hδ]
  have hm (j) (q : bufferedCylinder δ) (_ : q ∈ controlledCylinder δ) :
      f j q = (P.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)).val :=
    congrArg Subtype.val (hmatch j q)
  exact ⟨hf,hd,fun j side => P.cuttingSphereComponent_mem_of_central_horn_matching
    (fun _ => δ) (fun _ => hδ) (fun _ => hδ1) a ham f hf hd ν hm j side,
    P.retainedCore_terminal_of_central_horn_matching (fun _ => δ) (fun _ => hδ)
      (fun _ => hδ1) a (fun c e => zero_lt_one.trans (ham c e)) f ν hm⟩


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckRetention.lean ======
