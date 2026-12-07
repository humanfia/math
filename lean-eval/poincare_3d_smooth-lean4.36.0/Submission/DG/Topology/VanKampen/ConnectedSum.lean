-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SameDimensionImmersion.lean, DifferentialGeometry/Topology/VanKampen/EmbeddedCell.lean, DifferentialGeometry/Topology/LocallyPathConnected.lean, DifferentialGeometry/Topology/VanKampen/EmbeddedCellCollar.lean, DifferentialGeometry/Topology/VanKampen/HomotopyEquivalentFreeProductCover.lean, DifferentialGeometry/Topology/VanKampen/ConnectorFreeProductCover.lean, DifferentialGeometry/Topology/VanKampen/ConnectedSumNeck.lean, DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckHomotopy.lean, DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckFundamentalGroup.lean, DifferentialGeometry/Topology/VanKampen/ConnectedSum.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Submission.DG.Topology.Attachment.Union
import Submission.DG.Topology.VanKampen.CellAttachmentFundamentalGroup
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.LocalAtTarget
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Topology.FundamentalGroup.HomotopyEquiv
import Submission.DG.Topology.VanKampen.FreeProduct
import Submission.DG.Topology.FundamentalGroup.BasepointChange
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.Attachment.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SameDimensionImmersion.lean ======
section


set_option autoImplicit false

open Manifold Set Topology
open scoped Manifold ContDiff Topology

noncomputable section

universe u v w x

namespace DifferentialGeometry.Topology

theorem continuousLinearEquiv_prod_self_complement_subsingleton
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : (E × F) ≃L[ℝ] E) : Subsingleton F := by
  let i : F →ₗ[ℝ] E := e.toLinearMap.comp (LinearMap.inr ℝ E F)
  have hi : Function.Injective i := e.injective.comp LinearMap.inr_injective
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_injective i hi
  have hdim : Module.finrank ℝ (E × F) = Module.finrank ℝ E :=
    e.toLinearEquiv.finrank_eq
  have hzero : Module.finrank ℝ F = 0 := by
    rw [Module.finrank_prod] at hdim
    omega
  exact Module.finrank_zero_iff.mp hzero

theorem isLocalHomeomorph_of_isImmersion_modelSelf
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} {N : Type x} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace E N]
    {n : ℕ∞ω} {f : M → N}
    (hf : IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E) n f) : IsLocalHomeomorph f := by
  apply IsLocalHomeomorph.mk f
  intro p
  let h := hf.isImmersionAt p
  let F := h.complement
  let eEF := h.equiv
  let _ : Subsingleton F := continuousLinearEquiv_prod_self_complement_subsingleton eEF
  let _ : Unique F :=
    { default := 0
      uniq := fun y => Subsingleton.elim y 0 }
  let e : E ≃L[ℝ] E := (ContinuousLinearEquiv.prodUnique ℝ E F).symm.trans eEF
  let phi : OpenPartialHomeomorph M N :=
    (h.domChart.trans e.toHomeomorph.toOpenPartialHomeomorph).trans h.codChart.symm
  refine ⟨phi, ?_, ?_⟩
  · change p ∈ ((h.domChart.trans e.toHomeomorph.toOpenPartialHomeomorph).trans
        h.codChart.symm).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨h.mem_domChart_source, trivial⟩, ?_⟩
    change e (h.domChart p) ∈ h.codChart.target
    have hz : h.domChart p ∈ (h.domChart.extend 𝓘(ℝ, E)).target := by
      simpa [OpenPartialHomeomorph.extend_target] using
        h.domChart.map_source h.mem_domChart_source
    have hpcoord := h.writtenInCharts hz
    have hfp := h.mem_codChart_source
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hpcoord
    rw [h.domChart.left_inv h.mem_domChart_source] at hpcoord
    change h.codChart (f p) = e (h.domChart p) at hpcoord
    rw [← hpcoord]
    exact h.codChart.map_source hfp
  · intro q hq
    change f q = h.codChart.symm (e (h.domChart q))
    have hqdom : q ∈ h.domChart.source := hq.1.1
    have hz : h.domChart q ∈ (h.domChart.extend 𝓘(ℝ, E)).target := by
      simpa [OpenPartialHomeomorph.extend_target] using h.domChart.map_source hqdom
    have hqcoord := h.writtenInCharts hz
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hqcoord
    rw [h.domChart.left_inv hqdom] at hqcoord
    change h.codChart (f q) = e (h.domChart q) at hqcoord
    rw [← hqcoord]
    exact (h.codChart.left_inv (h.source_subset_preimage_source hqdom)).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SameDimensionImmersion.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/EmbeddedCell.lean ======
section


set_option autoImplicit false

open Set
open scoped ContinuousMap Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology


instance cellInteriorNonempty (n : ℕ) : Nonempty (CellInterior n) :=
  ⟨⟨0, by simp⟩⟩

noncomputable instance cellInteriorChartedSpace (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (CellInterior n) := by
  exact @Topology.IsOpenEmbedding.singletonChartedSpace
    (EuclideanSpace ℝ (Fin n)) _ (CellInterior n) _ (cellInteriorNonempty n)
    Subtype.val (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal


def embeddedCellInteriorImage {M : Type u}
    (c : ClosedCell 3 → M) : Set M :=
  c '' Set.range (cellInteriorInclusion 3)


def embeddedCellInteriorMap {M : Type u}
    (c : ClosedCell 3 → M) : CellInterior 3 → M :=
  c ∘ cellInteriorInclusion 3


theorem range_embeddedCellInteriorMap {M : Type u}
    (c : ClosedCell 3 → M) :
    Set.range (embeddedCellInteriorMap c) = embeddedCellInteriorImage c := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨cellInteriorInclusion 3 a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨d, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

theorem isOpen_embeddedCellInteriorImage_of_isLocalHomeomorph
    {M : Type u} [TopologicalSpace M] (c : ClosedCell 3 → M)
    (hlocal : IsLocalHomeomorph (embeddedCellInteriorMap c)) :
    IsOpen (embeddedCellInteriorImage c) := by
  rw [← range_embeddedCellInteriorMap c]
  exact hlocal.isOpenMap.isOpen_range

theorem isOpen_embeddedCellInteriorImage_of_isImmersion
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M)
    (himm : Manifold.IsImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c)) :
    IsOpen (embeddedCellInteriorImage c) :=
  isOpen_embeddedCellInteriorImage_of_isLocalHomeomorph c
    (DifferentialGeometry.Topology.isLocalHomeomorph_of_isImmersion_modelSelf himm)

theorem isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c)) :
    IsOpen (embeddedCellInteriorImage c) :=
  isOpen_embeddedCellInteriorImage_of_isImmersion c hsmooth.isImmersion


def embeddedCellComplement {M : Type u}
    (c : ClosedCell 3 → M) : Set M :=
  (embeddedCellInteriorImage c)ᶜ


def embeddedCellBoundaryMap {M : Type u}
    (c : ClosedCell 3 → M) (hc : Function.Injective c) :
    CellBoundary 3 → embeddedCellComplement c :=
  fun b => ⟨c (cellBoundaryInclusion 3 b), by
    intro hb
    rcases hb with ⟨d, ⟨a, rfl⟩, hda⟩
    have hcell : cellInteriorInclusion 3 a = cellBoundaryInclusion 3 b := hc hda
    have hval : (a : EuclideanSpace ℝ (Fin 3)) = b := by
      simpa [cellInteriorInclusion, cellBoundaryInclusion] using
        congrArg (fun z : ClosedCell 3 => (z : EuclideanSpace ℝ (Fin 3))) hcell
    have := a.2
    rw [hval, b.2] at this
    exact (lt_irrefl (1 : ℝ)) this⟩


theorem continuous_embeddedCellBoundaryMap {M : Type u} [TopologicalSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c) :
    Continuous (embeddedCellBoundaryMap c hc) := by
  apply Continuous.subtype_mk
  exact hcont.comp (continuous_cellBoundaryInclusion 3)


theorem embeddedCellComplement_union_range {M : Type u}
    (c : ClosedCell 3 → M) :
    embeddedCellComplement c ∪ Set.range c = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y ∈ embeddedCellInteriorImage c
  · rcases hy with ⟨d, hd, rfl⟩
    exact Or.inr ⟨d, rfl⟩
  · exact Or.inl hy


theorem cellBoundary_of_image_mem_embeddedCellComplement {M : Type u}
    (c : ClosedCell 3 → M) (d : ClosedCell 3)
    (hd : c d ∈ embeddedCellComplement c) :
    d ∈ Set.range (cellBoundaryInclusion 3) := by
  have hnot : ¬ ‖(d : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
    intro hlt
    exact hd ⟨cellInteriorInclusion 3
      (⟨d, hlt⟩ : CellInterior 3), ⟨⟨d, hlt⟩, rfl⟩, rfl⟩
  have hEq : ‖(d : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    le_antisymm d.2 (le_of_not_gt hnot)
  exact ⟨⟨d, hEq⟩, by ext; rfl⟩


noncomputable def cellAdjunctionHomeomorphOfEmbeddedCell
    {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c)) :
    CellAdjunctionSpace 3 (embeddedCellBoundaryMap c hc) ≃ₜ M :=
  (adjunctionHomeomorphUnionImage (cellBoundaryInclusion 3)
      (embeddedCellBoundaryMap c hc) c (fun _ => rfl) hc hcont
      (cellBoundary_of_image_mem_embeddedCellComplement c) hopen.isClosed_compl).trans
    ((Homeomorph.setCongr (embeddedCellComplement_union_range c)).trans
      (Homeomorph.Set.univ M))


theorem cellAdjunctionHomeomorphOfEmbeddedCell_lower
    {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c)) (x : embeddedCellComplement c) :
    cellAdjunctionHomeomorphOfEmbeddedCell c hc hcont hopen
        (adjunctionLower (embeddedCellBoundaryMap c hc) x) = (x : M) := by
  simp only [cellAdjunctionHomeomorphOfEmbeddedCell, Homeomorph.trans_apply,
    Homeomorph.Set.univ_apply]
  exact congrArg Subtype.val
    (adjunctionHomeomorphUnionImage_lower (cellBoundaryInclusion 3)
      (embeddedCellBoundaryMap c hc) c (fun _ => rfl) hc hcont
      (cellBoundary_of_image_mem_embeddedCellComplement c) hopen.isClosed_compl x)

theorem connectedSpace_embeddedCellComplement
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [LocallyConnectedSpace (embeddedCellComplement c)] :
    ConnectedSpace (embeddedCellComplement c) := by
  rw [connectedSpace_iff_connectedComponent]
  let z₀ : embeddedCellComplement c :=
    embeddedCellBoundaryMap c hc DifferentialGeometry.Topology.CellAttachment.cellBoundaryThreeNorth
  refine ⟨z₀, Set.eq_univ_of_forall fun x => ?_⟩
  by_contra hx
  have hne : connectedComponent x ≠ connectedComponent z₀ := by
    intro heq
    apply hx
    rw [← heq]
    exact mem_connectedComponent
  have hdisj : Disjoint (connectedComponent x) (connectedComponent z₀) :=
    connectedComponent_disjoint hne
  let _ : SimplyConnectedSpace (CellBoundary 3) :=
    DifferentialGeometry.Topology.CellAttachment.simplyConnectedSpace_cellBoundaryThree
  have hboundary : Set.range (embeddedCellBoundaryMap c hc) ⊆ connectedComponent z₀ :=
    (isPreconnected_range (continuous_embeddedCellBoundaryMap c hc hcont)).subset_connectedComponent
      ⟨DifferentialGeometry.Topology.CellAttachment.cellBoundaryThreeNorth, rfl⟩
  let C : Set M := Subtype.val '' connectedComponent x
  have hCrange : C ⊆ (Set.range c)ᶜ := by
    rintro y ⟨q, hqC, rfl⟩ ⟨d, hd⟩
    have hdK : c d ∈ embeddedCellComplement c := by
      rw [hd]
      exact q.2
    rcases cellBoundary_of_image_mem_embeddedCellComplement c d hdK with ⟨b, hb⟩
    have hqB : q ∈ Set.range (embeddedCellBoundaryMap c hc) := by
      refine ⟨b, Subtype.ext ?_⟩
      change c (cellBoundaryInclusion 3 b) = (q : M)
      rw [show cellBoundaryInclusion 3 b = d from hb, hd]
    exact Set.disjoint_left.mp hdisj hqC (hboundary hqB)
  have hrangeClosed : IsClosed (Set.range c) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hcont).isClosed
  have hCopen : IsOpen C := by
    rcases isOpen_induced_iff.mp (isOpen_connectedComponent (x := x)) with
      ⟨O, hO, hOeq⟩
    have hCO : C = O ∩ (Set.range c)ᶜ := by
      ext y
      constructor
      · rintro ⟨q, hqC, rfl⟩
        have hqO : q ∈ Subtype.val ⁻¹' O := by
          rw [hOeq]
          exact hqC
        exact ⟨hqO, hCrange ⟨q, hqC, rfl⟩⟩
      · rintro ⟨hyO, hyRange⟩
        have hyK : y ∈ embeddedCellComplement c := by
          intro hyInterior
          exact hyRange ⟨Classical.choose hyInterior,
            Classical.choose_spec hyInterior |>.2⟩
        let q : embeddedCellComplement c := ⟨y, hyK⟩
        have hqC : q ∈ connectedComponent x := by
          rw [← hOeq]
          exact hyO
        exact ⟨q, hqC, rfl⟩
    rw [hCO]
    exact hO.inter hrangeClosed.isOpen_compl
  have hCclosed : IsClosed C := by
    exact hopen.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap
      (connectedComponent x) isClosed_connectedComponent
  have hCuniv : C = Set.univ := (show IsClopen C from ⟨hCclosed, hCopen⟩).eq_univ
    ⟨x, ⟨x, mem_connectedComponent, rfl⟩⟩
  have hzC : (z₀ : M) ∈ C := by
    rw [hCuniv]
    trivial
  rcases hzC with ⟨q, hqC, hqz⟩
  have hqz' : q = z₀ := Subtype.ext hqz
  subst q
  exact Set.disjoint_left.mp hdisj hqC mem_connectedComponent

theorem pathConnectedSpace_embeddedCellComplement
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] :
    PathConnectedSpace (embeddedCellComplement c) := by
  let _ : ConnectedSpace (embeddedCellComplement c) :=
    connectedSpace_embeddedCellComplement c hc hcont hopen
  exact PathConnectedSpace.of_locallyPathConnectedSpace


noncomputable def embeddedCellComplementInclusion
    {M : Type u} [TopologicalSpace M] (c : ClosedCell 3 → M) :
    C(embeddedCellComplement c, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩


theorem fundamentalGroup_embeddedCellComplementInclusion_bijective
    {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [PathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    Function.Bijective
      (FundamentalGroup.map (embeddedCellComplementInclusion c) x) := by
  let φ := embeddedCellBoundaryMap c hc
  let l := DifferentialGeometry.Topology.CellAttachment.cellAdjunctionLowerContinuousMap 3 φ
  let e := cellAdjunctionHomeomorphOfEmbeddedCell c hc hcont hopen
  let emap : C(CellAdjunctionSpace 3 φ, M) := e
  have hi : embeddedCellComplementInclusion c = emap.comp l := by
    ext y
    exact (cellAdjunctionHomeomorphOfEmbeddedCell_lower c hc hcont hopen y).symm
  rw [hi]
  have hmap : FundamentalGroup.map (emap.comp l) x =
      (FundamentalGroup.map emap (l x)).comp
        (FundamentalGroup.map l x) := by
    ext g
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  have heq : FundamentalGroup.mapOfEq emap rfl =
      FundamentalGroup.map emap (l x) := by
    apply MonoidHom.ext
    intro g
    exact eq_of_heq
      (DifferentialGeometry.Topology.VanKampen.fundamentalGroup_mapOfEq_heq_map
        emap (l x) (emap (l x)) rfl g)
  have he := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv (l x) (e (l x)) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq emap rfl) at he
  rw [heq] at he
  exact he.comp
    (DifferentialGeometry.Topology.CellAttachment.fundamentalGroup_cellAdjunctionLower_bijective
      φ (continuous_embeddedCellBoundaryMap c hc hcont) x)

noncomputable def fundamentalGroupEmbeddedCellComplementEquiv
    {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [PathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) :=
  MulEquiv.ofBijective (FundamentalGroup.map (embeddedCellComplementInclusion c) x)
    (fundamentalGroup_embeddedCellComplementInclusion_bijective c hc hcont hopen x)

theorem fundamentalGroupEmbeddedCellComplementEquiv_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [PathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquiv c hc hcont hopen x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl

noncomputable def fundamentalGroupEmbeddedCellComplementEquivOfConnected
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) := by
  let _ : PathConnectedSpace (embeddedCellComplement c) :=
    pathConnectedSpace_embeddedCellComplement c hc hcont hopen
  exact fundamentalGroupEmbeddedCellComplementEquiv c hc hcont hopen x

noncomputable def fundamentalGroupEmbeddedCellComplementEquivOfLocalHomeomorph
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hlocal : IsLocalHomeomorph (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) :=
  fundamentalGroupEmbeddedCellComplementEquivOfConnected c hc hcont
    (isOpen_embeddedCellInteriorImage_of_isLocalHomeomorph c hlocal) x

noncomputable def fundamentalGroupEmbeddedCellComplementEquivOfImmersion
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (himm : Manifold.IsImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) :=
  fundamentalGroupEmbeddedCellComplementEquivOfConnected c hc hcont
    (isOpen_embeddedCellInteriorImage_of_isImmersion c himm) x


noncomputable def fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbedding
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) :=
  fundamentalGroupEmbeddedCellComplementEquivOfImmersion c hc hcont hsmooth.isImmersion x


theorem fundamentalGroupEmbeddedCellComplementEquivOfConnected_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hopen : IsOpen (embeddedCellInteriorImage c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquivOfConnected c hc hcont hopen x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl


theorem fundamentalGroupEmbeddedCellComplementEquivOfLocalHomeomorph_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hlocal : IsLocalHomeomorph (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquivOfLocalHomeomorph
        c hc hcont hlocal x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl


theorem fundamentalGroupEmbeddedCellComplementEquivOfImmersion_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (himm : Manifold.IsImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquivOfImmersion
        c hc hcont himm x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl


theorem fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbedding_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    [LocallyPathConnectedSpace (embeddedCellComplement c)] (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbedding
        c hc hcont hsmooth x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl

end DifferentialGeometry.Topology.ThreeManifold
end
-- ====== end DifferentialGeometry/Topology/VanKampen/EmbeddedCell.lean ======

-- ====== begin DifferentialGeometry/Topology/LocallyPathConnected.lean ======
section


set_option autoImplicit false

open Filter Set Topology

universe u v

namespace DifferentialGeometry.Topology


theorem locallyPathConnectedSpace_of_openCover
    {X : Type u} [TopologicalSpace X] {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hlocal : ∀ i, LocallyPathConnectedSpace (U i)) :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨i, hxi⟩ := hcover x
  let xi : U i := ⟨x, hxi⟩
  let _ : LocallyPathConnectedSpace (U i) := hlocal i
  have hs' : Subtype.val ⁻¹' s ∈ 𝓝 xi := continuousAt_subtype_val hs
  obtain ⟨t, ht, hts⟩ := (path_connected_basis xi).mem_iff.mp hs'
  refine ⟨Subtype.val '' t, ?_, ?_, ?_⟩
  · exact (hU i).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr ht.1
  · exact ht.2.image continuous_subtype_val
  · rintro _ ⟨y, hy, rfl⟩
    exact hts hy

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/LocallyPathConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/EmbeddedCellCollar.lean ======
section


set_option autoImplicit false

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Handle

structure TwoSidedCellCollar {M : Type u} [TopologicalSpace M]
    (c : ClosedCell 3 → M) where

  toFun : CellBoundary 3 × ℝ → M

  isOpenEmbedding_toFun : IsOpenEmbedding toFun

  zero_eq : ∀ b, toFun (b, 0) = c (cellBoundaryInclusion 3 b)

  mem_complement_iff : ∀ p,
    toFun p ∈ embeddedCellComplement c ↔ 0 ≤ p.2

namespace TwoSidedCellCollar

variable {M : Type u} [TopologicalSpace M] {c : ClosedCell 3 → M}


def complementMap (h : TwoSidedCellCollar c) :
    h.toFun ⁻¹' embeddedCellComplement c → embeddedCellComplement c :=
  (embeddedCellComplement c).restrictPreimage h.toFun


theorem isOpenEmbedding_complementMap (h : TwoSidedCellCollar c) :
    IsOpenEmbedding h.complementMap :=
  h.isOpenEmbedding_toFun.restrictPreimage (embeddedCellComplement c)


theorem preimage_complement (h : TwoSidedCellCollar c) :
    h.toFun ⁻¹' embeddedCellComplement c =
      (Set.univ : Set (CellBoundary 3)) ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici]
  exact h.mem_complement_iff p


theorem locallyPathConnectedSpace_complementPreimage (h : TwoSidedCellCollar c) :
    LocallyPathConnectedSpace (h.toFun ⁻¹' embeddedCellComplement c) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (CellBoundary 3) :=
    cellBoundaryChartedSpace 3
  let _ : LocallyPathConnectedSpace (CellBoundary 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (CellBoundary 3)
  let _ : LocallyPathConnectedSpace (Set.Ici (0 : ℝ)) :=
    (convex_Ici (0 : ℝ)).locallyPathConnectedSpace
  let e : (h.toFun ⁻¹' embeddedCellComplement c) ≃ₜ
      CellBoundary 3 × Set.Ici (0 : ℝ) :=
    (Homeomorph.setCongr h.preimage_complement).trans
      ((Homeomorph.Set.prod Set.univ (Set.Ici (0 : ℝ))).trans
        ((Homeomorph.Set.univ (CellBoundary 3)).prodCongr
          (Homeomorph.refl (Set.Ici (0 : ℝ)))))
  exact e.isOpenEmbedding.locallyPathConnectedSpace


theorem locallyPathConnectedSpace_range_complementMap (h : TwoSidedCellCollar c) :
    LocallyPathConnectedSpace (Set.range h.complementMap) := by
  let _ : LocallyPathConnectedSpace (h.toFun ⁻¹' embeddedCellComplement c) :=
    h.locallyPathConnectedSpace_complementPreimage
  let e : (h.toFun ⁻¹' embeddedCellComplement c) ≃ₜ Set.range h.complementMap :=
    (Homeomorph.Set.univ _).symm.trans
      ((h.isOpenEmbedding_complementMap.toIsEmbedding.homeomorphImage Set.univ).trans
        (Homeomorph.setCongr (by simp)))
  exact e.symm.isOpenEmbedding.locallyPathConnectedSpace

end TwoSidedCellCollar


def embeddedCellExterior {M : Type u} (c : ClosedCell 3 → M) :
    Set (embeddedCellComplement c) :=
  Subtype.val ⁻¹' (Set.range c)ᶜ

def embeddedCellExteriorHomeomorph {M : Type u} [TopologicalSpace M]
    (c : ClosedCell 3 → M) :
    embeddedCellExterior c ≃ₜ ((Set.range c)ᶜ : Set M) where
  toFun q := ⟨q.1.1, q.2⟩
  invFun q := ⟨⟨q.1, by
    intro hq
    exact q.2 ⟨Classical.choose hq, Classical.choose_spec hq |>.2⟩⟩, q.2⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _


theorem isOpen_embeddedCellExterior {M : Type u} [TopologicalSpace M] [T2Space M]
    (c : ClosedCell 3 → M) (hcont : Continuous c) :
    IsOpen (embeddedCellExterior c) := by
  apply continuous_subtype_val.isOpen_preimage
  exact (isCompact_range hcont).isClosed.isOpen_compl


theorem locallyPathConnectedSpace_embeddedCellExterior
    {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    (c : ClosedCell 3 → M) (hcont : Continuous c) :
    LocallyPathConnectedSpace (embeddedCellExterior c) := by
  let _ : LocallyPathConnectedSpace ((Set.range c)ᶜ : Set M) :=
    (isCompact_range hcont).isClosed.isOpen_compl.locallyPathConnectedSpace
  exact (embeddedCellExteriorHomeomorph c).isOpenEmbedding.locallyPathConnectedSpace


theorem locallyPathConnectedSpace_embeddedCellComplement_of_twoSidedCellCollar
    {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    (c : ClosedCell 3 → M) (hcont : Continuous c)
    (hcollar : TwoSidedCellCollar c) :
    LocallyPathConnectedSpace (embeddedCellComplement c) := by
  let U : Bool → Set (embeddedCellComplement c)
    | false => embeddedCellExterior c
    | true => Set.range hcollar.complementMap
  apply DifferentialGeometry.Topology.locallyPathConnectedSpace_of_openCover U
  · intro i
    cases i with
    | false => exact isOpen_embeddedCellExterior c hcont
    | true => exact hcollar.isOpenEmbedding_complementMap.isOpen_range
  · intro q
    by_cases hq : (q : M) ∈ Set.range c
    · rcases hq with ⟨d, hd⟩
      have hdK : c d ∈ embeddedCellComplement c := by
        rw [hd]
        exact q.2
      rcases cellBoundary_of_image_mem_embeddedCellComplement c d hdK with ⟨b, hb⟩
      refine ⟨true, ?_⟩
      change q ∈ Set.range hcollar.complementMap
      let p : CellBoundary 3 × ℝ := (b, 0)
      have hpK : hcollar.toFun p ∈ embeddedCellComplement c :=
        (hcollar.mem_complement_iff p).mpr (by simp [p])
      refine ⟨⟨p, hpK⟩, Subtype.ext ?_⟩
      change hcollar.toFun (b, 0) = (q : M)
      rw [hcollar.zero_eq, hb, hd]
    · exact ⟨false, hq⟩
  · intro i
    cases i with
    | false => exact locallyPathConnectedSpace_embeddedCellExterior c hcont
    | true => exact hcollar.locallyPathConnectedSpace_range_complementMap

theorem pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    (hcollar : TwoSidedCellCollar c) :
    PathConnectedSpace (embeddedCellComplement c) := by
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let _ : LocallyPathConnectedSpace (embeddedCellComplement c) :=
    locallyPathConnectedSpace_embeddedCellComplement_of_twoSidedCellCollar
      c hcont hcollar
  exact pathConnectedSpace_embeddedCellComplement c hc hcont
    (isOpen_embeddedCellInteriorImage_of_isSmoothEmbedding c hsmooth)

noncomputable def fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbeddingOfCollar
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    (hcollar : TwoSidedCellCollar c) (x : embeddedCellComplement c) :
    FundamentalGroup (embeddedCellComplement c) x ≃* FundamentalGroup M (x : M) := by
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let _ : LocallyPathConnectedSpace (embeddedCellComplement c) :=
    locallyPathConnectedSpace_embeddedCellComplement_of_twoSidedCellCollar
      c hcont hcollar
  exact fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbedding c hc hcont hsmooth x


theorem fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbeddingOfCollar_toMonoidHom
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (c : ClosedCell 3 → M) (hc : Function.Injective c) (hcont : Continuous c)
    (hsmooth : Manifold.IsSmoothEmbedding
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (embeddedCellInteriorMap c))
    (hcollar : TwoSidedCellCollar c) (x : embeddedCellComplement c) :
    (↑(fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbeddingOfCollar
        c hc hcont hsmooth hcollar x) :
      FundamentalGroup (embeddedCellComplement c) x →* FundamentalGroup M (x : M)) =
      FundamentalGroup.map (embeddedCellComplementInclusion c) x := by
  rfl

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/EmbeddedCellCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/HomotopyEquivalentFreeProductCover.lean ======
section


set_option autoImplicit false

open Set
open scoped ContinuousMap

universe u

namespace DifferentialGeometry.Topology.VanKampen

abbrev fundamentalGroupSourceFactor
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (k₀ : K) (l₀ : L) : Bool → Type u
  | false => FundamentalGroup K k₀
  | true => FundamentalGroup L l₀

noncomputable instance fundamentalGroupSourceFactorGroup
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (k₀ : K) (l₀ : L) (i : Bool) :
    Group (fundamentalGroupSourceFactor k₀ l₀ i) := by
  cases i <;> simp only [fundamentalGroupSourceFactor] <;> infer_instance

abbrev fundamentalGroupSourceFreeProduct
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (k₀ : K) (l₀ : L) :=
  Monoid.CoprodI (fundamentalGroupSourceFactor k₀ l₀)

noncomputable def fundamentalGroupSourceFactorEquiv
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2) :
    ∀ i, fundamentalGroupSourceFactor k₀ l₀ i ≃*
      fundamentalGroupFactor U V x₀ hx₀ i
  | false => DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      eU k₀ (leftBasepoint U x₀ hx₀.1) hbaseU
  | true => DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
      eV l₀ (rightBasepoint V x₀ hx₀.2) hbaseV

theorem fundamentalGroupSourceFactorEquiv_false_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2) :
    (↑(fundamentalGroupSourceFactorEquiv
      U V x₀ hx₀ k₀ l₀ eU hbaseU eV hbaseV false) :
        FundamentalGroup K k₀ →*
          FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) =
      FundamentalGroup.mapOfEq eU.toFun hbaseU := by
  rfl

theorem fundamentalGroupSourceFactorEquiv_true_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2) :
    (↑(fundamentalGroupSourceFactorEquiv
      U V x₀ hx₀ k₀ l₀ eU hbaseU eV hbaseV true) :
        FundamentalGroup L l₀ →*
          FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) =
      FundamentalGroup.mapOfEq eV.toFun hbaseV := by
  rfl

noncomputable def fundamentalGroupEquivFreeProductOfHomotopyEquiv
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupSourceFreeProduct k₀ l₀ ≃* FundamentalGroup X x₀ :=
  (DifferentialGeometry.Algebra.Group.coprodIMulEquiv
      (fundamentalGroupSourceFactor k₀ l₀)
      (fundamentalGroupFactor U V x₀ hx₀)
      (fundamentalGroupSourceFactorEquiv U V x₀ hx₀ k₀ l₀ eU hbaseU eV hbaseV)).trans
    (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)

theorem fundamentalGroupEquivFreeProductOfHomotopyEquiv_comp_left
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquiv
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU hbaseU eV hbaseV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := false)) =
      (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        (FundamentalGroup.mapOfEq eU.toFun hbaseU) := by
  ext1 g
  change (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := false)
        (FundamentalGroup.mapOfEq eU.toFun hbaseU g)) =
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
      (FundamentalGroup.mapOfEq eU.toFun hbaseU g)
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductLeft,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using DFunLike.congr_fun
      (fundamentalGroupEquivFreeProduct_comp_left U V hU hV hcover x₀ hx₀)
      (FundamentalGroup.mapOfEq eU.toFun hbaseU g)

theorem fundamentalGroupEquivFreeProductOfHomotopyEquiv_comp_right
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (hbaseU : eU k₀ = leftBasepoint U x₀ hx₀.1)
    (eV : L ≃ₕ V) (hbaseV : eV l₀ = rightBasepoint V x₀ hx₀.2)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquiv
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU hbaseU eV hbaseV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := true)) =
      (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom.comp
        (FundamentalGroup.mapOfEq eV.toFun hbaseV) := by
  ext1 g
  change (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := true)
        (FundamentalGroup.mapOfEq eV.toFun hbaseV g)) =
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom
      (FundamentalGroup.mapOfEq eV.toFun hbaseV g)
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductRight,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using DFunLike.congr_fun
      (fundamentalGroupEquivFreeProduct_comp_right U V hU hV hcover x₀ hx₀)
      (FundamentalGroup.mapOfEq eV.toFun hbaseV g)

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/HomotopyEquivalentFreeProductCover.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectorFreeProductCover.lean ======
section


set_option autoImplicit false

open Set
open scoped ContinuousMap

universe u

namespace DifferentialGeometry.Topology.VanKampen

noncomputable def fundamentalGroupSourceFactorEquivOfConnectors
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀)) :
    ∀ i, fundamentalGroupSourceFactor k₀ l₀ i ≃*
      fundamentalGroupFactor U V x₀ hx₀ i
  | false =>
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        eU k₀ (eU k₀) rfl).trans
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU)
  | true =>
      (DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv
        eV l₀ (eV l₀) rfl).trans
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV)

theorem fundamentalGroupSourceFactorEquivOfConnectors_false_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀)) :
    (↑(fundamentalGroupSourceFactorEquivOfConnectors
      U V x₀ hx₀ k₀ l₀ eU βU eV βV false) :
        FundamentalGroup K k₀ →*
          FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) =
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU).toMonoidHom.comp
        (FundamentalGroup.mapOfEq eU.toFun rfl) := by
  rfl

theorem fundamentalGroupSourceFactorEquivOfConnectors_true_toMonoidHom
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀)) :
    (↑(fundamentalGroupSourceFactorEquivOfConnectors
      U V x₀ hx₀ k₀ l₀ eU βU eV βV true) :
        FundamentalGroup L l₀ →*
          FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) =
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV).toMonoidHom.comp
        (FundamentalGroup.mapOfEq eV.toFun rfl) := by
  rfl

noncomputable def fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupSourceFreeProduct k₀ l₀ ≃* FundamentalGroup X x₀ :=
  (DifferentialGeometry.Algebra.Group.coprodIMulEquiv
      (fundamentalGroupSourceFactor k₀ l₀)
      (fundamentalGroupFactor U V x₀ hx₀)
      (fundamentalGroupSourceFactorEquivOfConnectors
        U V x₀ hx₀ k₀ l₀ eU βU eV βV)).trans
    (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)

theorem fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_left
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU βU eV βV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := false)) =
      (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU).toMonoidHom.comp
          (FundamentalGroup.mapOfEq eU.toFun rfl)) := by
  ext1 g
  change (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := false)
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU
          (FundamentalGroup.mapOfEq eU.toFun rfl g))) = _
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductLeft,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using DFunLike.congr_fun
      (fundamentalGroupEquivFreeProduct_comp_left U V hU hV hcover x₀ hx₀)
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βU
        (FundamentalGroup.mapOfEq eU.toFun rfl g))

theorem fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_right
    {K L X : Type u} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (k₀ : K) (l₀ : L)
    (eU : K ≃ₕ U) (βU : Path (leftBasepoint U x₀ hx₀.1) (eU k₀))
    (eV : L ≃ₕ V) (βV : Path (rightBasepoint V x₀ hx₀.2) (eV l₀))
    [PathConnectedSpace U] [PathConnectedSpace V]
    [SimplyConnectedSpace (↑(U ∩ V))] :
    (↑(fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
      U V hU hV hcover x₀ hx₀ k₀ l₀ eU βU eV βV) :
        fundamentalGroupSourceFreeProduct k₀ l₀ →* FundamentalGroup X x₀).comp
      (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor k₀ l₀) (i := true)) =
      (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV).toMonoidHom.comp
          (FundamentalGroup.mapOfEq eV.toFun rfl)) := by
  ext1 g
  change (fundamentalGroupEquivFreeProduct U V hU hV hcover x₀ hx₀)
      (Monoid.CoprodI.of (M := fundamentalGroupFactor U V x₀ hx₀) (i := true)
        (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV
          (FundamentalGroup.mapOfEq eV.toFun rfl g))) = _
  simpa only [MonoidHom.comp_apply, fundamentalGroupFreeProductRight,
    GrpCat.hom_ofHom, MulEquiv.coe_toMonoidHom] using DFunLike.congr_fun
      (fundamentalGroupEquivFreeProduct_comp_right U V hU hV hcover x₀ hx₀)
      (DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint βV
        (FundamentalGroup.mapOfEq eV.toFun rfl g))

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectorFreeProductCover.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectedSumNeck.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContinuousMap unitInterval

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.CellAttachment


abbrev ConnectedSumNeckCylinder :=
  CellBoundary 3 × unitInterval


def connectedSumNeckBoundaryInclusion :
    CellBoundary 3 ⊕ CellBoundary 3 → ConnectedSumNeckCylinder
  | Sum.inl b => (b, 0)
  | Sum.inr b => (b, 1)


theorem continuous_connectedSumNeckBoundaryInclusion :
    Continuous connectedSumNeckBoundaryInclusion := by
  rw [continuous_sum_dom]
  constructor
  · change Continuous fun b : CellBoundary 3 => (b, (0 : unitInterval))
    exact continuous_id.prodMk continuous_const
  · change Continuous fun b : CellBoundary 3 => (b, (1 : unitInterval))
    exact continuous_id.prodMk continuous_const


def connectedSumNeckAttachingMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    CellBoundary 3 ⊕ CellBoundary 3 → K ⊕ L
  | Sum.inl b => Sum.inl (leftBoundary b)
  | Sum.inr b => Sum.inr (rightBoundary (glue b))


theorem continuous_connectedSumNeckAttachingMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    {leftBoundary : CellBoundary 3 → K} {rightBoundary : CellBoundary 3 → L}
    (hleft : Continuous leftBoundary) (hright : Continuous rightBoundary)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) := by
  rw [continuous_sum_dom]
  constructor
  · simpa [Function.comp_def, connectedSumNeckAttachingMap] using
      continuous_inl.comp hleft
  · simpa [Function.comp_def, connectedSumNeckAttachingMap] using
      continuous_inr.comp (hright.comp glue.continuous)

abbrev ConnectedSumNeck
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :=
  AdjunctionSpace connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)


def connectedSumNeckLeftInclusion
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    K → ConnectedSumNeck leftBoundary rightBoundary glue :=
  adjunctionLower
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) ∘ Sum.inl


def connectedSumNeckRightInclusion
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    L → ConnectedSumNeck leftBoundary rightBoundary glue :=
  adjunctionLower
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) ∘ Sum.inr


theorem continuous_connectedSumNeckLeftInclusion
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckLeftInclusion leftBoundary rightBoundary glue) :=
  (continuous_adjunctionLower connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp continuous_inl


theorem continuous_connectedSumNeckRightInclusion
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckRightInclusion leftBoundary rightBoundary glue) :=
  (continuous_adjunctionLower connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp continuous_inr


theorem connectedSumNeckLeftInclusion_boundary
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (b : CellBoundary 3) :
    connectedSumNeckLeftInclusion leftBoundary rightBoundary glue (leftBoundary b) =
      adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (b, 0) :=
  (adjunction_coherence connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inl b)).symm


theorem connectedSumNeckRightInclusion_boundary
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (b : CellBoundary 3) :
    connectedSumNeckRightInclusion leftBoundary rightBoundary glue (rightBoundary (glue b)) =
      adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (b, 1) :=
  (adjunction_coherence connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inr b)).symm


def connectedSumNeckLeftRaw {K L : Type u} :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) → Prop
  | Sum.inl p => (p.2 : ℝ) < 2 / 3
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr _) => False


def connectedSumNeckRightRaw {K L : Type u} :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) → Prop
  | Sum.inl p => 1 / 3 < (p.2 : ℝ)
  | Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr _) => True

theorem connectedSumNeckLeftRaw_eq_of_rel
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    connectedSumNeckLeftRaw a = connectedSumNeckLeftRaw b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x => simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckLeftRaw]
    | inr x =>
      simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckLeftRaw]
      norm_num
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x => simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckLeftRaw]
    | inr x =>
      simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckLeftRaw]
      norm_num

theorem connectedSumNeckRightRaw_eq_of_rel
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    connectedSumNeckRightRaw a = connectedSumNeckRightRaw b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x => simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckRightRaw]
    | inr x =>
      simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckRightRaw]
      norm_num
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x => simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckRightRaw]
    | inr x =>
      simp [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap, connectedSumNeckRightRaw]
      norm_num


def connectedSumNeckLeft
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Set (ConnectedSumNeck leftBoundary rightBoundary glue) :=
  {z | Quot.lift connectedSumNeckLeftRaw
    (connectedSumNeckLeftRaw_eq_of_rel leftBoundary rightBoundary glue) z}


def connectedSumNeckRight
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Set (ConnectedSumNeck leftBoundary rightBoundary glue) :=
  {z | Quot.lift connectedSumNeckRightRaw
    (connectedSumNeckRightRaw_eq_of_rel leftBoundary rightBoundary glue) z}

@[simp]
theorem adjunctionMk_mem_connectedSumNeckLeft
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (x : ConnectedSumNeckCylinder ⊕ (K ⊕ L)) :
    adjunctionMk connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) x ∈
      connectedSumNeckLeft leftBoundary rightBoundary glue ↔
        connectedSumNeckLeftRaw x :=
  Iff.rfl

@[simp]
theorem adjunctionMk_mem_connectedSumNeckRight
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (x : ConnectedSumNeckCylinder ⊕ (K ⊕ L)) :
    adjunctionMk connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) x ∈
      connectedSumNeckRight leftBoundary rightBoundary glue ↔
        connectedSumNeckRightRaw x :=
  Iff.rfl


theorem isOpen_connectedSumNeckLeft
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    IsOpen (connectedSumNeckLeft leftBoundary rightBoundary glue) := by
  rw [← (isQuotientMap_adjunctionMk connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).isCoinducing.isOpen_preimage]
  change IsOpen {x | connectedSumNeckLeftRaw x}
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {p : ConnectedSumNeckCylinder | (p.2 : ℝ) < 2 / 3}
    exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  · change IsOpen {x : K ⊕ L | connectedSumNeckLeftRaw (Sum.inr x)}
    rw [isOpen_sum_iff]
    exact ⟨isOpen_univ, isOpen_empty⟩


theorem isOpen_connectedSumNeckRight
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    IsOpen (connectedSumNeckRight leftBoundary rightBoundary glue) := by
  rw [← (isQuotientMap_adjunctionMk connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).isCoinducing.isOpen_preimage]
  change IsOpen {x | connectedSumNeckRightRaw x}
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {p : ConnectedSumNeckCylinder | 1 / 3 < (p.2 : ℝ)}
    exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  · change IsOpen {x : K ⊕ L | connectedSumNeckRightRaw (Sum.inr x)}
    rw [isOpen_sum_iff]
    exact ⟨isOpen_empty, isOpen_univ⟩


theorem connectedSumNeckLeft_union_right
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    connectedSumNeckLeft leftBoundary rightBoundary glue ∪
        connectedSumNeckRight leftBoundary rightBoundary glue = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  change Quot.lift connectedSumNeckLeftRaw
      (connectedSumNeckLeftRaw_eq_of_rel leftBoundary rightBoundary glue) z ∨
    Quot.lift connectedSumNeckRightRaw
      (connectedSumNeckRightRaw_eq_of_rel leftBoundary rightBoundary glue) z
  refine Quot.inductionOn z ?_
  intro x
  change connectedSumNeckLeftRaw x ∨ connectedSumNeckRightRaw x
  rcases x with p | (k | l)
  · change (p.2 : ℝ) < 2 / 3 ∨ 1 / 3 < (p.2 : ℝ)
    by_cases hp : (p.2 : ℝ) < 2 / 3
    · exact Or.inl hp
    · right
      have : 1 / 3 < (2 / 3 : ℝ) := by norm_num
      exact this.trans_le (le_of_not_gt hp)
  · exact Or.inl trivial
  · exact Or.inr trivial


noncomputable def connectedSumNeckMidpoint
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (b : CellBoundary 3) :
    ConnectedSumNeck leftBoundary rightBoundary glue :=
  adjunctionCell connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
    (b, ⟨1 / 2, by constructor <;> norm_num⟩)


theorem connectedSumNeckMidpoint_mem_inter
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    connectedSumNeckMidpoint leftBoundary rightBoundary glue b ∈
      connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue := by
  constructor
  · change (1 / 2 : ℝ) < 2 / 3
    norm_num
  · change (1 / 3 : ℝ) < 1 / 2
    norm_num


abbrev ConnectedSumNeckMiddle :=
  CellBoundary 3 × Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)


def connectedSumNeckMiddleCylinderInclusion :
    ConnectedSumNeckMiddle → ConnectedSumNeckCylinder :=
  fun p => (p.1, ⟨p.2, by
    constructor
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) p.2.2.1.le
    · exact le_trans p.2.2.2.le (by norm_num : (2 / 3 : ℝ) ≤ 1)⟩)


theorem injective_connectedSumNeckMiddleCylinderInclusion :
    Function.Injective connectedSumNeckMiddleCylinderInclusion := by
  intro p q hpq
  apply Prod.ext
  · exact congrArg (fun z : ConnectedSumNeckCylinder => z.1) hpq
  · apply Subtype.ext
    exact congrArg (fun z : ConnectedSumNeckCylinder => ((z.2 : unitInterval) : ℝ)) hpq


def connectedSumNeckMiddleMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddle → ConnectedSumNeck leftBoundary rightBoundary glue :=
  adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) ∘
    connectedSumNeckMiddleCylinderInclusion


theorem continuous_connectedSumNeckMiddleMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckMiddleMap leftBoundary rightBoundary glue) := by
  apply (continuous_adjunctionCell connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp
  exact continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

noncomputable def connectedSumNeckMiddleRawProjection {K L : Type u} :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) → Option ConnectedSumNeckCylinder
  | Sum.inl p =>
      if 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3 then
        some p
      else none
  | Sum.inr _ => none

theorem connectedSumNeckMiddleRawProjection_eq_of_rel
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    connectedSumNeckMiddleRawProjection a =
      connectedSumNeckMiddleRawProjection b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [connectedSumNeckMiddleRawProjection.eq_def,
        connectedSumNeckBoundaryInclusion]
    | inr x =>
      norm_num [connectedSumNeckMiddleRawProjection.eq_def,
        connectedSumNeckBoundaryInclusion]
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [connectedSumNeckMiddleRawProjection.eq_def,
        connectedSumNeckBoundaryInclusion]
    | inr x =>
      norm_num [connectedSumNeckMiddleRawProjection.eq_def,
        connectedSumNeckBoundaryInclusion]

noncomputable def connectedSumNeckMiddleProjection
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeck leftBoundary rightBoundary glue → Option ConnectedSumNeckCylinder :=
  Quot.lift connectedSumNeckMiddleRawProjection
    (connectedSumNeckMiddleRawProjection_eq_of_rel leftBoundary rightBoundary glue)

@[simp]
theorem connectedSumNeckMiddleProjection_middleMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (p : ConnectedSumNeckMiddle) :
    connectedSumNeckMiddleProjection leftBoundary rightBoundary glue
        (connectedSumNeckMiddleMap leftBoundary rightBoundary glue p) =
      some (connectedSumNeckMiddleCylinderInclusion p) := by
  change (@connectedSumNeckMiddleRawProjection K L)
      (Sum.inl (connectedSumNeckMiddleCylinderInclusion p)) =
    some (connectedSumNeckMiddleCylinderInclusion p)
  have h : 1 / 3 < ((connectedSumNeckMiddleCylinderInclusion p).2 : ℝ) ∧
      ((connectedSumNeckMiddleCylinderInclusion p).2 : ℝ) < 2 / 3 := by
    simpa [connectedSumNeckMiddleCylinderInclusion] using p.2.2
  simp only [connectedSumNeckMiddleRawProjection.eq_def]
  split
  · rfl
  · rename_i hn
    exact (hn h).elim


theorem injective_connectedSumNeckMiddleMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Function.Injective (connectedSumNeckMiddleMap leftBoundary rightBoundary glue) := by
  intro p q hpq
  have h := congrArg
    (connectedSumNeckMiddleProjection leftBoundary rightBoundary glue) hpq
  apply injective_connectedSumNeckMiddleCylinderInclusion
  exact Option.some.inj (by simpa using h)

theorem range_connectedSumNeckMiddleMap
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Set.range (connectedSumNeckMiddleMap leftBoundary rightBoundary glue) =
      connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.2.2.2, p.2.2.1⟩
  · intro z hz
    refine Quot.inductionOn z ?_ hz
    intro x hx
    change connectedSumNeckLeftRaw x ∧ connectedSumNeckRightRaw x at hx
    rcases x with p | (k | l)
    · let q : ConnectedSumNeckMiddle := (p.1, ⟨p.2, hx.2, hx.1⟩)
      refine ⟨q, ?_⟩
      apply congrArg (adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue))
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    · exact False.elim hx.2
    · exact False.elim hx.1


def connectedSumNeckMiddleIntervalInclusion :
    Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) → unitInterval :=
  fun t ↦ ⟨t, by
    constructor
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) t.2.1.le
    · exact le_trans t.2.2.le (by norm_num : (2 / 3 : ℝ) ≤ 1)⟩


theorem isOpenEmbedding_connectedSumNeckMiddleIntervalInclusion :
    IsOpenEmbedding connectedSumNeckMiddleIntervalInclusion := by
  let hst : Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ⊆ Set.Icc 0 1 := by
    intro t ht
    exact ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
  change IsOpenEmbedding (Set.inclusion hst)
  apply Topology.IsOpenEmbedding.inclusion
  exact isOpen_Ioo.preimage continuous_subtype_val


def connectedSumNeckMiddleRawMap {K L : Type u} :
    ConnectedSumNeckMiddle → ConnectedSumNeckCylinder ⊕ (K ⊕ L) :=
  Sum.inl ∘ connectedSumNeckMiddleCylinderInclusion


theorem isOpenEmbedding_connectedSumNeckMiddleRawMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L] :
    IsOpenEmbedding (@connectedSumNeckMiddleRawMap K L) := by
  have hcyl : IsOpenEmbedding connectedSumNeckMiddleCylinderInclusion := by
    have heq : connectedSumNeckMiddleCylinderInclusion =
        Prod.map id connectedSumNeckMiddleIntervalInclusion := by
      funext p
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    rw [heq]
    exact
      (Topology.IsOpenEmbedding.id.prodMap
        isOpenEmbedding_connectedSumNeckMiddleIntervalInclusion)
  exact Topology.IsOpenEmbedding.inl.comp hcyl


abbrev ConnectedSumNeckMiddlePrequotient
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :=
  (adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)) ⁻¹'
    (connectedSumNeckLeft leftBoundary rightBoundary glue ∩
      connectedSumNeckRight leftBoundary rightBoundary glue)


def connectedSumNeckMiddlePrequotientMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddle →
      ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue :=
  fun p ↦ ⟨connectedSumNeckMiddleRawMap p, ⟨p.2.2.2, p.2.2.1⟩⟩

theorem bijective_connectedSumNeckMiddlePrequotientMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Function.Bijective
      (connectedSumNeckMiddlePrequotientMap leftBoundary rightBoundary glue) := by
  constructor
  · intro p q hpq
    apply (isOpenEmbedding_connectedSumNeckMiddleRawMap (K := K) (L := L)).injective
    exact congrArg Subtype.val hpq
  · rintro ⟨x, hx⟩
    change connectedSumNeckLeftRaw x ∧ connectedSumNeckRightRaw x at hx
    rcases x with p | (k | l)
    · let q : ConnectedSumNeckMiddle := ⟨p.1, ⟨p.2, hx.2, hx.1⟩⟩
      refine ⟨q, ?_⟩
      apply Subtype.ext
      change Sum.inl (connectedSumNeckMiddleCylinderInclusion q) = Sum.inl p
      congr 1
    · exact False.elim hx.2
    · exact False.elim hx.1


noncomputable def connectedSumNeckMiddlePrequotientHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddle ≃ₜ
      ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue :=
  let hemb : IsEmbedding
      (connectedSumNeckMiddlePrequotientMap leftBoundary rightBoundary glue) :=
    (isOpenEmbedding_connectedSumNeckMiddleRawMap (K := K) (L := L)).isEmbedding.codRestrict
      (ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue)
      (fun p ↦ (show connectedSumNeckMiddleRawMap p ∈
          ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue from
        ⟨p.2.2.2, p.2.2.1⟩))
  hemb.toHomeomorphOfSurjective
    (bijective_connectedSumNeckMiddlePrequotientMap
      leftBoundary rightBoundary glue).2


def connectedSumNeckMiddleQuotientMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue →
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
  (connectedSumNeckLeft leftBoundary rightBoundary glue ∩
      connectedSumNeckRight leftBoundary rightBoundary glue).restrictPreimage
    (adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue))


theorem isQuotientMap_connectedSumNeckMiddleQuotientMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    IsQuotientMap (connectedSumNeckMiddleQuotientMap
      leftBoundary rightBoundary glue) :=
  (isQuotientMap_adjunctionMk connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).restrictPreimage_isOpen
      ((isOpen_connectedSumNeckLeft leftBoundary rightBoundary glue).inter
        (isOpen_connectedSumNeckRight leftBoundary rightBoundary glue))


theorem injective_connectedSumNeckMiddleQuotientMap
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Function.Injective (connectedSumNeckMiddleQuotientMap
      leftBoundary rightBoundary glue) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  apply Subtype.ext
  change connectedSumNeckLeftRaw x ∧ connectedSumNeckRightRaw x at hx
  change connectedSumNeckLeftRaw y ∧ connectedSumNeckRightRaw y at hy
  have hxy' : adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) x =
    adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) y :=
    congrArg Subtype.val hxy
  rcases x with p | (k | l)
  · rcases y with q | (k' | l')
    · have hproj := congrArg
          (connectedSumNeckMiddleProjection leftBoundary rightBoundary glue) hxy'
      change (@connectedSumNeckMiddleRawProjection K L) (Sum.inl p) =
        (@connectedSumNeckMiddleRawProjection K L) (Sum.inl q) at hproj
      simp only [connectedSumNeckMiddleRawProjection.eq_def] at hproj
      rw [ite_eq_left ⟨hx.2, hx.1⟩, ite_eq_left ⟨hy.2, hy.1⟩] at hproj
      exact congrArg (Sum.inl : ConnectedSumNeckCylinder →
        ConnectedSumNeckCylinder ⊕ (K ⊕ L)) (Option.some.inj hproj)
    · exact False.elim hy.2
    · exact False.elim hy.1
  · exact False.elim hx.2
  · exact False.elim hx.1


noncomputable def connectedSumNeckMiddleQuotientHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddlePrequotient leftBoundary rightBoundary glue ≃ₜ
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
  IsHomeomorph.homeomorph _
    ((isHomeomorph_iff_isQuotientMap_injective).2
      ⟨isQuotientMap_connectedSumNeckMiddleQuotientMap
          leftBoundary rightBoundary glue,
        injective_connectedSumNeckMiddleQuotientMap
          leftBoundary rightBoundary glue⟩)


noncomputable def connectedSumNeckMiddleHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckMiddle ≃ₜ
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
  (connectedSumNeckMiddlePrequotientHomeomorph
      leftBoundary rightBoundary glue).trans
    (connectedSumNeckMiddleQuotientHomeomorph
      leftBoundary rightBoundary glue)

@[simp]
theorem connectedSumNeckMiddleHomeomorph_apply_coe
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (p : ConnectedSumNeckMiddle) :
    ↑(connectedSumNeckMiddleHomeomorph leftBoundary rightBoundary glue p) =
      connectedSumNeckMiddleMap leftBoundary rightBoundary glue p :=
  rfl


theorem simplyConnectedSpace_connectedSumNeck_inter
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    SimplyConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) := by
  let hinterval : ContractibleSpace (Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)) :=
    (convex_Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)).contractibleSpace
      ⟨(1 / 2 : ℝ), by norm_num⟩
  let _ := hinterval
  let _ : SimplyConnectedSpace (CellBoundary 3) :=
    simplyConnectedSpace_cellBoundaryThree
  let e :
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
          connectedSumNeckRight leftBoundary rightBoundary glue) ≃ₕ
        CellBoundary 3 :=
    (connectedSumNeckMiddleHomeomorph
        leftBoundary rightBoundary glue).symm.toHomotopyEquiv |>.trans
      (prodHomotopyEquivLeftOfContractible
        (CellBoundary 3) (Set.Ioo (1 / 3 : ℝ) (2 / 3 : ℝ)))
  exact e.simplyConnectedSpace

end DifferentialGeometry.Topology.ThreeManifold
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectedSumNeck.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckHomotopy.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContinuousMap unitInterval

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.CellAttachment

noncomputable def connectedSumNeckBoundaryBasepoint : CellBoundary 3 :=
  cellBoundaryThreeHomeomorphSphereTwo.symm DifferentialGeometry.Topology.sphereTwoNorth




abbrev ConnectedSumNeckLeftPrequotient
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :=
  (adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)) ⁻¹'
    connectedSumNeckLeft leftBoundary rightBoundary glue


def connectedSumNeckLeftQuotientMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue →
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
  (connectedSumNeckLeft leftBoundary rightBoundary glue).restrictPreimage
    (adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue))


theorem isQuotientMap_connectedSumNeckLeftQuotientMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    IsQuotientMap
      (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue) :=
  (isQuotientMap_adjunctionMk connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).restrictPreimage_isOpen
      (isOpen_connectedSumNeckLeft leftBoundary rightBoundary glue)


noncomputable def connectedSumNeckLeftQuotientContinuousMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    C(ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue,
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) :=
  ⟨connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue,
    (isQuotientMap_connectedSumNeckLeftQuotientMap
      leftBoundary rightBoundary glue).continuous⟩

theorem isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    IsQuotientMap ⇑(connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue) :=
  isQuotientMap_connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue

noncomputable def connectedSumNeckLeftRawRetractionTotal
    {K L : Type u} (leftBoundary : CellBoundary 3 → K) :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) → K
  | Sum.inl p => leftBoundary p.1
  | Sum.inr (Sum.inl k) => k
  | Sum.inr (Sum.inr _) => leftBoundary connectedSumNeckBoundaryBasepoint

theorem continuous_connectedSumNeckLeftRawRetractionTotal
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    {leftBoundary : CellBoundary 3 → K} (hleft : Continuous leftBoundary) :
    Continuous (@connectedSumNeckLeftRawRetractionTotal K L leftBoundary) := by
  have h : Continuous (Sum.elim
      (fun p : ConnectedSumNeckCylinder ↦ leftBoundary p.1)
      (Sum.elim id
        (fun _ : L ↦ leftBoundary connectedSumNeckBoundaryBasepoint))) := by
    apply Continuous.sumElim
    · exact hleft.comp continuous_fst
    · apply Continuous.sumElim
      · exact continuous_id
      · exact continuous_const
  convert h using 1
  funext z
  rcases z with p | (k | l) <;> rfl


noncomputable def connectedSumNeckLeftRawRetraction
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue → K :=
  connectedSumNeckLeftRawRetractionTotal leftBoundary ∘ Subtype.val

theorem continuous_connectedSumNeckLeftRawRetraction
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    {leftBoundary : CellBoundary 3 → K} (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckLeftRawRetraction
      leftBoundary rightBoundary glue) :=
  (continuous_connectedSumNeckLeftRawRetractionTotal hleft).comp continuous_subtype_val


noncomputable def connectedSumNeckLeftRawRetractionContinuousMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    C(ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue, K) :=
  ⟨connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue,
    continuous_connectedSumNeckLeftRawRetraction hleft rightBoundary glue⟩


noncomputable def connectedSumNeckLeftRetractionCodeRaw
    {K L : Type u} (leftBoundary : CellBoundary 3 → K) :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) → Option K
  | Sum.inl p =>
      if (p.2 : ℝ) < 2 / 3 then some (leftBoundary p.1) else none
  | Sum.inr (Sum.inl k) => some k
  | Sum.inr (Sum.inr _) => none

theorem connectedSumNeckLeftRetractionCodeRaw_eq_of_rel
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    connectedSumNeckLeftRetractionCodeRaw leftBoundary a =
      connectedSumNeckLeftRetractionCodeRaw leftBoundary b := by
  rcases hab with ⟨s, hs | hs⟩
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [connectedSumNeckLeftRetractionCodeRaw,
        connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
    | inr x =>
      norm_num [connectedSumNeckLeftRetractionCodeRaw,
        connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
  · rcases hs with ⟨rfl, rfl⟩
    cases s with
    | inl x =>
      norm_num [connectedSumNeckLeftRetractionCodeRaw,
        connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
    | inr x =>
      norm_num [connectedSumNeckLeftRetractionCodeRaw,
        connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]


noncomputable def connectedSumNeckLeftRetractionCode
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeck leftBoundary rightBoundary glue → Option K :=
  Quot.lift (connectedSumNeckLeftRetractionCodeRaw leftBoundary)
    (connectedSumNeckLeftRetractionCodeRaw_eq_of_rel
      leftBoundary rightBoundary glue)

@[simp]
theorem connectedSumNeckLeftRetractionCode_quotientMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftRetractionCode leftBoundary rightBoundary glue
        (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue z) =
      some (connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue z) := by
  rcases z with ⟨z, hz⟩
  change connectedSumNeckLeftRaw z at hz
  rcases z with p | (k | l)
  · change (p.2 : ℝ) < 2 / 3 at hz
    change (if (p.2 : ℝ) < 2 / 3 then some (leftBoundary p.1) else none) =
      some (leftBoundary p.1)
    rw [ite_eq_left hz]
  · rfl
  · exact False.elim hz


theorem connectedSumNeckLeftRawRetraction_factorsThrough
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Function.FactorsThrough
      ⇑(connectedSumNeckLeftRawRetractionContinuousMap
        leftBoundary hleft rightBoundary glue)
      ⇑(connectedSumNeckLeftQuotientContinuousMap
        leftBoundary rightBoundary glue) := by
  intro x y hxy
  apply Option.some.inj
  change some (connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue x) =
    some (connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue y)
  rw [← connectedSumNeckLeftRetractionCode_quotientMap,
    ← connectedSumNeckLeftRetractionCode_quotientMap]
  exact congrArg (connectedSumNeckLeftRetractionCode leftBoundary rightBoundary glue)
    (congrArg Subtype.val hxy)


noncomputable def connectedSumNeckLeftRetraction
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    C(↑(connectedSumNeckLeft leftBoundary rightBoundary glue), K) :=
  (isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue).lift
    (connectedSumNeckLeftRawRetractionContinuousMap
      leftBoundary hleft rightBoundary glue)
    (connectedSumNeckLeftRawRetraction_factorsThrough
      leftBoundary hleft rightBoundary glue)


def connectedSumNeckLeftCoverInclusion
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    C(K, ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) where
  toFun k := ⟨connectedSumNeckLeftInclusion leftBoundary rightBoundary glue k, trivial⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_connectedSumNeckLeftInclusion leftBoundary rightBoundary glue) _

@[simp]
theorem connectedSumNeckLeftRetraction_inclusion
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (k : K) :
    connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue
        (connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue k) = k := by
  let z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue :=
    ⟨Sum.inr (Sum.inl k), trivial⟩
  have hcomp := ContinuousMap.congr_fun
    ((isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue).lift_comp
        (connectedSumNeckLeftRawRetractionContinuousMap
          leftBoundary hleft rightBoundary glue)
        (connectedSumNeckLeftRawRetraction_factorsThrough
          leftBoundary hleft rightBoundary glue)) z
  exact hcomp


noncomputable def connectedSumNeckLeftPushCylinder
    (s : I) (p : ConnectedSumNeckCylinder) : ConnectedSumNeckCylinder :=
  ⟨p.1, ⟨(1 - (s : ℝ)) * (p.2 : ℝ), by
    constructor <;> nlinarith [s.2.1, s.2.2, p.2.2.1, p.2.2.2]⟩⟩

theorem continuous_connectedSumNeckLeftPushCylinder :
    Continuous (fun p : I × ConnectedSumNeckCylinder ↦
      connectedSumNeckLeftPushCylinder p.1 p.2) := by
  apply continuous_fst.comp continuous_snd |>.prodMk
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_subtype_val.comp continuous_snd).comp continuous_snd)

@[simp]
theorem connectedSumNeckLeftPushCylinder_zero (p : ConnectedSumNeckCylinder) :
    connectedSumNeckLeftPushCylinder 0 p = p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [connectedSumNeckLeftPushCylinder]

@[simp]
theorem connectedSumNeckLeftPushCylinder_one (p : ConnectedSumNeckCylinder) :
    connectedSumNeckLeftPushCylinder 1 p = (p.1, 0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [connectedSumNeckLeftPushCylinder]

@[simp]
theorem connectedSumNeckLeftPushCylinder_leftEndpoint
    (s : I) (b : CellBoundary 3) :
    connectedSumNeckLeftPushCylinder s (b, 0) = (b, 0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [connectedSumNeckLeftPushCylinder]

theorem connectedSumNeckLeftPushCylinder_mem
    (s : I) (p : ConnectedSumNeckCylinder) (hp : (p.2 : ℝ) < 2 / 3) :
    ((connectedSumNeckLeftPushCylinder s p).2 : ℝ) < 2 / 3 := by
  change (1 - (s : ℝ)) * (p.2 : ℝ) < 2 / 3
  nlinarith [s.2.1, s.2.2, p.2.2.1]


noncomputable def connectedSumNeckLeftPushRawTotal
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    I × (ConnectedSumNeckCylinder ⊕ (K ⊕ L)) →
      ConnectedSumNeck leftBoundary rightBoundary glue
  | (s, Sum.inl p) =>
      adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
        (connectedSumNeckLeftPushCylinder s p)
  | (_, Sum.inr (Sum.inl k)) =>
      connectedSumNeckLeftInclusion leftBoundary rightBoundary glue k
  | (_, Sum.inr (Sum.inr _)) =>
      connectedSumNeckLeftInclusion leftBoundary rightBoundary glue
        (leftBoundary connectedSumNeckBoundaryBasepoint)

theorem continuous_connectedSumNeckLeftPushRawTotal
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckLeftPushRawTotal
      leftBoundary rightBoundary glue) := by
  have hright : Continuous (Sum.elim
      (connectedSumNeckLeftInclusion leftBoundary rightBoundary glue)
      (fun _ : L ↦ connectedSumNeckLeftInclusion leftBoundary rightBoundary glue
        (leftBoundary connectedSumNeckBoundaryBasepoint))) := by
    apply Continuous.sumElim
    · exact continuous_connectedSumNeckLeftInclusion
        leftBoundary rightBoundary glue
    · exact continuous_const
  have hsum : Continuous (Sum.elim
      (fun p : I × ConnectedSumNeckCylinder ↦
        adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (connectedSumNeckLeftPushCylinder p.1 p.2))
      (fun p : I × (K ⊕ L) ↦ Sum.elim
        (connectedSumNeckLeftInclusion leftBoundary rightBoundary glue)
        (fun _ : L ↦ connectedSumNeckLeftInclusion leftBoundary rightBoundary glue
          (leftBoundary connectedSumNeckBoundaryBasepoint)) p.2)) := by
    apply Continuous.sumElim
    · exact (continuous_adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp
          continuous_connectedSumNeckLeftPushCylinder
    · exact hright.comp continuous_snd
  let e : I × (ConnectedSumNeckCylinder ⊕ (K ⊕ L)) ≃ₜ
      (I × ConnectedSumNeckCylinder) ⊕ (I × (K ⊕ L)) :=
    Homeomorph.prodSumDistrib
  have hcomp := hsum.comp e.continuous
  convert hcomp using 1
  funext p
  rcases p with ⟨s, p | (k | l)⟩ <;> rfl


noncomputable def connectedSumNeckLeftPushRaw
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    I × ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue →
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
  fun p ↦ ⟨connectedSumNeckLeftPushRawTotal leftBoundary rightBoundary glue
      (p.1, p.2.1), by
    rcases p with ⟨s, ⟨z, hz⟩⟩
    change connectedSumNeckLeftRaw z at hz
    rcases z with q | (k | l)
    · exact connectedSumNeckLeftPushCylinder_mem s q hz
    · exact trivial
    · exact False.elim hz⟩

theorem continuous_connectedSumNeckLeftPushRaw
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue) := by
  apply Continuous.subtype_mk
  exact (continuous_connectedSumNeckLeftPushRawTotal
    leftBoundary rightBoundary glue).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

noncomputable def connectedSumNeckLeftPushCodeRaw
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (s : I) :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) →
      Option ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)
  | Sum.inl p =>
      if hp : (p.2 : ℝ) < 2 / 3 then
        some ⟨adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (connectedSumNeckLeftPushCylinder s p),
          connectedSumNeckLeftPushCylinder_mem s p hp⟩
      else none
  | Sum.inr (Sum.inl k) =>
      some ⟨connectedSumNeckLeftInclusion leftBoundary rightBoundary glue k, trivial⟩
  | Sum.inr (Sum.inr _) => none

theorem connectedSumNeckLeftPushCodeRaw_eq_of_rel
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    connectedSumNeckLeftPushCodeRaw leftBoundary rightBoundary glue s a =
      connectedSumNeckLeftPushCodeRaw leftBoundary rightBoundary glue s b := by
  rcases hab with ⟨q, hq | hq⟩
  · rcases hq with ⟨rfl, rfl⟩
    cases q with
    | inl b =>
      simp only [connectedSumNeckLeftPushCodeRaw.eq_def]
      split
      · change some _ = some _
        congr 2
        change adjunctionCell connectedSumNeckBoundaryInclusion
            (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
              (connectedSumNeckLeftPushCylinder s (b, 0)) = _
        rw [connectedSumNeckLeftPushCylinder_leftEndpoint]
        exact adjunction_coherence connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inl b)
      · rename_i h
        norm_num [connectedSumNeckBoundaryInclusion] at h
    | inr b =>
      simp only [connectedSumNeckLeftPushCodeRaw.eq_def]
      split
      · rename_i h
        norm_num [connectedSumNeckBoundaryInclusion] at h
      · simp only [connectedSumNeckAttachingMap]
  · rcases hq with ⟨rfl, rfl⟩
    symm
    cases q with
    | inl b =>
      simp only [connectedSumNeckLeftPushCodeRaw.eq_def]
      split
      · change some _ = some _
        congr 2
        change adjunctionCell connectedSumNeckBoundaryInclusion
            (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
              (connectedSumNeckLeftPushCylinder s (b, 0)) = _
        rw [connectedSumNeckLeftPushCylinder_leftEndpoint]
        exact adjunction_coherence connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inl b)
      · rename_i h
        norm_num [connectedSumNeckBoundaryInclusion] at h
    | inr b =>
      simp only [connectedSumNeckLeftPushCodeRaw.eq_def]
      split
      · rename_i h
        norm_num [connectedSumNeckBoundaryInclusion] at h
      · simp only [connectedSumNeckAttachingMap]


noncomputable def connectedSumNeckLeftPushCode
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (s : I) :
    ConnectedSumNeck leftBoundary rightBoundary glue →
      Option ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
  Quot.lift (connectedSumNeckLeftPushCodeRaw leftBoundary rightBoundary glue s)
    (connectedSumNeckLeftPushCodeRaw_eq_of_rel
      leftBoundary rightBoundary glue s)

@[simp]
theorem connectedSumNeckLeftPushCode_quotientMap
    {K L : Type u} (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (s : I) (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftPushCode leftBoundary rightBoundary glue s
        (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue z) =
      some (connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, z)) := by
  rcases z with ⟨z, hz⟩
  change connectedSumNeckLeftRaw z at hz
  rcases z with p | (k | l)
  · change (if hp : (p.2 : ℝ) < 2 / 3 then
        some (⟨adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (connectedSumNeckLeftPushCylinder s p),
          connectedSumNeckLeftPushCylinder_mem s p hp⟩ :
            ↑(connectedSumNeckLeft leftBoundary rightBoundary glue))
      else none) =
        some (⟨adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (connectedSumNeckLeftPushCylinder s p),
          connectedSumNeckLeftPushCylinder_mem s p hz⟩ :
            ↑(connectedSumNeckLeft leftBoundary rightBoundary glue))
    split
    · rfl
    · contradiction
  · rfl
  · exact False.elim hz


theorem connectedSumNeckLeftPushRaw_factorsThrough
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I) :
    Function.FactorsThrough
      (fun z ↦ connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, z))
      (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue) := by
  intro x y hxy
  apply Option.some.inj
  change some (connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, x)) =
    some (connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, y))
  rw [← connectedSumNeckLeftPushCode_quotientMap,
    ← connectedSumNeckLeftPushCode_quotientMap]
  exact congrArg (connectedSumNeckLeftPushCode leftBoundary rightBoundary glue s)
    (congrArg Subtype.val hxy)


noncomputable def connectedSumNeckLeftPushRawContinuousMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I) :
    C(ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue,
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) :=
  ⟨fun z ↦ connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, z),
    (continuous_connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue).comp
      (continuous_const.prodMk continuous_id)⟩


theorem connectedSumNeckLeftPushRawContinuousMap_factorsThrough
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I) :
    Function.FactorsThrough
      ⇑(connectedSumNeckLeftPushRawContinuousMap
        leftBoundary rightBoundary glue s)
      ⇑(connectedSumNeckLeftQuotientContinuousMap
        leftBoundary rightBoundary glue) :=
  connectedSumNeckLeftPushRaw_factorsThrough leftBoundary rightBoundary glue s


noncomputable def connectedSumNeckLeftPushAt
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I) :
    C(↑(connectedSumNeckLeft leftBoundary rightBoundary glue),
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) :=
  (isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue).lift
    (connectedSumNeckLeftPushRawContinuousMap
      leftBoundary rightBoundary glue s)
    (connectedSumNeckLeftPushRawContinuousMap_factorsThrough
      leftBoundary rightBoundary glue s)

@[simp]
theorem connectedSumNeckLeftPushAt_quotientMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (s : I)
    (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftPushAt leftBoundary rightBoundary glue s
        (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue z) =
      connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (s, z) :=
  ContinuousMap.congr_fun
    ((isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue).lift_comp
        (connectedSumNeckLeftPushRawContinuousMap
          leftBoundary rightBoundary glue s)
        (connectedSumNeckLeftPushRawContinuousMap_factorsThrough
          leftBoundary rightBoundary glue s)) z


noncomputable def connectedSumNeckLeftPush
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    I × ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) →
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
  fun p ↦ connectedSumNeckLeftPushAt
    leftBoundary rightBoundary glue p.1 p.2

theorem continuous_connectedSumNeckLeftPush
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckLeftPush leftBoundary rightBoundary glue) := by
  apply (isQuotientMap_connectedSumNeckLeftQuotientMap
    leftBoundary rightBoundary glue).continuous_lift_prod_right
  have heq : (fun p : I ×
      ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue ↦
        connectedSumNeckLeftPush leftBoundary rightBoundary glue
          (p.1, connectedSumNeckLeftQuotientMap
            leftBoundary rightBoundary glue p.2)) =
      connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue := by
    funext p
    exact connectedSumNeckLeftPushAt_quotientMap
      leftBoundary rightBoundary glue p.1 p.2
  rw [heq]
  exact continuous_connectedSumNeckLeftPushRaw
    leftBoundary rightBoundary glue

@[simp]
theorem connectedSumNeckLeftRawRetraction_quotientMap
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue
        (connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue z) =
      connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue z :=
  ContinuousMap.congr_fun
    ((isQuotientMap_connectedSumNeckLeftQuotientContinuousMap
      leftBoundary rightBoundary glue).lift_comp
        (connectedSumNeckLeftRawRetractionContinuousMap
          leftBoundary hleft rightBoundary glue)
        (connectedSumNeckLeftRawRetraction_factorsThrough
          leftBoundary hleft rightBoundary glue)) z

@[simp]
theorem connectedSumNeckLeftPushRaw_zero
    {K L : Type u}
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (0, z) =
      connectedSumNeckLeftQuotientMap leftBoundary rightBoundary glue z := by
  apply Subtype.ext
  rcases z with ⟨z, hz⟩
  change connectedSumNeckLeftRaw z at hz
  rcases z with p | (k | l)
  · change adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
        (connectedSumNeckLeftPushCylinder 0 p) = _
    rw [connectedSumNeckLeftPushCylinder_zero]
    rfl
  · rfl
  · exact False.elim hz

@[simp]
theorem connectedSumNeckLeftPushRaw_one
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (z : ConnectedSumNeckLeftPrequotient leftBoundary rightBoundary glue) :
    connectedSumNeckLeftPushRaw leftBoundary rightBoundary glue (1, z) =
      connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue
        (connectedSumNeckLeftRawRetraction leftBoundary rightBoundary glue z) := by
  apply Subtype.ext
  rcases z with ⟨z, hz⟩
  change connectedSumNeckLeftRaw z at hz
  rcases z with p | (k | l)
  · change adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
        (connectedSumNeckLeftPushCylinder 1 p) =
      connectedSumNeckLeftInclusion leftBoundary rightBoundary glue (leftBoundary p.1)
    rw [connectedSumNeckLeftPushCylinder_one]
    exact adjunction_coherence connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inl p.1)
  · rfl
  · exact False.elim hz

@[simp]
theorem connectedSumNeckLeftPush_zero
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (q : ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) :
    connectedSumNeckLeftPush leftBoundary rightBoundary glue (0, q) = q := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_connectedSumNeckLeftQuotientMap
    leftBoundary rightBoundary glue).surjective q
  rw [connectedSumNeckLeftPush, connectedSumNeckLeftPushAt_quotientMap,
    connectedSumNeckLeftPushRaw_zero]

@[simp]
theorem connectedSumNeckLeftPush_one
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (q : ↑(connectedSumNeckLeft leftBoundary rightBoundary glue)) :
    connectedSumNeckLeftPush leftBoundary rightBoundary glue (1, q) =
      connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue
        (connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue q) := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_connectedSumNeckLeftQuotientMap
    leftBoundary rightBoundary glue).surjective q
  rw [connectedSumNeckLeftPush, connectedSumNeckLeftPushAt_quotientMap,
    connectedSumNeckLeftPushRaw_one,
    connectedSumNeckLeftRawRetraction_quotientMap]

noncomputable def connectedSumNeckLeftHomotopyEquiv
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    K ≃ₕ ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) where
  toFun := connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue
  invFun := connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue
  left_inv := by
    rw [show (connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue).comp
        (connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue) =
      ContinuousMap.id K by
        ext k
        exact connectedSumNeckLeftRetraction_inclusion
          leftBoundary hleft rightBoundary glue k]
  right_inv := by
    let H : ContinuousMap.Homotopy
        (ContinuousMap.id ↑(connectedSumNeckLeft leftBoundary rightBoundary glue))
        ((connectedSumNeckLeftCoverInclusion leftBoundary rightBoundary glue).comp
          (connectedSumNeckLeftRetraction leftBoundary hleft rightBoundary glue)) := {
      toContinuousMap := ⟨connectedSumNeckLeftPush leftBoundary rightBoundary glue,
        continuous_connectedSumNeckLeftPush leftBoundary rightBoundary glue⟩
      map_zero_left := connectedSumNeckLeftPush_zero leftBoundary rightBoundary glue
      map_one_left := connectedSumNeckLeftPush_one
        leftBoundary hleft rightBoundary glue
    }
    exact ⟨H.symm⟩




def connectedSumNeckReverseCylinderHomeomorph
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckCylinder ≃ₜ ConnectedSumNeckCylinder :=
  glue.prodCongr unitInterval.symmHomeomorph

@[simp]
theorem connectedSumNeckReverseCylinderHomeomorph_apply
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (p : ConnectedSumNeckCylinder) :
    connectedSumNeckReverseCylinderHomeomorph glue p =
      (glue p.1, unitInterval.symm p.2) :=
  rfl


def connectedSumNeckReverseRawHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeckCylinder ⊕ (K ⊕ L) ≃ₜ
      ConnectedSumNeckCylinder ⊕ (L ⊕ K) :=
  (connectedSumNeckReverseCylinderHomeomorph glue).sumCongr
    (Homeomorph.sumComm K L)

@[simp]
theorem connectedSumNeckReverseRawHomeomorph_inl
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (p : ConnectedSumNeckCylinder) :
    connectedSumNeckReverseRawHomeomorph (K := K) (L := L) glue (Sum.inl p) =
      Sum.inl (glue p.1, unitInterval.symm p.2) :=
  rfl

@[simp]
theorem connectedSumNeckReverseRawHomeomorph_inr_inl
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (k : K) :
    connectedSumNeckReverseRawHomeomorph (K := K) (L := L) glue
        (Sum.inr (Sum.inl k)) = Sum.inr (Sum.inr k) :=
  rfl

@[simp]
theorem connectedSumNeckReverseRawHomeomorph_inr_inr
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (l : L) :
    connectedSumNeckReverseRawHomeomorph (K := K) (L := L) glue
        (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inl l) :=
  rfl

theorem connectedSumNeckReverseRaw_eq_of_rel
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (a b : ConnectedSumNeckCylinder ⊕ (K ⊕ L))
    (hab : adjunctionRel connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) a b) :
    adjunctionMk connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (connectedSumNeckReverseRawHomeomorph glue a) =
      adjunctionMk connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (connectedSumNeckReverseRawHomeomorph glue b) := by
  rcases hab with ⟨q, hq | hq⟩
  · rcases hq with ⟨rfl, rfl⟩
    cases q with
    | inl b =>
      simp only [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap,
        connectedSumNeckReverseRawHomeomorph_inl,
        connectedSumNeckReverseRawHomeomorph_inr_inl,
        unitInterval.symm_zero]
      change adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
            (glue b, 1) =
        adjunctionLower (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
          (Sum.inr (leftBoundary b))
      convert adjunction_coherence connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (Sum.inr (glue b)) using 1 <;>
          simp [connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
    | inr b =>
      simp only [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap,
        connectedSumNeckReverseRawHomeomorph_inl,
        connectedSumNeckReverseRawHomeomorph_inr_inr,
        unitInterval.symm_one]
      change adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
            (glue b, 0) =
        adjunctionLower (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
          (Sum.inl (rightBoundary (glue b)))
      convert adjunction_coherence connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (Sum.inl (glue b)) using 1 <;>
          simp [connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
  · rcases hq with ⟨rfl, rfl⟩
    symm
    cases q with
    | inl b =>
      simp only [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap,
        connectedSumNeckReverseRawHomeomorph_inl,
        connectedSumNeckReverseRawHomeomorph_inr_inl,
        unitInterval.symm_zero]
      change adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
            (glue b, 1) =
        adjunctionLower (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
          (Sum.inr (leftBoundary b))
      convert adjunction_coherence connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (Sum.inr (glue b)) using 1 <;>
          simp [connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]
    | inr b =>
      simp only [connectedSumNeckBoundaryInclusion,
        connectedSumNeckAttachingMap,
        connectedSumNeckReverseRawHomeomorph_inl,
        connectedSumNeckReverseRawHomeomorph_inr_inr,
        unitInterval.symm_one]
      change adjunctionCell connectedSumNeckBoundaryInclusion
          (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
            (glue b, 0) =
        adjunctionLower (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
          (Sum.inl (rightBoundary (glue b)))
      convert adjunction_coherence connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
        (Sum.inl (glue b)) using 1 <;>
          simp [connectedSumNeckBoundaryInclusion, connectedSumNeckAttachingMap]


noncomputable def connectedSumNeckReverse
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeck leftBoundary rightBoundary glue →
      ConnectedSumNeck rightBoundary leftBoundary glue.symm :=
  Quot.lift (fun z ↦ adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)
      (connectedSumNeckReverseRawHomeomorph glue z))
    (connectedSumNeckReverseRaw_eq_of_rel leftBoundary rightBoundary glue)

theorem continuous_connectedSumNeckReverse
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    Continuous (connectedSumNeckReverse leftBoundary rightBoundary glue) := by
  apply continuous_adjunction_lift connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
    (connectedSumNeckReverseRaw_eq_of_rel leftBoundary rightBoundary glue)
  exact (continuous_adjunctionMk connectedSumNeckBoundaryInclusion
    (connectedSumNeckAttachingMap rightBoundary leftBoundary glue.symm)).comp
      (connectedSumNeckReverseRawHomeomorph glue).continuous

@[simp]
theorem connectedSumNeckReverse_reverse
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (q : ConnectedSumNeck leftBoundary rightBoundary glue) :
    connectedSumNeckReverse rightBoundary leftBoundary glue.symm
        (connectedSumNeckReverse leftBoundary rightBoundary glue q) = q := by
  refine Quot.inductionOn q ?_
  intro z
  rcases z with p | (k | l)
  · change adjunctionMk connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
        (Sum.inl (glue.symm (glue p.1),
          unitInterval.symm (unitInterval.symm p.2))) =
      adjunctionMk connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue) (Sum.inl p)
    congr 3 <;> simp
  · rfl
  · rfl


noncomputable def connectedSumNeckReverseHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ConnectedSumNeck leftBoundary rightBoundary glue ≃ₜ
      ConnectedSumNeck rightBoundary leftBoundary glue.symm where
  toFun := connectedSumNeckReverse leftBoundary rightBoundary glue
  invFun := connectedSumNeckReverse rightBoundary leftBoundary glue.symm
  left_inv := connectedSumNeckReverse_reverse leftBoundary rightBoundary glue
  right_inv := connectedSumNeckReverse_reverse rightBoundary leftBoundary glue.symm
  continuous_toFun := continuous_connectedSumNeckReverse leftBoundary rightBoundary glue
  continuous_invFun := continuous_connectedSumNeckReverse
    rightBoundary leftBoundary glue.symm

theorem connectedSumNeckReverse_mem_left_iff_mem_right
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (q : ConnectedSumNeck leftBoundary rightBoundary glue) :
    connectedSumNeckReverse leftBoundary rightBoundary glue q ∈
        connectedSumNeckLeft rightBoundary leftBoundary glue.symm ↔
      q ∈ connectedSumNeckRight leftBoundary rightBoundary glue := by
  refine Quot.inductionOn q ?_
  intro z
  rcases z with p | (k | l)
  · change 1 - (p.2 : ℝ) < 2 / 3 ↔ 1 / 3 < (p.2 : ℝ)
    constructor <;> intro h <;> linarith
  · rfl
  · rfl

noncomputable def connectedSumNeckRightToSwappedLeftHomeomorph
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    ↑(connectedSumNeckRight leftBoundary rightBoundary glue) ≃ₜ
      ↑(connectedSumNeckLeft rightBoundary leftBoundary glue.symm) where
  toFun q := ⟨connectedSumNeckReverse leftBoundary rightBoundary glue q,
    (connectedSumNeckReverse_mem_left_iff_mem_right
      leftBoundary rightBoundary glue q).2 q.2⟩
  invFun q := ⟨connectedSumNeckReverse rightBoundary leftBoundary glue.symm q, by
    have h := connectedSumNeckReverse_mem_left_iff_mem_right
      leftBoundary rightBoundary glue
        (connectedSumNeckReverse rightBoundary leftBoundary glue.symm q)
    have hr : connectedSumNeckReverse leftBoundary rightBoundary glue
        (connectedSumNeckReverse rightBoundary leftBoundary glue.symm q) = q := by
      simpa using connectedSumNeckReverse_reverse
        rightBoundary leftBoundary glue.symm q
    rw [hr] at h
    exact h.1 q.2⟩
  left_inv := fun q ↦ Subtype.ext
    (connectedSumNeckReverse_reverse leftBoundary rightBoundary glue q)
  right_inv := fun q ↦ Subtype.ext
    (connectedSumNeckReverse_reverse rightBoundary leftBoundary glue.symm q)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_connectedSumNeckReverse leftBoundary rightBoundary glue).comp
      continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_connectedSumNeckReverse rightBoundary leftBoundary glue.symm).comp
      continuous_subtype_val) _


def connectedSumNeckRightCoverInclusion
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    C(L, ↑(connectedSumNeckRight leftBoundary rightBoundary glue)) where
  toFun l := ⟨connectedSumNeckRightInclusion leftBoundary rightBoundary glue l, trivial⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_connectedSumNeckRightInclusion leftBoundary rightBoundary glue) _


noncomputable def connectedSumNeckRightHomotopyEquiv
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (hright : Continuous rightBoundary) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    L ≃ₕ ↑(connectedSumNeckRight leftBoundary rightBoundary glue) :=
  (connectedSumNeckLeftHomotopyEquiv
      rightBoundary hright leftBoundary glue.symm).trans
    (connectedSumNeckRightToSwappedLeftHomeomorph
      leftBoundary rightBoundary glue).symm.toHomotopyEquiv

@[simp]
theorem connectedSumNeckRightHomotopyEquiv_apply
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (hright : Continuous rightBoundary) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (l : L) :
    connectedSumNeckRightHomotopyEquiv leftBoundary rightBoundary hright glue l =
      connectedSumNeckRightCoverInclusion leftBoundary rightBoundary glue l := by
  apply Subtype.ext
  rfl


theorem pathConnectedSpace_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : X ≃ₕ Y) : PathConnectedSpace Y := by
  constructor
  · exact ⟨e (Classical.choice (inferInstance : Nonempty X))⟩
  · intro y₀ y₁
    obtain ⟨H⟩ := e.right_inv
    have h₀ : Joined y₀ (e (e.symm y₀)) := ⟨(H.evalAt y₀).symm⟩
    have hmid : Joined (e (e.symm y₀)) (e (e.symm y₁)) :=
      (PathConnectedSpace.joined (e.symm y₀) (e.symm y₁)).map e.continuous
    have h₁ : Joined (e (e.symm y₁)) y₁ := ⟨H.evalAt y₁⟩
    exact h₀.trans (hmid.trans h₁)


theorem pathConnectedSpace_connectedSumNeckLeft
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [PathConnectedSpace K]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    PathConnectedSpace ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
  pathConnectedSpace_of_homotopyEquiv
    (connectedSumNeckLeftHomotopyEquiv leftBoundary hleft rightBoundary glue)


theorem pathConnectedSpace_connectedSumNeckRight
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [PathConnectedSpace L]
    (leftBoundary : CellBoundary 3 → K) (rightBoundary : CellBoundary 3 → L)
    (hright : Continuous rightBoundary) (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :
    PathConnectedSpace ↑(connectedSumNeckRight leftBoundary rightBoundary glue) :=
  pathConnectedSpace_of_homotopyEquiv
    (connectedSumNeckRightHomotopyEquiv leftBoundary rightBoundary hright glue)

end DifferentialGeometry.Topology.ThreeManifold
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckFundamentalGroup.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContinuousMap unitInterval

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.CellAttachment
open DifferentialGeometry.Topology.VanKampen


noncomputable def connectedSumNeckLeftConnectorTime (t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) / 2, by
    constructor
    · linarith [t.2.2]
    · linarith [t.2.1]⟩

theorem continuous_connectedSumNeckLeftConnectorTime :
    Continuous connectedSumNeckLeftConnectorTime := by
  apply Continuous.subtype_mk
  fun_prop

@[simp]
theorem connectedSumNeckLeftConnectorTime_zero :
    connectedSumNeckLeftConnectorTime 0 = ⟨1 / 2, by constructor <;> norm_num⟩ := by
  apply Subtype.ext
  norm_num [connectedSumNeckLeftConnectorTime]

@[simp]
theorem connectedSumNeckLeftConnectorTime_one :
    connectedSumNeckLeftConnectorTime 1 = 0 := by
  apply Subtype.ext
  norm_num [connectedSumNeckLeftConnectorTime]


noncomputable def connectedSumNeckRightConnectorTime (t : unitInterval) : unitInterval :=
  ⟨(1 + (t : ℝ)) / 2, by
    constructor
    · linarith [t.2.1]
    · linarith [t.2.2]⟩

theorem continuous_connectedSumNeckRightConnectorTime :
    Continuous connectedSumNeckRightConnectorTime := by
  apply Continuous.subtype_mk
  fun_prop

@[simp]
theorem connectedSumNeckRightConnectorTime_zero :
    connectedSumNeckRightConnectorTime 0 = ⟨1 / 2, by constructor <;> norm_num⟩ := by
  apply Subtype.ext
  norm_num [connectedSumNeckRightConnectorTime]

@[simp]
theorem connectedSumNeckRightConnectorTime_one :
    connectedSumNeckRightConnectorTime 1 = 1 := by
  apply Subtype.ext
  norm_num [connectedSumNeckRightConnectorTime]


noncomputable def connectedSumNeckLeftConnector
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (glue : CellBoundary 3 ≃ₜ CellBoundary 3)
    (b : CellBoundary 3) :
    Path
      (leftBasepoint (connectedSumNeckLeft leftBoundary rightBoundary glue)
        (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
        (connectedSumNeckMidpoint_mem_inter leftBoundary rightBoundary glue b).1)
      (connectedSumNeckLeftHomotopyEquiv
        leftBoundary hleft rightBoundary glue (leftBoundary b)) where
  toFun t := ⟨adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
      (b, connectedSumNeckLeftConnectorTime t), by
        change ((connectedSumNeckLeftConnectorTime t : unitInterval) : ℝ) < 2 / 3
        dsimp [connectedSumNeckLeftConnectorTime]
        linarith [t.2.1]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp
        (continuous_const.prodMk continuous_connectedSumNeckLeftConnectorTime)
  source' := by
    apply Subtype.ext
    change adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (b, connectedSumNeckLeftConnectorTime 0) =
      connectedSumNeckMidpoint leftBoundary rightBoundary glue b
    rw [connectedSumNeckLeftConnectorTime_zero]
    rfl
  target' := by
    apply Subtype.ext
    change adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (b, connectedSumNeckLeftConnectorTime 1) =
      connectedSumNeckLeftInclusion leftBoundary rightBoundary glue (leftBoundary b)
    rw [connectedSumNeckLeftConnectorTime_one]
    exact (connectedSumNeckLeftInclusion_boundary
      leftBoundary rightBoundary glue b).symm


noncomputable def connectedSumNeckRightConnector
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (leftBoundary : CellBoundary 3 → K)
    (rightBoundary : CellBoundary 3 → L) (hright : Continuous rightBoundary)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    Path
      (rightBasepoint (connectedSumNeckRight leftBoundary rightBoundary glue)
        (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
        (connectedSumNeckMidpoint_mem_inter leftBoundary rightBoundary glue b).2)
      (connectedSumNeckRightHomotopyEquiv
        leftBoundary rightBoundary hright glue (rightBoundary (glue b))) where
  toFun t := ⟨adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
      (b, connectedSumNeckRightConnectorTime t), by
        change 1 / 3 < ((connectedSumNeckRightConnectorTime t : unitInterval) : ℝ)
        dsimp [connectedSumNeckRightConnectorTime]
        linarith [t.2.1]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_adjunctionCell connectedSumNeckBoundaryInclusion
      (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)).comp
        (continuous_const.prodMk continuous_connectedSumNeckRightConnectorTime)
  source' := by
    apply Subtype.ext
    change adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (b, connectedSumNeckRightConnectorTime 0) =
      connectedSumNeckMidpoint leftBoundary rightBoundary glue b
    rw [connectedSumNeckRightConnectorTime_zero]
    rfl
  target' := by
    apply Subtype.ext
    rw [connectedSumNeckRightHomotopyEquiv_apply]
    change adjunctionCell connectedSumNeckBoundaryInclusion
        (connectedSumNeckAttachingMap leftBoundary rightBoundary glue)
          (b, connectedSumNeckRightConnectorTime 1) =
      connectedSumNeckRightInclusion leftBoundary rightBoundary glue (rightBoundary (glue b))
    rw [connectedSumNeckRightConnectorTime_one]
    exact (connectedSumNeckRightInclusion_boundary
      leftBoundary rightBoundary glue b).symm



noncomputable def fundamentalGroupEquivConnectedSumNeck
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [PathConnectedSpace K] [PathConnectedSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (hright : Continuous rightBoundary)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    fundamentalGroupSourceFreeProduct
        (leftBoundary b) (rightBoundary (glue b)) ≃*
      FundamentalGroup (ConnectedSumNeck leftBoundary rightBoundary glue)
        (connectedSumNeckMidpoint leftBoundary rightBoundary glue b) := by
  let _ : PathConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckLeft
      leftBoundary hleft rightBoundary glue
  let _ : PathConnectedSpace
      ↑(connectedSumNeckRight leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckRight
      leftBoundary rightBoundary hright glue
  let _ : SimplyConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
    simplyConnectedSpace_connectedSumNeck_inter
      leftBoundary rightBoundary glue
  exact fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors
    (connectedSumNeckLeft leftBoundary rightBoundary glue)
    (connectedSumNeckRight leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckLeft leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckRight leftBoundary rightBoundary glue)
    (connectedSumNeckLeft_union_right leftBoundary rightBoundary glue)
    (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
    (connectedSumNeckMidpoint_mem_inter leftBoundary rightBoundary glue b)
    (leftBoundary b) (rightBoundary (glue b))
    (connectedSumNeckLeftHomotopyEquiv
      leftBoundary hleft rightBoundary glue)
    (connectedSumNeckLeftConnector
      leftBoundary hleft rightBoundary glue b)
    (connectedSumNeckRightHomotopyEquiv
      leftBoundary rightBoundary hright glue)
    (connectedSumNeckRightConnector
      leftBoundary rightBoundary hright glue b)

theorem fundamentalGroupEquivConnectedSumNeck_comp_left
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [PathConnectedSpace K] [PathConnectedSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (hright : Continuous rightBoundary)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    (↑(fundamentalGroupEquivConnectedSumNeck
      leftBoundary hleft rightBoundary hright glue b) :
        fundamentalGroupSourceFreeProduct
            (leftBoundary b) (rightBoundary (glue b)) →*
          FundamentalGroup (ConnectedSumNeck leftBoundary rightBoundary glue)
            (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)).comp
      (Monoid.CoprodI.of
        (M := fundamentalGroupSourceFactor
          (leftBoundary b) (rightBoundary (glue b))) (i := false)) =
      (fundamentalGroupLeftToAmbient
          (connectedSumNeckLeft leftBoundary rightBoundary glue)
          (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
          (connectedSumNeckMidpoint_mem_inter
            leftBoundary rightBoundary glue b).1).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint
          (connectedSumNeckLeftConnector
            leftBoundary hleft rightBoundary glue b)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq
            (connectedSumNeckLeftHomotopyEquiv
              leftBoundary hleft rightBoundary glue).toFun rfl)) := by
  let _ : PathConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckLeft
      leftBoundary hleft rightBoundary glue
  let _ : PathConnectedSpace
      ↑(connectedSumNeckRight leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckRight
      leftBoundary rightBoundary hright glue
  let _ : SimplyConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
    simplyConnectedSpace_connectedSumNeck_inter
      leftBoundary rightBoundary glue
  exact fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_left
    (connectedSumNeckLeft leftBoundary rightBoundary glue)
    (connectedSumNeckRight leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckLeft leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckRight leftBoundary rightBoundary glue)
    (connectedSumNeckLeft_union_right leftBoundary rightBoundary glue)
    (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
    (connectedSumNeckMidpoint_mem_inter leftBoundary rightBoundary glue b)
    (leftBoundary b) (rightBoundary (glue b))
    (connectedSumNeckLeftHomotopyEquiv
      leftBoundary hleft rightBoundary glue)
    (connectedSumNeckLeftConnector
      leftBoundary hleft rightBoundary glue b)
    (connectedSumNeckRightHomotopyEquiv
      leftBoundary rightBoundary hright glue)
    (connectedSumNeckRightConnector
      leftBoundary rightBoundary hright glue b)

theorem fundamentalGroupEquivConnectedSumNeck_comp_right
    {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [PathConnectedSpace K] [PathConnectedSpace L]
    (leftBoundary : CellBoundary 3 → K) (hleft : Continuous leftBoundary)
    (rightBoundary : CellBoundary 3 → L) (hright : Continuous rightBoundary)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    (↑(fundamentalGroupEquivConnectedSumNeck
      leftBoundary hleft rightBoundary hright glue b) :
        fundamentalGroupSourceFreeProduct
            (leftBoundary b) (rightBoundary (glue b)) →*
          FundamentalGroup (ConnectedSumNeck leftBoundary rightBoundary glue)
            (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)).comp
      (Monoid.CoprodI.of
        (M := fundamentalGroupSourceFactor
          (leftBoundary b) (rightBoundary (glue b))) (i := true)) =
      (fundamentalGroupRightToAmbient
          (connectedSumNeckRight leftBoundary rightBoundary glue)
          (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
          (connectedSumNeckMidpoint_mem_inter
            leftBoundary rightBoundary glue b).2).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint
          (connectedSumNeckRightConnector
            leftBoundary rightBoundary hright glue b)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq
            (connectedSumNeckRightHomotopyEquiv
              leftBoundary rightBoundary hright glue).toFun rfl)) := by
  let _ : PathConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckLeft
      leftBoundary hleft rightBoundary glue
  let _ : PathConnectedSpace
      ↑(connectedSumNeckRight leftBoundary rightBoundary glue) :=
    pathConnectedSpace_connectedSumNeckRight
      leftBoundary rightBoundary hright glue
  let _ : SimplyConnectedSpace
      ↑(connectedSumNeckLeft leftBoundary rightBoundary glue ∩
        connectedSumNeckRight leftBoundary rightBoundary glue) :=
    simplyConnectedSpace_connectedSumNeck_inter
      leftBoundary rightBoundary glue
  exact fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors_comp_right
    (connectedSumNeckLeft leftBoundary rightBoundary glue)
    (connectedSumNeckRight leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckLeft leftBoundary rightBoundary glue)
    (isOpen_connectedSumNeckRight leftBoundary rightBoundary glue)
    (connectedSumNeckLeft_union_right leftBoundary rightBoundary glue)
    (connectedSumNeckMidpoint leftBoundary rightBoundary glue b)
    (connectedSumNeckMidpoint_mem_inter leftBoundary rightBoundary glue b)
    (leftBoundary b) (rightBoundary (glue b))
    (connectedSumNeckLeftHomotopyEquiv
      leftBoundary hleft rightBoundary glue)
    (connectedSumNeckLeftConnector
      leftBoundary hleft rightBoundary glue b)
    (connectedSumNeckRightHomotopyEquiv
      leftBoundary rightBoundary hright glue)
    (connectedSumNeckRightConnector
      leftBoundary rightBoundary hright glue b)

end DifferentialGeometry.Topology.ThreeManifold
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectedSumNeckFundamentalGroup.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/ConnectedSum.lean ======
section


set_option autoImplicit false

open Set Topology
open scoped ContinuousMap Manifold ContDiff

noncomputable section

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen


structure SmoothEmbeddedClosedThreeCellWithCollar
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where

  toFun : ClosedCell 3 → M

  injective_toFun : Function.Injective toFun

  continuous_toFun : Continuous toFun

  isSmoothEmbedding_interior : Manifold.IsSmoothEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    (embeddedCellInteriorMap toFun)

  twoSidedCollar : TwoSidedCellCollar toFun


abbrev SmoothEmbeddedClosedThreeCellWithCollar.complement
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) :=
  embeddedCellComplement B.toFun


def SmoothEmbeddedClosedThreeCellWithCollar.boundaryMap
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) :
    CellBoundary 3 → B.complement :=
  embeddedCellBoundaryMap B.toFun B.injective_toFun

theorem SmoothEmbeddedClosedThreeCellWithCollar.continuous_boundaryMap
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) :
    Continuous B.boundaryMap :=
  continuous_embeddedCellBoundaryMap B.toFun B.injective_toFun B.continuous_toFun


abbrev connectedSumLeftGluingPoint
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M) (b : CellBoundary 3) :
    BM.complement :=
  BM.boundaryMap b


abbrev connectedSumRightGluingPoint
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    BN.complement :=
  BN.boundaryMap (glue b)


abbrev EmbeddedCellConnectedSum
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) :=
  ConnectedSumNeck BM.boundaryMap BN.boundaryMap glue


noncomputable def SmoothEmbeddedClosedThreeCellWithCollar.fundamentalGroupComplementEquiv
    {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (B : SmoothEmbeddedClosedThreeCellWithCollar M) (x : B.complement) :
    FundamentalGroup B.complement x ≃* FundamentalGroup M (x : M) :=
  fundamentalGroupEmbeddedCellComplementEquivOfSmoothEmbeddingOfCollar
    B.toFun B.injective_toFun B.continuous_toFun B.isSmoothEmbedding_interior
      B.twoSidedCollar x

noncomputable def connectedSumAmbientToComplementFactorEquiv
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    ∀ i,
      fundamentalGroupSourceFactor
          (connectedSumLeftGluingPoint BM b : M)
          (connectedSumRightGluingPoint BN glue b : N) i ≃*
        fundamentalGroupSourceFactor
          (connectedSumLeftGluingPoint BM b)
          (connectedSumRightGluingPoint BN glue b) i
  | false => (BM.fundamentalGroupComplementEquiv
      (connectedSumLeftGluingPoint BM b)).symm
  | true => (BN.fundamentalGroupComplementEquiv
      (connectedSumRightGluingPoint BN glue b)).symm

noncomputable def connectedSumAmbientToComplementFreeProductEquiv
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    fundamentalGroupSourceFreeProduct
        (connectedSumLeftGluingPoint BM b : M)
        (connectedSumRightGluingPoint BN glue b : N) ≃*
      fundamentalGroupSourceFreeProduct
        (connectedSumLeftGluingPoint BM b)
        (connectedSumRightGluingPoint BN glue b) :=
  DifferentialGeometry.Algebra.Group.coprodIMulEquiv
    (fundamentalGroupSourceFactor
      (connectedSumLeftGluingPoint BM b : M)
      (connectedSumRightGluingPoint BN glue b : N))
    (fundamentalGroupSourceFactor
      (connectedSumLeftGluingPoint BM b)
      (connectedSumRightGluingPoint BN glue b))
    (connectedSumAmbientToComplementFactorEquiv BM BN glue b)

noncomputable def fundamentalGroupEquivConnectedSum
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    fundamentalGroupSourceFreeProduct
        (connectedSumLeftGluingPoint BM b : M)
        (connectedSumRightGluingPoint BN glue b : N) ≃*
      FundamentalGroup (EmbeddedCellConnectedSum BM BN glue)
        (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b) := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  exact (connectedSumAmbientToComplementFreeProductEquiv BM BN glue b).trans
    (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)

noncomputable def connectedSumLeftFactorHom
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    FundamentalGroup M (connectedSumLeftGluingPoint BM b : M) →*
      FundamentalGroup (EmbeddedCellConnectedSum BM BN glue)
        (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b) := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  exact ((fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (BM.boundaryMap b)
            (BN.boundaryMap (glue b))) (i := false))).comp
      (BM.fundamentalGroupComplementEquiv
        (connectedSumLeftGluingPoint BM b)).symm.toMonoidHom

noncomputable def connectedSumRightFactorHom
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    FundamentalGroup N (connectedSumRightGluingPoint BN glue b : N) →*
      FundamentalGroup (EmbeddedCellConnectedSum BM BN glue)
        (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b) := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  exact ((fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (BM.boundaryMap b)
            (BN.boundaryMap (glue b))) (i := true))).comp
      (BN.fundamentalGroupComplementEquiv
        (connectedSumRightGluingPoint BN glue b)).symm.toMonoidHom

theorem connectedSumLeftFactorHom_eq_inverseBallDeletion_then_inclusion
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    connectedSumLeftFactorHom BM BN glue b =
      ((fundamentalGroupLeftToAmbient
          (connectedSumNeckLeft BM.boundaryMap BN.boundaryMap glue)
          (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b)
          (connectedSumNeckMidpoint_mem_inter
            BM.boundaryMap BN.boundaryMap glue b).1).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint
          (connectedSumNeckLeftConnector BM.boundaryMap BM.continuous_boundaryMap
            BN.boundaryMap glue b)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq
            (connectedSumNeckLeftHomotopyEquiv
              BM.boundaryMap BM.continuous_boundaryMap BN.boundaryMap glue).toFun rfl))).comp
        (BM.fundamentalGroupComplementEquiv
          (connectedSumLeftGluingPoint BM b)).symm.toMonoidHom := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  ext1 g
  change (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
        (Monoid.CoprodI.of (i := false)
          ((BM.fundamentalGroupComplementEquiv
            (connectedSumLeftGluingPoint BM b)).symm g)) = _
  convert DFunLike.congr_fun
    (fundamentalGroupEquivConnectedSumNeck_comp_left
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
      ((BM.fundamentalGroupComplementEquiv
        (connectedSumLeftGluingPoint BM b)).symm g) using 1; rfl

theorem connectedSumRightFactorHom_eq_inverseBallDeletion_then_inclusion
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    connectedSumRightFactorHom BM BN glue b =
      ((fundamentalGroupRightToAmbient
          (connectedSumNeckRight BM.boundaryMap BN.boundaryMap glue)
          (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b)
          (connectedSumNeckMidpoint_mem_inter
            BM.boundaryMap BN.boundaryMap glue b).2).hom.comp
        ((DifferentialGeometry.Topology.fundamentalGroupChangeBasepoint
          (connectedSumNeckRightConnector BM.boundaryMap BN.boundaryMap
            BN.continuous_boundaryMap glue b)).toMonoidHom.comp
          (FundamentalGroup.mapOfEq
            (connectedSumNeckRightHomotopyEquiv
              BM.boundaryMap BN.boundaryMap BN.continuous_boundaryMap glue).toFun rfl))).comp
        (BN.fundamentalGroupComplementEquiv
          (connectedSumRightGluingPoint BN glue b)).symm.toMonoidHom := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  ext1 g
  change (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
        (Monoid.CoprodI.of (i := true)
          ((BN.fundamentalGroupComplementEquiv
            (connectedSumRightGluingPoint BN glue b)).symm g)) = _
  convert DFunLike.congr_fun
    (fundamentalGroupEquivConnectedSumNeck_comp_right
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
      ((BN.fundamentalGroupComplementEquiv
        (connectedSumRightGluingPoint BN glue b)).symm g) using 1; rfl

theorem fundamentalGroupEquiv_connectedSum_comp_left
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    (fundamentalGroupEquivConnectedSum BM BN glue b).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (connectedSumLeftGluingPoint BM b : M)
            (connectedSumRightGluingPoint BN glue b : N)) (i := false)) =
      connectedSumLeftFactorHom BM BN glue b := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  ext1 g
  change (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
    ((connectedSumAmbientToComplementFreeProductEquiv BM BN glue b)
      (Monoid.CoprodI.of (i := false) g)) =
    (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
      (Monoid.CoprodI.of
        (M := fundamentalGroupSourceFactor
          (connectedSumLeftGluingPoint BM b)
          (connectedSumRightGluingPoint BN glue b)) (i := false)
        ((BM.fundamentalGroupComplementEquiv
          (connectedSumLeftGluingPoint BM b)).symm g))
  congr 1

theorem fundamentalGroupEquiv_connectedSum_comp_right
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3) :
    (fundamentalGroupEquivConnectedSum BM BN glue b).toMonoidHom.comp
        (Monoid.CoprodI.of
          (M := fundamentalGroupSourceFactor
            (connectedSumLeftGluingPoint BM b : M)
            (connectedSumRightGluingPoint BN glue b : N)) (i := true)) =
      connectedSumRightFactorHom BM BN glue b := by
  let _ : PathConnectedSpace BM.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BM.toFun BM.injective_toFun BM.continuous_toFun BM.isSmoothEmbedding_interior
        BM.twoSidedCollar
  let _ : PathConnectedSpace BN.complement :=
    pathConnectedSpace_embeddedCellComplement_of_smoothEmbedding_of_twoSidedCellCollar
      BN.toFun BN.injective_toFun BN.continuous_toFun BN.isSmoothEmbedding_interior
        BN.twoSidedCollar
  ext1 g
  change (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
    ((connectedSumAmbientToComplementFreeProductEquiv BM BN glue b)
      (Monoid.CoprodI.of (i := true) g)) =
    (fundamentalGroupEquivConnectedSumNeck
      BM.boundaryMap BM.continuous_boundaryMap
      BN.boundaryMap BN.continuous_boundaryMap glue b)
      (Monoid.CoprodI.of
        (M := fundamentalGroupSourceFactor
          (connectedSumLeftGluingPoint BM b)
          (connectedSumRightGluingPoint BN glue b)) (i := true)
        ((BN.fundamentalGroupComplementEquiv
          (connectedSumRightGluingPoint BN glue b)).symm g))
  congr 1



noncomputable def connectedSumLeftTransportedFactorHom
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {m : M} (β : Path (connectedSumLeftGluingPoint BM b : M) m) :
    FundamentalGroup M m →*
      FundamentalGroup (EmbeddedCellConnectedSum BM BN glue)
        (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b) :=
  DifferentialGeometry.Topology.transportedFundamentalGroupHom
    (connectedSumLeftFactorHom BM BN glue b) β


theorem connectedSumLeftTransportedFactorHom_apply
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {m : M} (β : Path (connectedSumLeftGluingPoint BM b : M) m)
    (g : FundamentalGroup M m) :
    connectedSumLeftTransportedFactorHom BM BN glue b β g =
      connectedSumLeftFactorHom BM BN glue b
        (CategoryTheory.End.of ((Path.Homotopic.Quotient.trans ⟦β⟧ g.asHom).trans
          (Path.Homotopic.Quotient.symm ⟦β⟧))) := by
  rfl

theorem connectedSumLeftTransportedFactorHom_connector
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {m : M} (β β' : Path (connectedSumLeftGluingPoint BM b : M) m) :
    connectedSumLeftTransportedFactorHom BM BN glue b β' =
      (MulAut.conj
        (connectedSumLeftFactorHom BM BN glue b
          (DifferentialGeometry.Topology.connectorLoop β β'))⁻¹).toMonoidHom.comp
        (connectedSumLeftTransportedFactorHom BM BN glue b β) :=
  DifferentialGeometry.Topology.transportedFundamentalGroupHom_connector
    (connectedSumLeftFactorHom BM BN glue b) β β'

noncomputable def connectedSumRightTransportedFactorHom
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {n : N} (β : Path (connectedSumRightGluingPoint BN glue b : N) n) :
    FundamentalGroup N n →*
      FundamentalGroup (EmbeddedCellConnectedSum BM BN glue)
        (connectedSumNeckMidpoint BM.boundaryMap BN.boundaryMap glue b) :=
  DifferentialGeometry.Topology.transportedFundamentalGroupHom
    (connectedSumRightFactorHom BM BN glue b) β


theorem connectedSumRightTransportedFactorHom_apply
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {n : N} (β : Path (connectedSumRightGluingPoint BN glue b : N) n)
    (g : FundamentalGroup N n) :
    connectedSumRightTransportedFactorHom BM BN glue b β g =
      connectedSumRightFactorHom BM BN glue b
        (CategoryTheory.End.of ((Path.Homotopic.Quotient.trans ⟦β⟧ g.asHom).trans
          (Path.Homotopic.Quotient.symm ⟦β⟧))) := by
  rfl

theorem connectedSumRightTransportedFactorHom_connector
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (BM : SmoothEmbeddedClosedThreeCellWithCollar M)
    (BN : SmoothEmbeddedClosedThreeCellWithCollar N)
    (glue : CellBoundary 3 ≃ₜ CellBoundary 3) (b : CellBoundary 3)
    {n : N} (β β' : Path (connectedSumRightGluingPoint BN glue b : N) n) :
    connectedSumRightTransportedFactorHom BM BN glue b β' =
      (MulAut.conj
        (connectedSumRightFactorHom BM BN glue b
          (DifferentialGeometry.Topology.connectorLoop β β'))⁻¹).toMonoidHom.comp
        (connectedSumRightTransportedFactorHom BM BN glue b β) :=
  DifferentialGeometry.Topology.transportedFundamentalGroupHom_connector
    (connectedSumRightFactorHom BM BN glue b) β β'

end DifferentialGeometry.Topology.ThreeManifold
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/ConnectedSum.lean ======
