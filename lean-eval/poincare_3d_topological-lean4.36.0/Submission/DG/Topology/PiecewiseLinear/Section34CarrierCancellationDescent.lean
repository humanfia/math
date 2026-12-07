-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34InnerSheetSupport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskContactControl.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingForeignSupport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarryingTraceDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCarrierRims.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierDiskFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostCarrierCancellation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierCancellationDescent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34ContactSupport
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeRims
import Submission.DG.Topology.PiecewiseLinear.Section34TargetDiskCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34DiskTraceDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingGenerators
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialGenerator
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorDiskRemoval
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingDiskComponents
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorInnermostDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InnerSheetSupport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_inner_sheet_support
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {D : Set M₂} (hD : IsCompact D) (hDT : D ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e)) :
    ∃ O : Set M₂, IsOpen O ∧ IsCompact (closure O) ∧ D ⊆ O ∧
      closure O ⊆ interior (Tp e) ∩ G (ends e).2 '' interior (Sn e) ∧
      closure O ⊆ interior (Sp e) ∩ interior (Q (ends e).1) ∩ interior (Q (ends e).2) ∧
      Disjoint (closure O) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint (closure O) (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      ∀ d, d ≠ e → ((ends e).2 = (ends d).1 ∨ (ends e).2 = (ends d).2) →
        Disjoint (closure O) (G (ends e).2 '' Sn d) := by
  have hTp := section34_inner_tube_isCompact hprep hpack e
  have hTS := section34_inner_tube_subset_interior_outer hprep hpack e
  have hArim := section34_first_rims_subset_inner_frontier hprep hpack e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hSnCc, hSnDis, -, -, -, hBbSn, -⟩ :=
    hprep
  obtain ⟨hG, hQ, hcross, -, -, -, -, -, hBrim, -⟩ := hpack
  let b := (ends e).2
  have hSn : interior (Sn e) ⊆ Cc b :=
    interior_subset.trans (hSnCc e b (Or.inr rfl))
  have hGB : IsOpen (G b '' interior (Sn e)) :=
    isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) isOpen_interior
      ((hG b).continuousOn.mono hSn) ((hG b).injOn.mono hSn)
  have hQa : G b '' interior (Sn e) ⊆ interior (Q (ends e).1) :=
    interior_maximal ((image_mono interior_subset).trans (hcross e).1) hGB
  have hQb : G b '' interior (Sn e) ⊆ interior (Q b) :=
    interior_maximal ((image_mono hSn).trans (hQ b)) hGB
  let V := interior (Tp e) ∩ G b '' interior (Sn e)
  have hV : IsOpen V := isOpen_interior.inter hGB
  have hDV : D ⊆ V := fun x hx =>
    ⟨(hDT hx).2, image_mono (hBbSn e).1 (hDT hx).1⟩
  obtain ⟨O, hO, hDO, hOV⟩ := hD.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hDV)
  refine ⟨O, hO, hTp.of_isClosed_subset isClosed_closure
    (fun x hx => interior_subset (hOV hx).1), hDO, hOV, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hTS (interior_subset (hOV hx).1), hQa (hOV hx).2⟩, hQb (hOV hx).2⟩
  · exact disjoint_left.mpr fun x hx hxA => (hArim hxA).2 (hOV hx).1
  · exact disjoint_left.mpr fun x hx hxB =>
      disjoint_left.mp (hBrim e).2 hxB (interior_subset (hOV hx).1)
  · intro d hd hdb
    apply disjoint_left.mpr
    rintro x hx ⟨y, hy, hyx⟩
    obtain ⟨z, hz, hzx⟩ := (hOV hx).2
    have hyz := (hG b).injOn (hSnCc d b hdb hy) (hSn hz) (hyx.trans hzx.symm)
    exact disjoint_left.mp (hSnDis e d hd.symm) (hyz ▸ interior_subset hz) hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InnerSheetSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskContactControl.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.inter_frontier_eq_cap {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {C D F T : Set M}
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCT : C ⊆ T) (hDT : D ⊆ interior T) :
    C ∩ frontier T = F ∩ frontier T := by
  apply Subset.antisymm
  · intro x hx
    have hxC : x ∈ frontier C := ⟨subset_closure hx.1, fun hi => hx.2.2 (interior_mono hCT hi)⟩
    rw [← hC.boundary_eq_frontier] at hxC
    rcases hxC with hxD | hxF
    · exact (hx.2.2 (hDT hxD)).elim
    · exact ⟨hxF, hx.2⟩
  · exact inter_subset_inter_left _ (subset_union_right.trans hC.boundary_subset)

theorem IsPLCellOn.inter_subset_interior_of_boundary_inter_subset {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {C D F B T : Set M}
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCT : C ⊆ T) (hDT : D ⊆ interior T)
    (hFB : F ∩ B ⊆ interior T) : C ∩ B ⊆ interior T := by
  intro x hx
  by_contra hi
  have hxC : x ∈ frontier C := ⟨subset_closure hx.1, fun h => hi (interior_mono hCT h)⟩
  rw [← hC.boundary_eq_frontier] at hxC
  rcases hxC with hxD | hxF
  · exact hi (hDT hxD)
  · exact hi (hFB ⟨hxF, hx.2⟩)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_filling_with_interior_second_contact
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i))
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e))
    (htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i) :
    ∃ F C : Set M₂, IsPLCellOn 2 F (Pg e i) ∧ F ⊆ G (ends e).1 '' Aa e ∧
      IsPLCellOn 3 C (D ∪ F) ∧ C ⊆ Tp e ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ C = F ∧
      closure (frontier C \ G (ends e).1 '' CpBd (ends e).1) = D ∧
      (C ⊆ G (ends e).1 '' Cp (ends e).1 ∨ C ∩ G (ends e).1 '' Cp (ends e).1 = F) ∧
      C ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) := by
  obtain ⟨F, C, hF, hFA, hC, hCT, hmeet, hcap, hside⟩ :=
    exists_section34_filling_with_exact_first_trace hprep hpack e hi hD
      (hDT.trans (inter_subset_inter_right _ interior_subset)) htrace
  obtain ⟨-, -, -, -, -, -, hcross, -⟩ := hpack
  have hFB : F ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) := by
    intro x hx
    exact (hcross e ⟨(hmeet.superset hx.1).1, hx.2⟩).2
  exact ⟨F, C, hF, hFA, hC, hCT, hmeet, hcap, hside,
    hC.inter_frontier_eq_cap hCT (hDT.trans inter_subset_right),
    hC.inter_subset_interior_of_boundary_inter_subset hCT (hDT.trans inter_subset_right) hFB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskContactControl.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingForeignSupport.lean ======
section


open Set Topology

theorem IsClosed.subset_of_frontier_subset_of_disjoint_frontier
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {C A : Set X}
    (hC : IsClosed C) (hfront : frontier C ⊆ A)
    (hdis : Disjoint C (frontier A)) (hA : A.Nonempty) : C ⊆ A := by
  have hclopen : IsClopen (C \ A) := by
    apply isClopen_iff_frontier_eq_empty.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : x ∈ frontier (C ∩ Aᶜ) := hx
    rcases frontier_inter_subset C Aᶜ hx' with hx | hx
    · have hxA := hfront hx.1
      have hxnot : x ∉ interior A := by
        simpa only [closure_compl, mem_compl_iff] using hx.2
      exact disjoint_left.mp hdis (hC.frontier_subset hx.1) ⟨subset_closure hxA, hxnot⟩
    · exact disjoint_left.mp hdis (hC.closure_eq ▸ hx.1)
        (frontier_compl A ▸ hx.2)
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact sdiff_eq_empty.mp hempty
  · obtain ⟨x, hx⟩ := hA
    exact False.elim ((show x ∈ C \ A from huniv.symm ▸ mem_univ x).2 hx)

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.inter_subset_annulus_of_frontier_inter_subset
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B A A₀ A₁ C : Set M}
    (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hC : IsClosed C) (hfront : frontier C ∩ B ⊆ A)
    (hends : Disjoint C (A₀ ∪ A₁)) : C ∩ B ⊆ A := by
  obtain ⟨hchart⟩ := hS.nonempty_chartedSpace_boundary
  let _ := hchart
  let _ := hS.boundary_simplyConnectedSpace
  let A' := (Subtype.val : B → M) ⁻¹' A
  let C' := (Subtype.val : B → M) ⁻¹' C
  have hsub : C' ⊆ A' := by
    apply (hC.preimage continuous_subtype_val).subset_of_frontier_subset_of_disjoint_frontier
    · intro x hx
      exact hfront ⟨continuous_subtype_val.frontier_preimage_subset C hx, x.property⟩
    · exact disjoint_left.mpr fun x hx hxfront => disjoint_left.mp hends hx
        ((hA.preimage_subtype hAB).frontier_subset hxfront)
    · obtain ⟨x, hx⟩ := hA.isConnected.nonempty
      exact ⟨⟨x, hAB hx⟩, hx⟩
  exact fun x hx => hsub (show (⟨x, hx.2⟩ : B) ∈ C' from hx.1)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_disk_filling_second_contact_subset_annulus
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {C D F : Set M₂}
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCT : C ⊆ Tp e)
    (hDB : D ⊆ G (ends e).2 '' Bb e) (hFA : F ⊆ G (ends e).1 '' Aa e) :
    C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ G (ends e).2 '' Bb e := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, hcross, -, hBrim, -, hGp, -⟩ := id hpack
  have hann := (section34_piercing_annuli hprep hpack e).2
  apply ((hCp _).image (hGp _)).inter_subset_annulus_of_frontier_inter_subset hann
    (image_mono (hBb e).1) hC.isCompact.isClosed
  · rw [← hC.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxB⟩
    · exact hDB hxD
    · exact image_mono sdiff_subset (hcross e
        ⟨image_mono ((hAa e).1 ▸ inter_subset_left) (hFA hxF), hxB⟩).1.2
  · rw [← image_union]
    exact (hBrim e).2.symm.mono_left hCT

theorem exists_section34_disk_filling_second_contact_support
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {C D F : Set M₂}
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCT : C ⊆ Tp e)
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e))
    (hFA : F ⊆ G (ends e).1 '' Aa e) :
    ∃ O : Set M₂, IsOpen O ∧ IsCompact (closure O) ∧
      C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ O ∧
      closure O ⊆ interior (Tp e) ∩ G (ends e).2 '' interior (Sn e) ∧
      closure O ⊆ interior (Sp e) ∩ interior (Q (ends e).1) ∩ interior (Q (ends e).2) ∧
      Disjoint (closure O) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint (closure O) (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      ∀ d, d ≠ e → ((ends e).2 = (ends d).1 ∨ (ends e).2 = (ends d).2) →
        Disjoint (closure O) (G (ends e).2 '' Sn d) := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, hcross, -, -, -, hGp, -⟩ := id hpack
  have hBclosed : IsClosed (G (ends e).2 '' CpBd (ends e).2) := by
    rw [((hCp _).image (hGp _)).boundary_eq_frontier]
    exact isClosed_frontier
  have hcontact := section34_disk_filling_second_contact_subset_annulus hprep hpack e hC hCT
    (hDT.trans inter_subset_left) hFA
  have hinner : C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) :=
    hC.inter_subset_interior_of_boundary_inter_subset hCT (hDT.trans inter_subset_right)
      (fun x hx => (hcross e
        ⟨image_mono ((hAa e).1 ▸ inter_subset_left) (hFA hx.1), hx.2⟩).2)
  exact exists_section34_inner_sheet_support hprep hpack e (hC.isCompact.inter_right hBclosed)
    (subset_inter hcontact hinner)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingForeignSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarryingTraceDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_strict_trace_subfamily_retaining_carrier {M ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {S B D T : Set M} {J : ι → Set M} (hS : IsPLCellOn 3 S B)
    (hT : IsTopologicalSolidTorus T) (i k : ι) (hD : IsPLCellOn 2 D (J i))
    (hDB : D ⊆ B) (hDT : D ⊆ T) (hJ : ∀ j, IsConnected (J j))
    (hJB : ∀ j, J j ⊆ B) (hclosed : ∀ j, IsClosed (J j))
    (hdis : Pairwise fun j l => Disjoint (J j) (J l))
    (hcarry : CarriesFundamentalGroupOnto (J k) T) :
    ∃ I : Set ι, k ∈ I ∧ Nat.card I < Nat.card ι ∧
      ((⋃ j, J j) \ D) = ⋃ j : I, J j.1 ∧
      (∀ j : I, Disjoint D (J j.1)) ∧ IsClosed ((⋃ j, J j) \ D) ∧
      ∀ j, CarriesFundamentalGroupOnto (J j) T → j ∈ I := by
  obtain ⟨I, hcard, htrace, hsep, hclose⟩ :=
    hS.exists_strict_trace_subfamily_after_disk i hD hDB hJ hJB hclosed hdis
  have hkeep (j : ι) (hj : CarriesFundamentalGroupOnto (J j) T) : j ∈ I := by
    have hnot : ¬ J j ⊆ D := fun hsub =>
      hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD hDT
        (hJ j).nonempty hsub hj
    obtain ⟨x, hxj, hxD⟩ := not_subset.mp hnot
    obtain ⟨l, hxl⟩ := mem_iUnion.mp
      (htrace.subset ⟨mem_iUnion.mpr ⟨j, hxj⟩, hxD⟩)
    have hlj : l.1 = j := by
      by_contra hne
      exact disjoint_left.mp (hdis hne) hxl hxj
    exact hlj ▸ l.2
  exact ⟨I, hkeep k hcarry, hcard, htrace, hsep, hclose, hkeep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarryingTraceDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCarrierRims.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsAnnulusOn.isPathConnected {M : Type*} [TopologicalSpace M]
    {A A₀ A₁ : Set M} (hA : IsAnnulusOn A A₀ A₁) : IsPathConnected A := by
  obtain ⟨φ, -, -⟩ := hA
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
    norm_num
  let _ : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  let _ : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  let _ : PathConnectedSpace A := φ.surjective.pathConnectedSpace φ.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem IsAnnulusOn.carriesFundamentalGroupOnto_first_of_subset {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ J T : Set M}
    (hA : IsAnnulusOn A A₀ A₁) (hAT : A ⊆ T) (hJA : J ⊆ A) (hne : J.Nonempty)
    (hcarry : CarriesFundamentalGroupOnto J T) : CarriesFundamentalGroupOnto A₀ T := by
  have hcarryA := hcarry.mono_of_isPathConnected hne hJA hAT hA.isPathConnected
  have hcompact := hA.isCompact
  obtain ⟨φ, h₀, -⟩ := hA
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hcompact
  let f (p : A × ℝ) : M := φ ((φ.symm p.1).1,
    (projIcc 0 1 zero_le_one p.2) * (φ.symm p.1).2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfone (x : A) : f (x, 1) = x := by
    simp [f]
  have hone : (fun x => f (x, (1 : ℝ))) '' univ = A := by
    ext x
    constructor
    · rintro ⟨a, -, rfl⟩
      change f (a, 1) ∈ A
      rw [hfone]
      exact a.2
    · intro hx
      exact ⟨⟨x, hx⟩, mem_univ _, hfone _⟩
  have hzero : (fun x => f (x, (0 : ℝ))) '' univ = A₀ := by
    rw [h₀]
    ext x
    constructor
    · rintro ⟨a, -, rfl⟩
      refine ⟨φ ((φ.symm a).1, 0), ⟨((φ.symm a).1, 0), rfl, rfl⟩, ?_⟩
      simp [f]
    · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨φ p, mem_univ _, ?_⟩
      have hp' : p.2 = 0 := Subtype.ext hp
      have heq : (p.1, (0 : Icc (0 : ℝ) 1)) = p := Prod.ext rfl hp'.symm
      simpa [f] using congrArg (fun q => (φ q : M)) heq
  rw [← hzero]
  apply carriesFundamentalGroupOnto_image_zero_of_image_one isCompact_univ hf.continuousOn
    (fun p _ => hAT (φ ((φ.symm p.1).1,
      (projIcc 0 1 zero_le_one p.2) * (φ.symm p.1).2)).2)
  · intro x _ y _ hxy
    exact Subtype.ext (by simpa only [hfone] using hxy)
  · rwa [hone]

theorem IsAnnulusOn.carriesFundamentalGroupOnto_ends_of_subset {M : Type*}
    [TopologicalSpace M] [T2Space M] {A A₀ A₁ J T : Set M}
    (hA : IsAnnulusOn A A₀ A₁) (hAT : A ⊆ T) (hJA : J ⊆ A) (hne : J.Nonempty)
    (hcarry : CarriesFundamentalGroupOnto J T) :
    CarriesFundamentalGroupOnto A₀ T ∧ CarriesFundamentalGroupOnto A₁ T :=
  ⟨hA.carriesFundamentalGroupOnto_first_of_subset hAT hJA hne hcarry,
    hA.symm.carriesFundamentalGroupOnto_first_of_subset hAT hJA hne hcarry⟩

theorem IsTopologicalSolidTorus.disjoint_cell_of_carrier_boundary_avoidance {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {T C Cb J : Set M} (hT : IsTopologicalSolidTorus T) (hC : IsPLCellOn 3 C Cb)
    (hCT : C ⊆ T) (hJ : IsPreconnected J) (hne : J.Nonempty)
    (hcarry : CarriesFundamentalGroupOnto J T) (hdis : Disjoint Cb J) : Disjoint C J := by
  have hnot : ¬ J ⊆ C := fun hsub =>
    hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hC hCT hne hsub hcarry
  obtain ⟨x, hxJ, hxC⟩ := not_subset.mp hnot
  have havoid : Disjoint J (frontier Cᶜ) := by
    rw [frontier_compl, ← hC.boundary_eq_frontier]
    exact hdis.symm
  have hsub := IsPreconnected.subset_of_disjoint_frontier hJ ⟨x, hxJ, hxC⟩ havoid
  exact disjoint_left.mpr fun _ hxC hxJ => hsub hxJ hxC

theorem IsAnnulusOn.disjoint_ends_of_cell_in_solid_torus {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A A₀ A₁ J T C Cb : Set M} (hA : IsAnnulusOn A A₀ A₁)
    (hAT : A ⊆ T) (hJA : J ⊆ A) (hne : J.Nonempty)
    (hcarry : CarriesFundamentalGroupOnto J T) (hT : IsTopologicalSolidTorus T)
    (hC : IsPLCellOn 3 C Cb) (hCT : C ⊆ T) (hdis : Disjoint Cb (A₀ ∪ A₁)) :
    Disjoint C (A₀ ∪ A₁) := by
  obtain ⟨h₀, h₁⟩ := hA.carriesFundamentalGroupOnto_ends_of_subset hAT hJA hne hcarry
  apply disjoint_union_right.mpr
  exact ⟨hT.disjoint_cell_of_carrier_boundary_avoidance hC hCT hA.isPreconnected_ends.1
      hA.ends_nonempty.1 h₀ (hdis.mono_right subset_union_left),
    hT.disjoint_cell_of_carrier_boundary_avoidance hC hCT hA.isPreconnected_ends.2
      hA.ends_nonempty.2 h₁ (hdis.mono_right subset_union_right)⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_second_rims_carry_outer_tube
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    CarriesFundamentalGroupOnto (G (ends e).2 '' Bb₀ e) (Sp e) ∧
      CarriesFundamentalGroupOnto (G (ends e).2 '' Bb₁ e) (Sp e) := by
  obtain ⟨k, hk, hcarry, -⟩ := exists_section34_piercing_circle_carrying_generators hprep hpack e
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, -, -, -, -, hBbS, -, -, -, -, -, -, -, -, hPg, -⟩ := hpack
  obtain ⟨P, hP⟩ := (hPg e k hk).1
  have hne : (Pg e k).Nonempty := P.piece.bijOn.image_eq ▸ hP.nonempty.image P.piece.map
  have hJB : Pg e k ⊆ G (ends e).2 '' Bb e :=
    fun _ hx => image_mono sdiff_subset ((hPg e k hk).2 hx).2
  exact hann.carriesFundamentalGroupOnto_ends_of_subset
    ((hBbS e).1.trans interior_subset) hJB hne hcarry

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCarrierRims.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierDiskFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_annular_disk_of_disk_in_solid_torus {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ D J T : Set M} (hS : IsPLCellOn 3 S B)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) (hAT : A ⊆ T)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) (hT : IsTopologicalSolidTorus T)
    (hcarry : CarriesFundamentalGroupOnto A₀ T) (hD : IsPLCellOn 2 D J) (hDT : D ⊆ T) :
    ∃ F : Set M, IsPLCellOn 2 F J ∧ F ⊆ A := by
  rcases hS.exists_disk_in_annulus_or_separating_ends hA hAB hJ hJA hends with h | h
  · exact h
  · obtain ⟨D₀, D₁, hcover, hmeet, hD₀, -, h₀, h₁⟩ := h
    have hD₁ : Disjoint D₀ A₁ := by
      refine disjoint_left.mpr fun x hxD hx₁ => ?_
      exact disjoint_left.mp hends (hmeet.subset ⟨hxD, h₁ hx₁⟩) (Or.inr hx₁)
    have hgen := hS.carriesFundamentalGroupOnto_boundary_of_annulus_end hD₀ hA hAB
      (hcover ▸ subset_union_left) hJA h₀ (hends.mono_right subset_union_left).symm
      hD₁ hAT hcarry
    have hne : J.Nonempty := by
      obtain ⟨P, hP⟩ := hJ
      exact P.piece.bijOn.image_eq ▸ hP.nonempty.image P.piece.map
    exact (hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD hDT hne
      hD.boundary_subset hgen).elim

theorem IsPLHomeomorphInto.exists_interior_filling_of_annular_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKP : K.space ⊆ P)
    (hT : IsTopologicalSolidTorus K.space) {S B A A₀ A₁ D J : Set M}
    (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hAT : A ⊆ interior (u '' K.space)) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJA : J ⊆ A) (hends : Disjoint J (A₀ ∪ A₁))
    (hcarry : CarriesFundamentalGroupOnto A₀ (u '' K.space))
    (hD : IsPLCellOn 2 D J) (hDT : D ⊆ interior (u '' K.space)) (htrace : D ∩ B = J) :
    ∃ F C : Set M, IsPLCellOn 2 F J ∧ F ⊆ A ∧ IsPLCellOn 3 C (D ∪ F) ∧
      C ⊆ interior (u '' K.space) ∧ D ∩ F = J := by
  have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hKP)
    (hu.injOn.mono hKP)
  obtain ⟨F, hF, hFA⟩ := hS.exists_annular_disk_of_disk_in_solid_torus hA hAB
    (hAT.trans interior_subset) hJ hJA hends hT' hcarry hD (hDT.trans interior_subset)
  have hDF : D ∩ F = J := by
    apply Subset.antisymm
    · exact fun x hx => htrace.subset ⟨hx.1, hAB (hFA hx.2)⟩
    · exact subset_inter hD.boundary_subset hF.boundary_subset
  obtain ⟨C, hC, hCT⟩ := hu.exists_filling_of_disk_pair_in_torus K hK hKP hT hD hF
    (hDT.trans interior_subset) ((hFA.trans hAT).trans interior_subset) hDF
  exact ⟨F, C, hF, hFA, hC,
    hC.subset_interior_of_boundary_subset hCT (union_subset hDT (hFA.trans hAT)), hDF⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierDiskFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostCarrierCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.disjoint_closure_sdiff_of_annular_contact {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ C : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hcontact : C ∩ B ⊆ A) (hends : Disjoint C (A₀ ∪ A₁)) :
    Disjoint C (closure (B \ A)) := by
  obtain ⟨hchart⟩ := hS.nonempty_chartedSpace_boundary
  let _ := hchart
  let A' := (Subtype.val : B → M) ⁻¹' A
  have hB : IsClosed B := hS.boundary_eq_frontier ▸ isClosed_frontier
  have himage : (Subtype.val : B → M) '' A'ᶜ = B \ A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hxB, hxA⟩
      exact ⟨⟨x, hxB⟩, hxA, rfl⟩
  have hfront := (hA.preimage_subtype hAB).frontier_eq_ends
  refine disjoint_left.mpr fun x hxC hx => ?_
  have hx' : x ∈ (Subtype.val : B → M) '' closure A'ᶜ := by
    rw [← hB.isClosedEmbedding_subtypeVal.closure_image_eq, himage]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have hyfront : y ∈ frontier A' := by
    refine ⟨subset_closure (hcontact ⟨hxC, y.2⟩), ?_⟩
    simpa only [closure_compl, mem_compl_iff] using hy
  exact disjoint_left.mp hends hxC (hfront.subset hyfront)

theorem IsPLHomeomorphInto.exists_innermost_disk_cancellation_retaining_carrier
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLP : L.space ⊆ P)
    (hT : IsTopologicalSolidTorus L.space)
    {A Ab B Bb Aa Aa₀ Aa₁ Ba Ba₀ Ba₁ : Set M} {J : ι → Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P) (hB : IsPLCellOn 3 B Bb)
    (hAa : IsAnnulusOn Aa Aa₀ Aa₁) (hAaB : Aa ⊆ Ab)
    (hAaT : Aa ⊆ interior (u '' L.space))
    (hBa : IsAnnulusOn Ba Ba₀ Ba₁) (hBaB : Ba ⊆ Bb)
    (hBaT : Ba ⊆ interior (u '' L.space))
    (hJ : ∀ j, IsPolyhedralSphere (n := 3) 1 (J j))
    (hJA : ∀ j, J j ⊆ Aa) (hJB : ∀ j, J j ⊆ Ba)
    (hendsA : ∀ j, Disjoint (J j) (Aa₀ ∪ Aa₁))
    (hendsB : ∀ j, Disjoint (J j) (Ba₀ ∪ Ba₁))
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) (htrace : Ab ∩ Bb = ⋃ j, J j)
    (k : ι) (hcarry : CarriesFundamentalGroupOnto (J k) (u '' L.space))
    (hdisk : ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (J i) ∧ D ⊆ Ba) :
    ∃ I : Set ι, k ∈ I ∧ Nat.card I < Nat.card ι ∧
      (∀ j, CarriesFundamentalGroupOnto (J j) (u '' L.space) → j ∈ I) ∧
      ∃ (C K : Set M) (ψ : M ≃ₜ M), IsCompact C ∧ C ⊆ interior (u '' L.space) ∧
        C ∩ Bb ⊆ Ba ∧ IsCompact K ∧ K ⊆ interior (u '' L.space) ∧ EqOn ψ id Kᶜ ∧
        IsPLOn 3 3 ψ (interior (u '' P)) ∧ Disjoint K (Aa₀ ∪ Aa₁) ∧
        Disjoint K (Ba₀ ∪ Ba₁) ∧ Disjoint K (closure (Bb \ Ba)) ∧
        (∀ j : I, Disjoint K (J j.1)) ∧
        (∀ j : I, ∀ x ∈ J j.1, ψ =ᶠ[𝓝 x] id) ∧ Ab ∩ ψ '' Bb = ⋃ j : I, J j.1 := by
  have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hLP)
    (hu.injOn.mono hLP)
  have hconn (j : ι) : IsConnected (J j) := by
    obtain ⟨Q, hQ⟩ := hJ j
    exact Q.piece.bijOn.image_eq ▸ hQ.isConnected.image _ Q.piece.continuousOn
  have hclosed (j : ι) : IsClosed (J j) := by
    obtain ⟨Q, -⟩ := hJ j
    exact Q.piece.isCompact.isClosed
  have hgen := hAa.carriesFundamentalGroupOnto_first_of_subset
    (hAaT.trans interior_subset) (hJA k) (hconn k).nonempty hcarry
  obtain ⟨i, D, hD, hDBa, -, hDj⟩ := hB.exists_innermost_boundary_disk_subset hBaB hJ
    (fun j => (hJB j).trans hBaB) hdis hdisk
  have hDtrace : D ∩ Ab = J i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hx.2, hBaB (hDBa hx.1)⟩)
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hDj j hji) hx.1 hxj).elim
    · exact subset_inter hD.boundary_subset ((hJA i).trans hAaB)
  obtain ⟨F, C, hF, hFA, hC, hCT, -⟩ := hu.exists_interior_filling_of_annular_disk
    L hL hLP hT hA hAa hAaB hAaT (hJ i) (hJA i) (hendsA i) hgen hD
    (hDBa.trans hBaT) hDtrace
  have hFAb := hFA.trans hAaB
  have hnot : ¬ J k ⊆ C := fun hsub =>
    hT'.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hC (hCT.trans interior_subset)
      (hconn k).nonempty hsub hcarry
  obtain ⟨z, hzJ, hzC⟩ := not_subset.mp hnot
  have hfrontA : frontier C ∩ Ab ⊆ F := by
    rw [← hC.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxA⟩
    · exact hF.boundary_subset (hDtrace.subset ⟨hxD, hxA⟩)
    · exact hxF
  have hmeet := hA.inter_eq_disk_of_frontier_inter_subset hF hFAb
    (subset_union_right.trans hC.boundary_subset) hfrontA ⟨z, hAaB (hJA k hzJ), hzC⟩
  have hFrim := hA.disjoint_annulus_ends_of_disk_subset hAa hAaB hF hFA (hendsA i)
  have hDrim := hB.disjoint_annulus_ends_of_disk_subset hBa hBaB hD hDBa (hendsB i)
  have hBrim : Disjoint (D ∪ F) (Ba₀ ∪ Ba₁) := by
    refine disjoint_left.mpr ?_
    rintro x (hxD | hxF) hxrim
    · exact disjoint_left.mp hDrim hxD hxrim
    · have hxB := hBaB ((union_subset hBa.first_subset hBa.second_subset) hxrim)
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hFAb hxF, hxB⟩)
      exact disjoint_left.mp (hendsB j) hxj hxrim
  have hCBends := hBa.disjoint_ends_of_cell_in_solid_torus (hBaT.trans interior_subset)
    (hJB k) (hconn k).nonempty hcarry hT' hC (hCT.trans interior_subset) hBrim
  have hfrontB : frontier C ∩ Bb ⊆ Ba := by
    rw [← hC.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxB⟩
    · exact hDBa hxD
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hFAb hxF, hxB⟩)
      exact hJB j hxj
  have hCB := hB.inter_subset_annulus_of_frontier_inter_subset hBa hBaB
    hC.isCompact.isClosed hfrontB hCBends
  have hCoutside := hB.disjoint_closure_sdiff_of_annular_contact hBa hBaB hCB hCBends
  obtain ⟨I, hkI, hcard, hsubtrace, -, hclose, hkeep⟩ :=
    hA.exists_strict_trace_subfamily_retaining_carrier hT' i k hF hFAb
      ((hFA.trans hAaT).trans interior_subset) hconn (fun j => (hJA j).trans hAaB)
      hclosed hdis hcarry
  have hR : (Ab \ C) ∩ Bb = (⋃ j, J j) \ F := by
    rw [← htrace, ← hmeet]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  let Ω := interior (u '' L.space) \
    (((Aa₀ ∪ Aa₁) ∪ (Ba₀ ∪ Ba₁)) ∪ closure (Bb \ Ba))
  have hΩ : IsOpen Ω := isOpen_interior.sdiff
    (((hAa.ends_isCompact.1.union hAa.ends_isCompact.2).union
      (hBa.ends_isCompact.1.union hBa.ends_isCompact.2)).isClosed.union isClosed_closure)
  have hCΩ : C ⊆ Ω := by
    intro x hx
    refine ⟨hCT hx, ?_⟩
    rintro ((hxa | hxb) | hxout)
    · have hxA := hAaB ((union_subset hAa.first_subset hAa.second_subset) hxa)
      exact disjoint_left.mp hFrim (hmeet.subset ⟨hxA, hx⟩) hxa
    · exact disjoint_left.mp hCBends hx hxb
    · exact disjoint_left.mp hCoutside hx hxout
  obtain ⟨K, ψ, hK, hKΩ, hfix, hψ, hKrest, hnear, hcancel⟩ :=
    hu.exists_relative_second_disk_cancellation hP hA hAP hB hC hD hF hmeet hDtrace
      (hDBa.trans hBaB) (hR ▸ hclose) hΩ hCΩ
      (sdiff_subset.trans (interior_mono (image_mono hLP)))
  rw [hR, hsubtrace] at hKrest hnear hcancel
  refine ⟨I, hkI, hcard, hkeep, C, K, ψ, hC.isCompact, hCT, hCB, hK,
    hKΩ.trans sdiff_subset, hfix, hψ, ?_, ?_, ?_, ?_, ?_, hcancel⟩
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inl (Or.inl hxR))
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inl (Or.inr hxR))
  · exact disjoint_left.mpr fun x hx hxR => (hKΩ hx).2 (Or.inr hxR)
  · exact fun j => hKrest.mono_right (subset_iUnion (fun l : I => J l.1) j)
  · exact fun j x hx => hnear x (mem_iUnion.mpr ⟨j, hx⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostCarrierCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierCancellationDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.image_of_supported_isPLOn {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {d : ℕ} {S B O K : Set M} (hS : IsPLCellOn d S B) (ψ : M ≃ₜ M)
    (hψ : IsPLOn 3 3 ψ O) (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (hfix : EqOn ψ id Kᶜ) : IsPLCellOn d (ψ '' S) (ψ '' B) := by
  obtain ⟨P, r, u, hr, hu, hS, hB⟩ := hS
  have hψu := hu.postcomp_of_supported_isPLOn (isPLCellOn_id_of_isPLBall hr) ψ hψ
    hO hK hKO hfix
  exact ⟨P, r, ψ ∘ u, hr, hψu, by rw [hS, image_comp], by rw [hB, image_comp]⟩

theorem IsPLHomeomorphInto.isPLOn_id_interior_image {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) : IsPLOn 3 3 (id : M → M) (interior (u '' P)) := by
  have hinv := hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn
  have hcomp := hu.isPLOn.comp_of_mapsTo hinv hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hid : IsPLOn 3 3 (id : M → M) (u '' P) := hcomp.congr fun x hx =>
    (hu.injOn.bijOn_image.invOn_invFunOn.2 hx).symm
  exact hid.mono_of_isOpen isOpen_interior interior_subset

theorem IsPLHomeomorphInto.exists_single_carrier_trace_of_annular_disks
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ι]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLP : L.space ⊆ P)
    (hT : IsTopologicalSolidTorus L.space)
    {A Ab B Bb Aa Aa₀ Aa₁ Ba Ba₀ Ba₁ : Set M} {J : ι → Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P) (hB : IsPLCellOn 3 B Bb)
    (hAa : IsAnnulusOn Aa Aa₀ Aa₁) (hAaB : Aa ⊆ Ab)
    (hAaT : Aa ⊆ interior (u '' L.space))
    (hBa : IsAnnulusOn Ba Ba₀ Ba₁) (hBaB : Ba ⊆ Bb)
    (hBaT : Ba ⊆ interior (u '' L.space))
    (hJ : ∀ j, IsPolyhedralSphere (n := 3) 1 (J j))
    (hJA : ∀ j, J j ⊆ Aa) (hJB : ∀ j, J j ⊆ Ba)
    (hendsA : ∀ j, Disjoint (J j) (Aa₀ ∪ Aa₁))
    (hendsB : ∀ j, Disjoint (J j) (Ba₀ ∪ Ba₁))
    (hdis : Pairwise fun j k => Disjoint (J j) (J k)) (htrace : Ab ∩ Bb = ⋃ j, J j)
    (k : ι) (hcarry : CarriesFundamentalGroupOnto (J k) (u '' L.space))
    (hdisk : ∀ j, j ≠ k → ∃ D : Set M, IsPLCellOn 2 D (J j) ∧ D ⊆ Aa) :
    ∃ (K : Set M) (ψ : M ≃ₜ M), IsCompact K ∧ K ⊆ interior (u '' L.space) ∧
      EqOn ψ id Kᶜ ∧ IsPLOn 3 3 ψ (interior (u '' P)) ∧
      Disjoint K (Aa₀ ∪ Aa₁) ∧ Disjoint K (Ba₀ ∪ Ba₁) ∧
      Disjoint K (closure (Bb \ Ba)) ∧ Disjoint K (J k) ∧ Ab ∩ ψ '' Bb = J k := by
  classical
  by_cases hall : ∀ j, j = k
  · refine ⟨∅, Homeomorph.refl M, isCompact_empty, empty_subset _, ?_,
      hu.isPLOn_id_interior_image, by simp, by simp, by simp, by simp, ?_⟩
    · exact fun _ _ => rfl
    · change Ab ∩ id '' Bb = J k
      rw [image_id, htrace]
      apply Subset.antisymm
      · intro x hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact hall j ▸ hj
      · exact subset_iUnion J k
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    obtain ⟨D, hD, hDA⟩ := hdisk j hj
    have hT' := hT.image_of_continuousOn_injOn (hu.continuousOn.mono hLP)
      (hu.injOn.mono hLP)
    have hkne : (J k).Nonempty := by
      obtain ⟨Q, hQ⟩ := hJ k
      exact Q.piece.bijOn.image_eq ▸ hQ.nonempty.image Q.piece.map
    have hBcarry := hBa.carriesFundamentalGroupOnto_first_of_subset
      (hBaT.trans interior_subset) (hJB k) hkne hcarry
    obtain ⟨D', hD', hDBa⟩ := hB.exists_annular_disk_of_disk_in_solid_torus hBa hBaB
      (hBaT.trans interior_subset) (hJ j) (hJB j) (hendsB j) hT' hBcarry hD
      ((hDA.trans hAaT).trans interior_subset)
    obtain ⟨I, hkI, hcard, -, C, K₁, ψ₁, -, -, -, hK₁, hK₁T, hfix₁, hψ₁,
      hArim₁, hBrim₁, hout₁, hkeep₁, -, htrace₁⟩ :=
      hu.exists_innermost_disk_cancellation_retaining_carrier hP L hL hLP hT
        hA hAP hB hAa hAaB hAaT hBa hBaB hBaT hJ hJA hJB hendsA hendsB hdis htrace
        k hcarry ⟨j, D', hD', hDBa⟩
    have hKP₁ := hK₁T.trans (interior_mono (image_mono hLP))
    have hB' := hB.image_of_supported_isPLOn ψ₁ hψ₁ isOpen_interior hK₁.isClosed hKP₁ hfix₁
    have hBa₀ : ψ₁ '' Ba₀ = Ba₀ := by
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hBrim₁ (Or.inl hx))).trans (image_id' _)
    have hBa₁ : ψ₁ '' Ba₁ = Ba₁ := by
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hBrim₁ (Or.inr hx))).trans (image_id' _)
    have hBa' := hBa.image_of_continuousOn_injOn ψ₁.continuous.continuousOn ψ₁.injective.injOn
    rw [hBa₀, hBa₁] at hBa'
    have himageT : ψ₁ '' interior (u '' L.space) = interior (u '' L.space) :=
      image_eq_of_homeomorph_eqOn_compl_of_subset ψ₁ hfix₁ hK₁T
    have hBaT' : ψ₁ '' Ba ⊆ interior (u '' L.space) := himageT ▸ image_mono hBaT
    have hJB' (j : I) : J j.1 ⊆ ψ₁ '' Ba := by
      intro x hx
      exact ⟨x, hJB j.1 hx, hfix₁ (disjoint_right.mp (hkeep₁ j) hx)⟩
    have hdis' : Pairwise fun j l : I => Disjoint (J j.1) (J l.1) :=
      fun j l hjl => hdis (fun heq => hjl (Subtype.ext heq))
    have hdisk' (j : I) (hjk : j ≠ ⟨k, hkI⟩) :
        ∃ D : Set M, IsPLCellOn 2 D (J j.1) ∧ D ⊆ Aa :=
      hdisk j.1 (fun heq => hjk (Subtype.ext heq))
    obtain ⟨K₂, ψ₂, hK₂, hK₂T, hfix₂, hψ₂, hArim₂, hBrim₂, hout₂, hkeep₂, htrace₂⟩ :=
      hu.exists_single_carrier_trace_of_annular_disks hP L hL hLP hT hA hAP hB'
        hAa hAaB hAaT hBa' (image_mono hBaB) hBaT'
        (fun j : I => hJ j.1) (fun j : I => hJA j.1) hJB'
        (fun j : I => hendsA j.1) (fun j : I => hendsB j.1) hdis' htrace₁
        ⟨k, hkI⟩ hcarry hdisk'
    have houtimage : ψ₁ '' Bb \ ψ₁ '' Ba = Bb \ Ba := by
      rw [← image_sdiff ψ₁.injective]
      exact (image_congr fun x hx => hfix₁
        (disjoint_right.mp hout₁ (subset_closure hx))).trans (image_id' _)
    rw [houtimage] at hout₂
    have himageP : ψ₁ '' interior (u '' P) = interior (u '' P) :=
      image_eq_of_homeomorph_eqOn_compl_of_subset ψ₁ hfix₁ hKP₁
    have hcomp : IsPLOn 3 3 (ψ₂ ∘ ψ₁) (interior (u '' P)) :=
      hψ₂.comp_of_mapsTo hψ₁ fun x hx => himageP.subset (mem_image_of_mem ψ₁ hx)
    refine ⟨K₁ ∪ K₂, ψ₁.trans ψ₂, hK₁.union hK₂, union_subset hK₁T hK₂T, ?_, hcomp,
      disjoint_union_left.mpr ⟨hArim₁, hArim₂⟩,
      disjoint_union_left.mpr ⟨hBrim₁, hBrim₂⟩,
      disjoint_union_left.mpr ⟨hout₁, hout₂⟩,
      disjoint_union_left.mpr ⟨hkeep₁ ⟨k, hkI⟩, hkeep₂⟩, ?_⟩
    · intro x hx
      change ψ₂ (ψ₁ x) = x
      calc
        ψ₂ (ψ₁ x) = ψ₂ x := congrArg ψ₂ (hfix₁ (fun hxK => hx (Or.inl hxK)))
        _ = x := hfix₂ (fun hxK => hx (Or.inr hxK))
    · change Ab ∩ (ψ₂ ∘ ψ₁) '' Bb = J k
      rw [image_comp]
      exact htrace₂
termination_by Nat.card ι

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierCancellationDescent.lean ======
