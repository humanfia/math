import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O073.ExteriorCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O073.RadialModels
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O073.SquareFlattening
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O073.SubspaceCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneInvariance

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.instT2SpaceEuclideanHalfSpaceOfNatNat_submission, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:13-14, lib 73afa41051ce.
scoped instance instT2SpaceEuclideanHalfSpaceOfNatNat_submission : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {p : EuclideanSpace ℝ (Fin 2) // 0 ≤ p 0})

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_disk_halfPlane_model, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:16-46, lib 73afa41051ce.
/-- An ambient homeomorphism flattens the closed disk and its boundary near
any prescribed point. No smoothness of a disk parametrization is needed. -/
theorem exists_disk_halfPlane_model (z : ℂ) :
    ∃ (h : ℂ ≃ₜ ℝ × ℝ) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, (‖w‖ ≤ 1 ↔ 0 ≤ (h w).1) ∧ (‖w‖ = 1 ↔ (h w).1 = 0) := by
  obtain ⟨e, he⟩ := exists_normPreserving_homeomorph Complex.equivRealProdCLM
  let f := positiveQuadrantFrame (e z)
  let g := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
  let h := ((e.trans f).trans (squareFlatten 1)).trans g
  let U : Set ℂ := {w | -1 < (f (e w)).1 ∧ -1 < (f (e w)).2}
  have hfn (w : ℂ) : ‖f (e w)‖ = ‖w‖ := by
    rw [positiveQuadrantFrame_norm, he]
  have hformula (w : ℂ) : (h w).1 = -(max (f (e w)).1 (f (e w)).2 - 1) := rfl
  refine ⟨h, U, ?_, ?_, ?_⟩
  · change IsOpen ({w : ℂ | (-1 : ℝ) < (f (e w)).1} ∩ {w : ℂ | (-1 : ℝ) < (f (e w)).2})
    exact (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (-1 : ℝ))) (f.continuous.comp e.continuous).fst).inter
      (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (-1 : ℝ))) (f.continuous.comp e.continuous).snd)
  · change -1 < positiveCoordinate (e z).1 (e z).1 ∧
      -1 < positiveCoordinate (e z).2 (e z).2
    rw [positiveCoordinate_apply, positiveCoordinate_apply]
    constructor <;> linarith [abs_nonneg (e z).1, abs_nonneg (e z).2]
  · intro w hw
    constructor
    · have hm := squareFlatten_nonpos_iff 1 (f (e w)) hw.1 hw.2
      rw [hfn] at hm
      change ‖w‖ ≤ 1 ↔ 0 ≤ -((squareFlatten 1) (f (e w))).1
      simpa only [neg_nonneg] using hm
    · rw [hformula, ← hfn]
      have h₁ : -1 < (f (e w)).1 := hw.1
      have h₂ : -1 < (f (e w)).2 := hw.2
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg, max_def]
      split_ifs <;> constructor <;> intro hh <;> linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_disk_halfSpace_chart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:48-78, lib 73afa41051ce.
/-- Open source charts in the half-plane, carrying exactly the unit circle to
its edge. -/
theorem exists_disk_halfSpace_chart (z : Disk) :
    ∃ (V : Set Disk) (s : V → EuclideanHalfSpace 2),
      IsOpen V ∧ z ∈ V ∧ IsOpenEmbedding s ∧
        ∀ w : V, (s w).1 0 = 0 ↔ ‖(w.1 : ℂ)‖ = 1 := by
  obtain ⟨h, U, hU, hzU, hmem⟩ := exists_disk_halfPlane_model (z : ℂ)
  let V : Set Disk := (Subtype.val : Disk → ℂ) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  let s₀ : V → PairHalfSpace := fun w =>
    ⟨h (w.1 : ℂ), (hmem _ w.2).1.mp (by simpa only [Metric.mem_closedBall, dist_zero_right] using w.1.property)⟩
  have hs₀ : IsEmbedding s₀ := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact h.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hrange : range s₀ = (Subtype.val : PairHalfSpace → ℝ × ℝ) ⁻¹' (h '' U) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨w, hw, hwy⟩
      have hwD : w ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hmem w hw).1.mpr (hwy.symm ▸ y.property)
      exact ⟨⟨⟨w, hwD⟩, hw⟩, Subtype.ext hwy⟩
  have ho₀ : IsOpenEmbedding s₀ := ⟨hs₀, by
    rw [hrange]
    exact (h.isOpenMap U hU).preimage continuous_subtype_val⟩
  refine ⟨V, pairHalfSpaceHomeomorph ∘ s₀, hV, hzU,
    pairHalfSpaceHomeomorph.isOpenEmbedding.comp ho₀, ?_⟩
  intro w
  exact (hmem _ w.2).2.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isOpenMap_of_halfSpace_model, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:80-107, lib 73afa41051ce.
/-- A continuous injective map into a half-plane is open when its source
already has an open half-plane embedding with the same boundary points. -/
theorem isOpenMap_of_halfSpace_model {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {s g : X → EuclideanHalfSpace 2}
    (hs : IsOpenEmbedding s) (hg : Continuous g) (hi : Function.Injective g)
    (hbd : ∀ x, (g x).1 0 = 0 ↔ (s x).1 0 = 0) : IsOpenMap g := by
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset hW hx
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let sK : K → EuclideanHalfSpace 2 := fun v => s v
  let gK : K → EuclideanHalfSpace 2 := fun v => g v
  have hsK : IsEmbedding sK := hs.isEmbedding.comp IsEmbedding.subtypeVal
  have hgK : IsEmbedding gK :=
    ((hg.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding
  have hxold : sK ⟨x, interior_subset hxK⟩ ∈ interior (range sK) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((hs.isOpenMap _ isOpen_interior).mem_nhds
      (show s x ∈ s '' interior K from ⟨x, hxK, rfl⟩))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, interior_subset hv⟩, rfl⟩
  have hxnew :=
    _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.mem_interior_range_halfSpace_of_isEmbedding_of_boundary
      hsK hgK (fun v => hbd v) hxold
  apply Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hxnew)
  rintro _ ⟨v, rfl⟩
  exact ⟨v, hKW v.property, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isOpenEmbedding_disk_halfSpace, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:109-144, lib 73afa41051ce.
/-- An injective continuous map on an open part of the disk, faithful to the
boundary stratum, is an open embedding in the half-plane. -/
theorem isOpenEmbedding_disk_halfSpace {U : Set Disk} (hU : IsOpen U)
    {g : U → EuclideanHalfSpace 2} (hg : Continuous g) (hi : Function.Injective g)
    (hbd : ∀ x : U, (g x).1 0 = 0 ↔ ‖(x.1 : ℂ)‖ = 1) : IsOpenEmbedding g := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg hi
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, s, hV, hxV, hs, hsb⟩ := exists_disk_halfSpace_chart x.1
  let N : Set Disk := V ∩ (Subtype.val '' W)
  have hN : IsOpen N := hV.inter (hU.isOpenEmbedding_subtypeVal.isOpenMap W hW)
  have hNU : N ⊆ U := by
    rintro _ ⟨_, y, _, rfl⟩
    exact y.property
  have hNV : N ⊆ V := inter_subset_left
  let sN : N → EuclideanHalfSpace 2 := s ∘ Set.inclusion hNV
  let gN : N → EuclideanHalfSpace 2 := g ∘ Set.inclusion hNU
  have hsN : IsOpenEmbedding sN := hs.comp
    (isOpenEmbedding_subspace_inclusion V N hN hNV)
  have hgN : Continuous gN := hg.comp (continuous_inclusion hNU)
  have hiN : Function.Injective gN := hi.comp (Set.inclusion_injective hNU)
  have hbN (y : N) : (gN y).1 0 = 0 ↔ (sN y).1 0 = 0 :=
    (hbd (Set.inclusion hNU y)).trans (hsb (Set.inclusion hNV y)).symm
  letI : LocallyCompactSpace N := hN.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hopen : IsOpen (range gN) := by
    simpa only [image_univ] using
      isOpenMap_of_halfSpace_model hsN hgN hiN hbN _ isOpen_univ
  have hxN : x.1 ∈ N := ⟨hxV, x, hx, rfl⟩
  have hxin : g x ∈ range gN := ⟨⟨x.1, hxN⟩, rfl⟩
  apply Filter.mem_of_superset (hopen.mem_nhds hxin)
  rintro _ ⟨y, rfl⟩
  obtain ⟨v, hv, hval⟩ := y.property.2
  refine ⟨v, hv, ?_⟩
  apply congrArg g
  exact Subtype.ext hval

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.positiveComplex, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:146-148, lib 73afa41051ce.
/-- A global coordinate map from the complex plane to the open half-plane. -/
def positiveComplex (w : ℂ) : EuclideanHalfSpace 2 :=
  pairHalfSpaceHomeomorph ⟨(Real.exp w.re, w.im), (Real.exp_pos _).le⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.continuous_positiveComplex, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:150-152, lib 73afa41051ce.
lemma continuous_positiveComplex : Continuous positiveComplex := by
  exact pairHalfSpaceHomeomorph.continuous.comp
    ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im |>.subtype_mk _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.injective_positiveComplex, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:154-159, lib 73afa41051ce.
lemma injective_positiveComplex : Function.Injective positiveComplex := by
  intro z w h
  have hp := congrArg Subtype.val (pairHalfSpaceHomeomorph.injective h)
  apply Complex.ext
  · exact Real.exp_injective (congrArg Prod.fst hp)
  · exact congrArg Prod.snd hp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.positiveComplex_coord_ne, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:161-162, lib 73afa41051ce.
lemma positiveComplex_coord_ne (w : ℂ) : (positiveComplex w).1 0 ≠ 0 :=
  (Real.exp_pos w.re).ne'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isOpenEmbedding_disk_plane, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/DiskCharts.lean:164-183, lib 73afa41051ce.
/-- Interior source patches have the usual planar open-mapping property. -/
theorem isOpenEmbedding_disk_plane {U : Set Disk} (hU : IsOpen U)
    (hUi : ∀ x ∈ U, ‖(x : ℂ)‖ < 1) {g : U → ℂ}
    (hg : Continuous g) (hi : Function.Injective g) : IsOpenEmbedding g := by
  let t : U → EuclideanHalfSpace 2 := positiveComplex ∘ g
  have ht : IsOpenEmbedding t := isOpenEmbedding_disk_halfSpace hU
    (continuous_positiveComplex.comp hg) (injective_positiveComplex.comp hi) (fun x => by
      have hx := (hUi x x.property).ne
      exact iff_of_false (positiveComplex_coord_ne (g x)) hx)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hg hi
  intro W hW
  have heq : g '' W = positiveComplex ⁻¹' (t '' W) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, injective_positiveComplex he⟩
  rw [heq]
  exact (ht.isOpenMap W hW).preimage continuous_positiveComplex

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
