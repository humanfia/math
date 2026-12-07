-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/LowerCaps.lean.
-- Adapted from o108/x0322, LowerCaps.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.CapSlide

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__matchSplitRims (Cap)
open scoped unitInterval

noncomputable section

namespace GraphSlide

private def zoom (f : R3 ≃ₜ R3) (t : ℝ) (x : R3) := x + t • (f (t⁻¹ • x) - t⁻¹ • x)

private theorem zoom_eq (f : R3 ≃ₜ R3) {t : ℝ} (ht : t ≠ 0) (x : R3) :
    zoom f t x = t • f (t⁻¹ • x) := by simp [zoom,smul_sub,smul_smul,ht]

private theorem zoom_continuous (f : R3 ≃ₜ R3) {U : Set R3} (hs : Supported f U) :
    Continuous (uncurry (zoom f)) := by
  obtain ⟨K,ck,_,fix⟩ := hs
  obtain ⟨M,hm⟩ := (ck.image (continuous_norm.comp (f.continuous.sub continuous_id))).bddAbove
  have bd (x : R3) : ‖f x - x‖ ≤ max M 0 := by
    by_cases hx : x ∈ K
    · exact (hm (mem_image_of_mem _ hx)).trans (le_max_left ..)
    · simp [fix hx]
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  by_cases ht : t = 0
  · subst t
    let e (p : ℝ × R3) := p.1 • (f (p.1⁻¹ • p.2) - p.1⁻¹ • p.2)
    have bc : Continuous (fun p : ℝ × R3 => |p.1| * max M 0) := continuous_fst.abs.mul continuous_const
    have tend : Tendsto e (𝓝 (0,x)) (𝓝 0) := squeeze_zero_norm
      (show ∀ p : ℝ × R3, ‖e p‖ ≤ |p.1| * max M 0 from fun p => by
        dsimp [e]; rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (bd _) (abs_nonneg _))
      (by simpa using (bc.continuousAt (x := ((0:ℝ),x))).tendsto)
    change Tendsto (fun p : ℝ × R3 => p.2 + e p) _ (𝓝 (zoom f 0 x))
    simpa [zoom] using (continuous_snd.continuousAt.tendsto.add tend)
  · have h : ContinuousAt (fun p : ℝ × R3 => p.1⁻¹ • p.2) (t,x) :=
      (continuousAt_fst.inv₀ ht).smul continuousAt_snd
    exact continuousAt_snd.add (continuousAt_fst.smul ((f.continuous.continuousAt.comp h).sub h))

/-- Realize a compactly supported endpoint homeomorphism by dilation from the identity. -/
theorem Supported.isotopy {F : R3 ≃ₜ R3} {U : Set R3} (hf : Supported F U) :
    ∃ H : TopAmbientIsotopy, H.H 1 = F := by
  have inv (f : R3 ≃ₜ R3) (t : ℝ) (x : R3) : zoom f.symm t (zoom f t x) = x := by
    by_cases ht : t = 0
    · simp [ht,zoom]
    · simp [zoom_eq _ ht,smul_smul,ht]
  exact ⟨⟨zoom F,zoom F.symm,zoom_continuous F hf,zoom_continuous F.symm hf.symm,
    inv F,inv F.symm,funext fun _ => by simp [zoom]⟩,funext fun _ => by simp [zoom]⟩

end GraphSlide

/-- A single ambient isotopy turns the whole lower resolution into the
boundaries of a pairwise disjoint family of smooth disks. -/
theorem lower_caps {d} (B : Presentation d) (hb : 0 < B.bands) :
    ∃ (H : TopAmbientIsotopy) (C : Fin B.disks → Cap),
      (Pairwise fun i j => Disjoint (C i).disk (C j).disk) ∧
      ∀ i, H.H 1 '' range (lowerLoop B i) = (C i).boundary := by
  classical
  let A (i : Fin B.disks) := B.spatial '' diskSet B i
  let V (i : Fin B.disks) := {x | ∀ j : {j // j ≠ i}, infDist x (A i) < infDist x (A j)}
  have op (i) : IsOpen (V i) := by
    dsimp only [V]; rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have nonempty (i) : (A i).Nonempty := ⟨_,mem_image_of_mem _ (mem_range_self (⟨0,by norm_num [disk2]⟩ : ↥disk2))⟩
  have closed (i) : IsClosed (A i) := by
    let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Lib.SliceHandle.disk2_compact
    exact ((isCompact_range (B.disk i).continuous).image B.smooth.continuous).isClosed
  have disA : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,he⟩
    exact h (congrArg Prod.fst (B.embeddedDisks (a₁ := (i,s)) (a₂ := (j,t)) he.symm))
  have inV (i) : A i ⊆ V i := by
    intro x hx j
    rw [infDist_zero_of_mem hx]
    exact ((closed j).notMem_iff_infDist_pos (nonempty j)).mp
      (disjoint_left.mp (disA j.property.symm) hx)
  have disV : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j h
    exact disjoint_left.mpr (fun x hx hy => (hx ⟨j,h.symm⟩).not_gt (hy ⟨i,h⟩))
  choose C F cap supported moved using fun i => cap_of_lower_disk B hb i (op i) (inV i)
  let L (i : Fin B.disks) := range (lowerLoop B i)
  have low (i) : L i = B.spatial '' frontier (diskSet B i) := by
    change range (B.spatial ∘ diskBoundaryParam B i) = _
    rw [range_comp,range_diskBoundaryParam]
  have inc (i) : L i ⊆ V i := (low i) ▸ (image_mono (diskSet_closed B i).frontier_subset).trans (inV i)
  let cfg (s : Finset (Fin B.disks)) (i : Fin B.disks) := if i ∈ s then (C i).boundary else L i
  have in_cfg (s i) : cfg s i ⊆ V i := by
    by_cases h : i ∈ s
    · simpa [cfg,h] using (C i).boundary_sub.trans (cap i)
    · simpa [cfg,h] using inc i
  have all (s : Finset (Fin B.disks)) : ∃ G : R3 ≃ₜ R3, GraphSlide.Supported G univ ∧
      ∀ i, G '' L i = cfg s i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl _,⟨∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩,by simp [cfg]⟩
    | @insert j s hj ih =>
      obtain ⟨G,supp,hG⟩ := ih
      obtain ⟨K,ck,sub,fix⟩ := supported j
      refine ⟨G.trans (F j),supp.trans ⟨K,ck,subset_univ _,fix⟩,fun i => ?_⟩
      calc
        (G.trans (F j)) '' L i = F j '' (G '' L i) := (image_image (F j) G (L i)).symm
        _ = _ := by
          rw [hG]
          by_cases h : i = j
          · subst i; simpa [cfg,hj,low] using moved j
          · have fixed : EqOn (F j) id (cfg s i) := fun x hx =>
              fix (fun hK => disjoint_left.mp (disV h) (in_cfg s i hx) (sub hK))
            simpa [cfg,h] using fixed.image_eq
  obtain ⟨G,hG,eq⟩ := all Finset.univ
  obtain ⟨H,ep⟩ := hG.isotopy
  exact ⟨H,C,fun i j h => (disV h).mono (cap i) (cap j),fun i => by simpa [ep,cfg] using eq i⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
