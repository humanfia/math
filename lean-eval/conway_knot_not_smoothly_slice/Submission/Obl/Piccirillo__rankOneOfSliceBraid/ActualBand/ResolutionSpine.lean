-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ResolutionSpine.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ResolutionFrontiers

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass
open Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open scoped Topology

variable {d : ℕ} (B : Presentation d)

noncomputable def spine : Set Plane := rim d ∪ ⋃ j, bandSet B j

def thinPiece (k : Fin B.disks ⊕ Fin B.bands) : Set Plane :=
  Sum.elim (fun i => frontier (diskSet B i)) (bandSet B) k

theorem thin_cover : (⋃ k, thinPiece B k) = spine B := by
  ext p
  constructor
  · intro h
    obtain ⟨i|j,hp⟩ := mem_iUnion.mp h
    · change p ∈ frontier (diskSet B i) at hp
      have H := (diskPart_frontier_at B ((diskSet_closed B i).frontier_subset hp)).mpr hp
      rw [← region_empty B,region_frontier] at H
      rcases H with h|h
      · exact Or.inl h.2
      · obtain ⟨j,_,hf⟩ := mem_iUnion₂.mp h
        have sub (s : Bool) : foot B j s ⊆ bandSet B j := by
          rintro _ ⟨t,ht,rfl⟩
          exact ⟨_,⟨by cases s <;> simp,ht⟩,rfl⟩
        exact Or.inr (mem_iUnion_of_mem j (union_subset (sub false) (sub true) hf))
    · exact Or.inr (mem_iUnion_of_mem j hp)
  · rintro (hp|h)
    · obtain ⟨k,t,rfl⟩ := exists_rimParameter hp
      have H := (rimParameter_mem k t).1
      obtain ⟨i|j,h⟩ := mem_iUnion.mp ((pieces_cover B).symm ▸ H)
      · refine mem_iUnion_of_mem (.inl i) (show _ ∈ frontier (diskSet B i) from ⟨subset_closure h,?_⟩)
        rw [← frontier_rim] at hp
        exact fun hi => hp.2 (interior_mono (show diskSet B i ⊆ domain d from
          (pieces_cover B) ▸ subset_iUnion (piece B) (.inl i)) hi)
      · exact mem_iUnion_of_mem (.inr j) h
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion_of_mem (.inr j) hj

private theorem meets_thin {i j : Fin B.disks ⊕ Fin B.bands} (ne : i ≠ j) :
    (piece B i ∩ piece B j).Nonempty → (thinPiece B i ∩ thinPiece B j).Nonempty := by
  rintro ⟨p,hi,hj⟩
  have joint {a b} (disk : p ∈ diskSet B a) (band : p ∈ bandSet B b) :
      p ∈ frontier (diskSet B a) := by
    obtain ⟨s,foot,_⟩ := joint_at_foot B band disk
    apply (diskPart_frontier_at B disk).mp
    rw [← region_empty B]
    exact foot_on_frontier B (S := ∅) (notMem_empty b) s foot
  cases i <;> cases j
  · exact (ne (congrArg Sum.inl (disk_eq_of_meet B hi hj))).elim
  · exact ⟨p,joint hi hj,hj⟩
  · exact ⟨p,hi,joint hj hi⟩
  · exact (ne (congrArg Sum.inr (band_eq_of_meet B hi hj))).elim

/-- The frontier of every zero-handle is a nonempty connected circle. -/
theorem disk_frontier_connected (i : Fin B.disks) : IsConnected (frontier (diskSet B i)) := by
  rw [disk_frontier]
  apply IsConnected.image _ _ (B.disk i).continuous.continuousOn
  let γ (t : ℝ) : disk2 := ⟨Lib.RibbonBoundary.unitCircle t, (rimParameter_mem (d := 0) none t).1.1⟩
  have hc : Continuous γ := (rimParameter_continuous (d := 0) none).subtype_mk _
  have eq : {u : disk2 | u.val ∈ circle1} = range γ := by
    ext u
    constructor
    · intro h
      obtain ⟨t,ht⟩ := Piccirillo__matchSplitRims.unitCircle_range.symm ▸ h
      exact ⟨t,Subtype.ext ht⟩
    · rintro ⟨t,rfl⟩
      exact Piccirillo__matchSplitRims.unitCircle_range ▸ mem_range_self t
  rw [eq]
  exact isConnected_range hc

/-- Attaching the strips to disk boundaries retains all the connections of
the parameter surface. This holds in particular for self-attached bands. -/
theorem spine_preconnected : IsPreconnected (spine B) := by
  rw [← thin_cover B]
  apply IsPreconnected.iUnion_of_reflTransGen
  · intro i
    cases i with
    | inl i =>
      change IsPreconnected (frontier (diskSet B i))
      exact (disk_frontier_connected B i).2
    | inr j => exact (isPreconnected_Icc.prod isPreconnected_Icc).image _ (B.bandSmooth j).continuous.continuousOn
  · intro i j
    let R (a b) := (thinPiece B a ∩ thinPiece B b).Nonempty
    let P (b) := Relation.ReflTransGen R i b
    have ext {a b} (ha : P a) {p : Plane} (h₁ : p ∈ piece B a) (h₂ : p ∈ piece B b) : P b := by
      rcases eq_or_ne a b with rfl|ne
      · exact ha
      · exact ha.tail (meets_thin B ne ⟨p,h₁,h₂⟩)
    have hit (k) : (piece B k).Nonempty := by
      cases k with
      | inl i => exact ⟨B.disk i ⟨0,by change (0:ℝ)^2+0^2 ≤ 1; norm_num⟩,mem_range_self _⟩
      | inr j => exact ⟨B.band j 0,0,by change (0:ℝ) ∈ Icc 0 1 ∧ (0:ℝ) ∈ Icc 0 1; simp,rfl⟩
    obtain ⟨x,hx⟩ := hit i
    obtain ⟨y,hy⟩ := hit j
    have eq := closed_cover_label (S := domain d)
      (by simpa using (Piccirillo__bandWordOfBraidedBoundary.Sheets.pathConnected_avoiding
        (d := d) Set.countable_empty (Set.empty_disjoint _)).isConnected.2)
      (piece B) (fun k => by cases k <;> first | apply diskSet_closed | apply bandSet_closed)
      (pieces_cover B).symm.le P
      (fun _ _ _ a _ b => propext ⟨fun h => ext h a b,fun h => ext h b a⟩)
      ((pieces_cover B) ▸ mem_iUnion_of_mem i hx) hx ((pieces_cover B) ▸ mem_iUnion_of_mem j hy) hy
    exact Eq.mp eq Relation.ReflTransGen.refl

/-- The spatial immersion embeds the whole spine. A zero-handle can be
pierced in its interior while its frontier still misses the other sheets. -/
theorem spatial_inj_spine : InjOn B.spatial (spine B) := by
  let strips := ⋃ j, bandSet B j
  have diskInj : InjOn B.spatial (diskPart d B.band) := by
    rw [← B.diskCover]
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    exact congrArg (fun u : Fin B.disks × disk2 => B.disk u.1 u.2) (B.embeddedDisks he)
  have stripInj : InjOn B.spatial strips := by
    rintro _ hx _ hy he
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hy
    exact congrArg (fun u : Fin B.bands × strip => B.band u.1 u.2)
      (@B.embeddedBands (i,⟨p,hp⟩) (j,⟨q,hq⟩) he)
  have cover : spine B ⊆ frontier (diskPart d B.band) ∪ strips := by
    rw [← thin_cover B, diskPart_frontier]
    rintro p h
    obtain ⟨i|j,h⟩ := mem_iUnion.mp h
    · exact Or.inl (mem_iUnion_of_mem i h)
    · exact Or.inr (mem_iUnion_of_mem j h)
  have mixed {x y} (hx : x ∈ strips) (hy : y ∈ frontier (diskPart d B.band))
      (eq : B.spatial x = B.spatial y) : x = y := by
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
    exact B.feet i p hp y hy eq
  have sub := (region_empty B ▸ region_closed B ∅).frontier_subset
  intro x hx y hy eq
  rcases cover hx with fx|sx <;> rcases cover hy with fy|sy
  · exact diskInj (sub fx) (sub fy) eq
  · exact (mixed sy fx eq.symm).symm
  · exact mixed sx fy eq
  · exact stripInj sx sy eq

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
