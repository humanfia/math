-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/LowerCircuits.lean.
-- Adapted from this LOT tree, o011 at 29ec25a, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/LowerCircuits.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.SpatialCircuits
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Equiv Equiv.Perm LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.BraidBands
open Submission.Lib.RibbonBoundary Submission.Lib.OrientedBraidClosure
open Piccirillo__matchSplitRims (SimpleLoop)

noncomputable section

private theorem piece_subset {X ι κ : Type*} [TopologicalSpace X] [Finite κ]
    (A : ι → Set X) (D : κ → Set X) (cov : (⋃ i, A i) ⊆ ⋃ j, D j)
    (ac : ∀ i, IsPreconnected (A i)) (cl : ∀ j, IsClosed (D j))
    (same : ∀ j k, (D j ∩ D k).Nonempty → D j = D k)
    {i j} (hit : (A i ∩ D j).Nonempty) : A i ⊆ D j := by
  have sub := (subset_iUnion A i).trans cov
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (sub hx)
  obtain ⟨y,hai,hdj⟩ := hit
  exact closed_cover_label (ac i) D cl sub D (fun z _ a ha b hb => same a b ⟨z,ha,hb⟩)
    hx hk hai hdj ▸ hk

/-- Two finite closed covers by connected components, possibly with repeated
labels, agree component by component wherever their members meet. -/
theorem pieces_eq_of_meet {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    (A : ι → Set X) (D : κ → Set X) (cov : (⋃ i, A i) = ⋃ j, D j)
    (ac : ∀ i, IsPreconnected (A i)) (dc : ∀ j, IsPreconnected (D j))
    (acl : ∀ i, IsClosed (A i)) (dcl : ∀ j, IsClosed (D j))
    (asame : ∀ i k, (A i ∩ A k).Nonempty → A i = A k)
    (dsame : ∀ j k, (D j ∩ D k).Nonempty → D j = D k)
    {i j} (hit : (A i ∩ D j).Nonempty) : A i = D j :=
  (piece_subset A D cov.le ac dcl dsame hit).antisymm
    (piece_subset D A cov.ge dc acl asame (inter_comm .. ▸ hit))

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

theorem spatial_carries_of_sameCycle (T : Finset (Fin B.bands)) {q r : Side B}
    (h : (resolution L T).SameCycle q r) : Carries id (L.spatialLoop T q) (L.spatialLoop T r) := by
  obtain ⟨c,hc⟩ := Circuit.loop_translate _ (L.path T) h.symm
  exact carries_translate c (fun t => congrArg B.spatial (hc t))

theorem planar_range_same (T : Finset (Fin B.bands)) {q r : Side B}
    (h : (resolution L T).SameCycle q r) : range (L.planarLoop T q) = range (L.planarLoop T r) := by
  obtain ⟨c,hc⟩ := Circuit.loop_translate _ (L.path T) h.symm
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+c,(hc t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t-c,by simpa only [planarLoop,sub_add_cancel] using hc (t-c)⟩

theorem planar_range_closed (T : Finset (Fin B.bands)) (q : Side B) :
    IsClosed (range (L.planarLoop T q)) := by
  rw [←(L.planar_periodic T q).image_Icc zero_lt_one 0]
  exact (isCompact_Icc.image (L.planar_continuous T q)).isClosed

private theorem disk_frontier_connected (B : Presentation d) (i : Fin B.disks) :
    IsConnected (frontier (diskSet B i)) := by
  rw [←range_diskBoundaryParam]
  exact isConnected_range ((B.disk i).continuous.comp
    (Piccirillo__matchSplitRims.unitCircle_simpleLoop.cont.subtype_mk _))

theorem lower_cover (hn : 0 < B.bands) :
    (⋃ q, range (L.planarLoop Finset.univ q)) = ⋃ i, frontier (diskSet B i) := by
  rw [L.planar_frontier _ hn,Finset.coe_univ,compl_univ,region_empty,diskPart_frontier]

theorem lower_range_eq_of_meet (hn : 0 < B.bands) (q : Side B) (i : Fin B.disks)
    (h : (range (L.planarLoop Finset.univ q) ∩ frontier (diskSet B i)).Nonempty) :
    range (L.planarLoop Finset.univ q) = frontier (diskSet B i) := by
  refine pieces_eq_of_meet _ _ (L.lower_cover hn)
    (fun r => isPreconnected_range (L.planar_continuous _ r)) (fun j => (disk_frontier_connected B j).2)
    (L.planar_range_closed _) (fun _ => isClosed_frontier) ?_ ?_ h
  · rintro a b ⟨_,⟨t,rfl⟩,u,e⟩
    exact L.planar_range_same _ (L.orbit_of_spatial_meet _ hn (congrArg B.spatial e.symm))
  · rintro j k ⟨x,hj,hk⟩
    exact congrArg (fun a => frontier (diskSet B a))
      (disk_eq_of_meet B ((diskSet_closed B _).frontier_subset hj) ((diskSet_closed B _).frontier_subset hk))

theorem lower_disk_for_label (hn : 0 < B.bands) (q : Side B) :
    ∃ i : Fin B.disks, range (L.planarLoop Finset.univ q) = frontier (diskSet B i) := by
  let x := L.planarLoop Finset.univ q 0
  have m : x ∈ range (L.planarLoop Finset.univ q) := mem_range_self 0
  obtain ⟨i,h⟩ := mem_iUnion.mp ((L.lower_cover hn) ▸ mem_iUnion_of_mem q m)
  exact ⟨i,L.lower_range_eq_of_meet hn q i ⟨x,m,h⟩⟩

theorem lower_label_for_disk (hn : 0 < B.bands) (i : Fin B.disks) :
    ∃ q : Side B, range (L.planarLoop Finset.univ q) = frontier (diskSet B i) := by
  obtain ⟨x,hx⟩ := (disk_frontier_connected B i).1
  obtain ⟨q,hq⟩ := mem_iUnion.mp ((L.lower_cover hn).symm ▸ mem_iUnion_of_mem i hx)
  exact ⟨q,L.lower_range_eq_of_meet hn q i ⟨x,hq,hx⟩⟩

/-- Mark precisely one lower circuit per disk. Every other starting edge is
a positive translate of the corresponding marked loop. -/
theorem mark_lower (hn : 0 < B.bands) :
    ∃ u : Fin B.disks → ℝ → R3,
      (∀ i, SimpleLoop (u i)) ∧ (∀ i, range (u i) = B.spatial '' frontier (diskSet B i)) ∧
      LinkIsotopic (L.spatialLoop Finset.univ) u := by
  choose Q hQ using L.lower_label_for_disk hn
  let u (i : Fin B.disks) := L.spatialLoop Finset.univ (Q i)
  refine ⟨u,fun i => ⟨L.spatial_continuous _ _,L.spatial_periodic _ _,L.spatial_simple _ hn _⟩,?_,?_⟩
  · intro i
    change range (B.spatial ∘ L.planarLoop _ _) = _
    rw [range_comp,hQ]
  · refine ⟨Lib.PolygonRounding.identityIsotopy,fun q => ?_,fun i => ⟨Q i,carries_id _⟩⟩
    obtain ⟨i,hi⟩ := L.lower_disk_for_label hn q
    have he := hi.trans (hQ i).symm
    obtain ⟨t,ht⟩ := he ▸ mem_range_self (f := L.planarLoop Finset.univ q) 0
    exact ⟨i,L.spatial_carries_of_sameCycle _ (L.orbit_of_spatial_meet _ hn (congrArg B.spatial ht.symm))⟩

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
