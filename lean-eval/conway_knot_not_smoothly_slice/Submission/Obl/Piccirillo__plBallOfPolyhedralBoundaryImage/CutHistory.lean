-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CutHistory.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBands

/-! The original surface patches and intact horizontal disks retained through the recursion. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

abbrev HorizontalDisk := ℝ × PolygonalCircle

noncomputable def HorizontalDisk.face (a : HorizontalDisk) (q : Frame) := level q a.1 '' a.2.closedRegion

noncomputable def HorizontalDisk.rim (a : HorizontalDisk) (q : Frame) := level q a.1 '' a.2.carrier

theorem HorizontalDisk.height_on {a : HorizontalDisk} {q : Frame} {x : R3} (hx : x ∈ a.face q) :
    height q x = a.1 := by
  obtain ⟨z,_,rfl⟩ := hx
  exact height_level q _ z

theorem HorizontalDisk.rim_subset (a : HorizontalDisk) (q : Frame) : a.rim q ⊆ a.face q :=
  image_mono (a.2.closedRegion_eq_union ▸ subset_union_right)

theorem HorizontalDisk.connected (a : HorizontalDisk) (q : Frame) : IsConnected (a.face q) :=
  a.2.isConnected_closedRegion.image _ (level q a.1).continuous_of_finiteDimensional.continuousOn

/-- The wall is the part retained from the original sphere. Its only boundaries
in that sphere occur along the marked horizontal rims. -/
structure CutHistory (q : Frame) (O S : Set R3) where
  wall : Set R3
  wall_closed : IsClosed wall
  wall_subset : wall ⊆ O
  caps : Set HorizontalDisk
  finite_caps : caps.Finite
  distinct_heights : InjOn Prod.fst caps
  cover : S = wall ∪ ⋃ a ∈ caps, a.face q
  meet : ∀ a ∈ caps, wall ∩ a.face q = a.rim q
  locally_original : ∀ x ∈ wall, (∀ a ∈ caps, x ∉ a.rim q) →
    ∀ᶠ y in 𝓝 x, y ∈ wall ↔ y ∈ O

namespace CutHistory

variable {q : Frame} {O S : Set R3} (h : CutHistory q O S)

protected noncomputable def initial (q : Frame) (O : Set R3) (hc : IsClosed O) : CutHistory q O O where
  wall := O
  wall_closed := hc
  wall_subset := Subset.rfl
  caps := ∅
  finite_caps := finite_empty
  distinct_heights := injOn_empty _
  cover := by simp
  meet := by simp
  locally_original := fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl

theorem wall_in : h.wall ⊆ S := subset_union_left.trans h.cover.symm.subset

theorem face_in {a : HorizontalDisk} (ha : a ∈ h.caps) : a.face q ⊆ S :=
  fun _ hx => h.cover ▸ Or.inr (mem_iUnion₂.mpr ⟨a,ha,hx⟩)

theorem at_fresh {c : ℝ} (hc : c ∉ Prod.fst '' h.caps) {x : R3}
    (hx : x ∈ S) (he : height q x = c) : x ∈ h.wall := by
  rcases h.cover ▸ hx with hw | hh
  · exact hw
  · obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp hh
    exact (hc ⟨a,ha,(HorizontalDisk.height_on hm).symm.trans he⟩).elim

/-- A cut at a different height can only retain or discard a previous cap as a whole. -/
theorem retain_face {c : ℝ} (C : FlatCut q c S) (hc : c ∉ Prod.fst '' h.caps)
    (i : Bool) {a : HorizontalDisk} (ha : a ∈ h.caps) {x : R3}
    (hx : x ∈ a.face q) (hi : x ∈ C.division.side i) : a.face q ⊆ C.division.side i := by
  let D := C.division
  have hp : a.face q ⊆ D.side i ∪ D.side (!i) := (C.sides i).symm ▸ h.face_in ha
  have empty' : a.face q ∩ (D.side i ∩ D.side (!i)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hh⟩
    exact hc ⟨a,ha,(HorizontalDisk.height_on hy).symm.trans (C.common i _ hh)⟩
  have side := isPreconnected_iff_subset_of_disjoint_closed.mp (a.connected q).isPreconnected
    _ _ (D.compact_side i).isClosed (D.compact_side _).isClosed hp empty'
  exact side.resolve_right fun hq => hc ⟨a,ha,(HorizontalDisk.height_on hx).symm.trans (C.common i _ ⟨hi,hq hx⟩)⟩

/-- Update the retained original wall and the complete list of planar caps.
The new rim lies on the original wall, and every earlier surviving cap stays intact. -/
noncomputable def cut {c : ℝ} (C : FlatCut q c S) (hc : c ∉ Prod.fst '' h.caps) (i : Bool) :
    CutHistory q O (C.child i) := by
  let D := C.division
  let keep := {a ∈ h.caps | a.face q ⊆ D.side i}
  let f : HorizontalDisk := (c,C.loop)
  let K := insert f keep
  let W := h.wall ∩ D.side i
  have hkeep (a) (ha : a ∈ keep) : a ∈ h.caps := ha.1
  have fin : K.Finite := ((h.finite_caps.subset fun a ha => hkeep a ha).insert f)
  have fresh (a : HorizontalDisk) (ha : a ∈ h.caps) : a.1 ≠ c := fun he => hc ⟨a,ha,he⟩
  have hW : ∀ x ∈ f.rim q, x ∈ W := by
    rintro x hx
    have hs := D.rim_subset i hx
    exact ⟨h.at_fresh hc (D.side_subset i hs) (HorizontalDisk.height_on (f.rim_subset q hx)),hs⟩
  refine
    { wall := W
      wall_closed := h.wall_closed.inter (D.compact_side i).isClosed
      wall_subset := inter_subset_left.trans h.wall_subset
      caps := K
      finite_caps := fin
      distinct_heights := ?_
      cover := ?_
      meet := ?_
      locally_original := ?_ }
  · intro a ha b hb hEq
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact ((fresh b hb.1) hEq.symm).elim
    · exact ((fresh a ha.1) hEq).elim
    · exact h.distinct_heights ha.1 hb.1 hEq
  · apply Subset.antisymm
    · intro x hx
      rcases hx with hi | hd
      · have hs := h.cover ▸ D.side_subset i hi
        rcases hs with hw | hm
        · exact Or.inl ⟨hw,hi⟩
        · obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hm
          exact Or.inr (mem_iUnion₂.mpr ⟨a,Or.inr ⟨ha,h.retain_face C hc i ha hx hi⟩,hx⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨f,mem_insert f keep,hd⟩)
    · rintro x (hw|hm)
      · exact Or.inl hw.2
      · obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hm
        rcases ha with rfl | ha
        · exact Or.inr hx
        · exact Or.inl (ha.2 hx)
  · intro a ha
    rcases ha with rfl | ha
    · exact Subset.antisymm (fun _ hx => (cap_intersection D C.clean i).subset ⟨hx.1.2,hx.2⟩)
        (fun x hx => ⟨hW x hx,f.rim_subset q hx⟩)
    · have hx := h.meet a ha.1
      exact Subset.antisymm (fun _ hp => hx.subset ⟨hp.1.1,hp.2⟩)
        (fun _ hp => ⟨⟨(hx.symm.subset hp).1,ha.2 ((hx.symm.subset hp).2)⟩,(hx.symm.subset hp).2⟩)
  · intro x hx havoid
    have hold (a) (ha : a ∈ h.caps) (hr : x ∈ a.rim q) : False :=
      havoid a (Or.inr ⟨ha,h.retain_face C hc i ha (a.rim_subset q hr) hx.2⟩) hr
    have hother : x ∉ D.side (!i) := by
      intro hh
      have hx' : x ∈ D.side false ∩ D.side true := by
        cases i
        · exact ⟨hx.2,hh⟩
        · exact ⟨hh,hx.2⟩
      exact havoid f (mem_insert f keep) (D.overlap.subset hx')
    filter_upwards [h.locally_original x hx.1 hold,(D.compact_side (!i)).isClosed.isOpen_compl.mem_nhds hother]
      with y hy hh
    exact ⟨fun h => hy.mp h.1,fun hO => ⟨hy.mpr hO,((C.sides i).symm ▸ h.wall_in (hy.mpr hO)).resolve_right hh⟩⟩

theorem cut_heights {c : ℝ} (C : FlatCut q c S) (hc : c ∉ Prod.fst '' h.caps) (i : Bool) :
    Prod.fst '' (h.cut C hc i).caps ⊆ insert c (Prod.fst '' h.caps) := by
  rintro t ⟨a,ha,rfl⟩
  change a = (c,C.loop) ∨ (a ∈ h.caps ∧ HorizontalDisk.face a q ⊆ C.division.side i) at ha
  rcases ha with rfl|ha
  · exact mem_insert _ _
  · exact Or.inr (mem_image_of_mem Prod.fst ha.1)

end CutHistory

/-- On a connected subset of the original surface disjoint from the polygonal
rims, membership in the retained wall is constant. The disks may pass through
the subset away from their own rims. -/
theorem CutHistory.wall_on_connected {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {L : Set R3} (hL : IsPreconnected L) (hLO : L ⊆ O)
    (hrim : ∀ a ∈ h.caps, Disjoint L (a.rim q)) : L ⊆ h.wall ∨ Disjoint L h.wall := by
  have hcl : IsClopen (Subtype.val ⁻¹' h.wall : Set L) := by
    refine ⟨h.wall_closed.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    have hg := h.locally_original x.val hx (fun a ha hm => disjoint_left.mp (hrim a ha) x.2 hm)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hg] with y hy
    exact hy.mpr (hLO y.2)
  let _ : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  by_cases hj : Disjoint L h.wall
  · exact Or.inr hj
  · obtain ⟨x,hx,hs⟩ := not_disjoint_iff_nonempty_inter.mp hj
    have hall := hcl.eq_univ ⟨⟨x,hx⟩,hs⟩
    exact Or.inl fun y hy => show (⟨y,hy⟩ : L) ∈ Subtype.val ⁻¹' h.wall by rw [hall]; trivial

/-- Away from the actual closed cap disks, connected subsets of the original
surface cannot have a partially retained component. -/
theorem CutHistory.on_connected {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {L : Set R3} (hL : IsPreconnected L) (hLO : L ⊆ O)
    (hcap : ∀ a ∈ h.caps, Disjoint L (a.face q)) : L ⊆ S ∨ Disjoint L S := by
  rcases h.wall_on_connected hL hLO (fun a ha => (hcap a ha).mono_right (a.rim_subset q)) with hw|hw
  · exact Or.inl (hw.trans h.wall_in)
  · refine Or.inr (disjoint_left.mpr fun x hx hs => ?_)
    rcases h.cover ▸ hs with hW|hp
    · exact disjoint_left.mp hw hx hW
    · obtain ⟨a,ha,hh⟩ := mem_iUnion₂.mp hp
      exact disjoint_left.mp (hcap a ha) hx hh

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
