-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/FlagPartition.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.FaceIntersections
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.GlueDiskArcs

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def upperRegion (C P : Finset (Finset V)) : Set (body C) :=
  {w | ∃ s ∈ C, w.val ∈ facePiece P s}

noncomputable def lowerRegion (C P : Finset (Finset V)) : Set (body C) :=
  {w | ∃ s ∈ C, w.val ∈ face s ∧ flagLevel P s w.val ≤ 1/2}

theorem regions_cover (C P : Finset (Finset V)) : upperRegion C P ∪ lowerRegion C P = univ := by
  apply eq_univ_of_forall
  intro w
  obtain ⟨s,hs,xs⟩ := mem_iUnion₂.mp w.property
  rcases le_total (1/2) (flagLevel P s w.val) with lo | hi
  · exact Or.inl ⟨s,hs,xs,lo⟩
  · exact Or.inr ⟨s,hs,xs,hi⟩

theorem lower_by_vertices (C P : Finset (Finset V)) (cards : ∀ s ∈ C, s.card = 3) :
    lowerRegion C P = ⋃ v ∈ C.biUnion id, (Subtype.val ⁻¹' vertexPiece C P v : Set (body C)) := by
  ext w
  constructor
  · rintro ⟨s,hs,xs,lo⟩
    have ne : s.Nonempty := Finset.card_pos.mp (by rw [cards s hs]; decide)
    obtain ⟨v,hv,maxi⟩ := s.exists_max_image w.val ne
    exact mem_iUnion₂.mpr ⟨v,Finset.mem_biUnion.mpr ⟨s,hs,hv⟩,s,hs,hv,xs,maxi,lo⟩
  · intro h
    obtain ⟨v,_,s,hs,_,xs,_,lo⟩ := mem_iUnion₂.mp h
    exact ⟨s,hs,xs,lo⟩

omit [Fintype V] in
theorem order_with_vertex {t : Finset V} (three : t.card = 3) {v : V} (hv : v ∈ t) (x : V → ℝ)
    (maxi : ∀ j ∈ t, x j ≤ x v) :
    ∃ w u, v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ t = {v,w,u} ∧ x u ≤ x w ∧ x w ≤ x v := by
  have two : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,three]
  obtain ⟨i,j,ij,h⟩ := Finset.card_eq_two.mp two
  have hi := Finset.mem_erase.mp (h.symm ▸ (by simp : i ∈ ({i,j} : Finset V)))
  have hj := Finset.mem_erase.mp (h.symm ▸ (by simp : j ∈ ({i,j} : Finset V)))
  have eq : t = {v,i,j} := by rw [← h,Finset.insert_erase hv]
  rcases le_total (x j) (x i) with ji | ji
  · exact ⟨i,j,hi.1.symm,hj.1.symm,ij,eq,ji,maxi _ hi.2⟩
  · rw [Finset.pair_comm i j] at eq
    exact ⟨j,i,hj.1.symm,hi.1.symm,ij.symm,eq,ji,maxi _ hj.2⟩

/-- Coordinate description of the lower cells using sorted barycentric flags. -/
theorem vertexPiece_sorted (C P : Finset (Finset V)) (cards : ∀ s ∈ C, s.card = 3)
    {v : V} {x : V → ℝ} : x ∈ vertexPiece C P v ↔
    ∃ w u, v ≠ w ∧ v ≠ u ∧ w ≠ u ∧ {v,w,u} ∈ C ∧ x ∈ face {v,w,u} ∧
      x u ≤ x w ∧ x w ≤ x v ∧ 1/2 ≤ (x v-x w) + (if {v,w} ∈ P then 2*(x w-x u) else 0) := by
  constructor
  · rintro ⟨s,hs,hv,xs,maxi,lo⟩
    obtain ⟨w,u,vw,vu,wu,rfl,uw,wv⟩ := order_with_vertex (cards s hs) hv x maxi
    have sum := mass_of_face xs
    simp [mass,vw,vu,wu] at sum
    rw [flagLevel_sorted P vw vu wu x wv uw] at lo
    refine ⟨w,u,vw,vu,wu,hs,xs,uw,wv,?_⟩
    split <;> split at lo <;> first | contradiction | linarith
  · rintro ⟨w,u,vw,vu,wu,hs,xs,uw,wv,hi⟩
    have sum := mass_of_face xs
    simp [mass,vw,vu,wu] at sum
    refine ⟨_,hs,by simp,xs,?_,?_⟩
    · intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact le_rfl
      · exact wv
      · exact uw.trans wv
    · rw [flagLevel_sorted P vw vu wu x wv uw]
      split <;> split at hi <;> first | contradiction | linarith

private theorem strict_upper_toward_center (P : Finset (Finset V)) {s : Finset V}
    (three : s.card = 3) {x : V → ℝ} (xs : x ∈ face s) (high : 1/2 ≤ flagLevel P s x) :
    x ∈ closure {y | y ∈ face s ∧ 1/2 < flagLevel P s y} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp three
  let m := threeWeights a b c (1/3) (1/3) (1/3)
  have mm : m ∈ face {a,b,c} := threeWeights_mem _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have coords : m a = 1/3 ∧ m b = 1/3 ∧ m c = 1/3 := by
    simp [m,threeWeights,point,Pi.add_apply,Pi.smul_apply,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  apply closure_mono (s := openSegment ℝ x m) _ (segment_subset_closure_openSegment (left_mem_segment ..))
  rintro y ⟨r,d,hr,hd,one,rfl⟩
  refine ⟨convex_face _ xs mm hr.le hd.le one,?_⟩
  rw [flagLevel_triple P ab ac bc] at high ⊢
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coords.1,coords.2.1,coords.2.2]
  rw [add_comm (r * x a),add_comm (r * x b),add_comm (r * x c),tripleLevel_add,tripleLevel_smul _ _ _ _ hr.le]
  nlinarith [mul_le_mul_of_nonneg_left high hr.le]

/-- Half-height has empty relative interior. At every level point moving
slightly toward the centroid of any containing high face strictly raises height. -/
theorem regions_overlap_interior (C P : Finset (Finset V)) (cards : ∀ s ∈ C, s.card = 3) :
    interior (upperRegion C P ∩ lowerRegion C P) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨w,hw⟩
  obtain ⟨hs,hl⟩ := interior_subset hw
  obtain ⟨s,sm,xs,hi⟩ := hs
  let U := interior (upperRegion C P ∩ lowerRegion C P)
  obtain ⟨O,oo,eq⟩ := isOpen_induced_iff.mp (show IsOpen U from isOpen_interior)
  have wo : w.val ∈ O := eq.symm.subset hw
  have cl := strict_upper_toward_center P (cards s sm) xs hi
  obtain ⟨y,yo,ys,yh⟩ := mem_closure_iff.mp cl O oo wo
  let z : body C := ⟨y,mem_iUnion₂.mpr ⟨s,sm,ys⟩⟩
  have zu : z ∈ U := eq.subset yo
  obtain ⟨t,tm,yt,low⟩ := (interior_subset (s := upperRegion C P ∩ lowerRegion C P) zu).2
  have law := flagLevel_compatible P (cards s sm) (cards t tm) ys yt
  exact (not_lt_of_ge low) (law ▸ yh)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
