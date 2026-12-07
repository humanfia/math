import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Line
import LeanPool.Schoenflies.Polygonal
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.OrderedCuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection

open Set Function _root_.Schoenflies Axis
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.Plane
  (line line_eq_affineSpan exists_segment_eq_of_isCompact_isConnected)

def HasLineCover (S : Set Plane) : Prop :=
  ∃ F : Finset (Set Plane), (∀ L ∈ F, ∃ a b, L = line a b) ∧ S ⊆ ⋃ L ∈ F, L

theorem HasLineCover.mono {S T : Set Plane} (h : HasLineCover S) (part : T ⊆ S) : HasLineCover T := by
  obtain ⟨F,lines,sub⟩ := h
  exact ⟨F,lines,part.trans sub⟩

theorem HasLineCover.union {S T : Set Plane} (hs : HasLineCover S) (ht : HasLineCover T) : HasLineCover (S ∪ T) := by
  classical
  obtain ⟨F,lines,cover⟩ := hs
  obtain ⟨G,more,other⟩ := ht
  refine ⟨F ∪ G,fun L h => (Finset.mem_union.mp h).elim (lines L) (more L),?_⟩
  rintro x (hx|hx)
  · obtain ⟨L,hL,mem⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion₂.mpr ⟨L,Finset.mem_union_left _ hL,mem⟩
  · obtain ⟨L,hL,mem⟩ := mem_iUnion₂.mp (other hx)
    exact mem_iUnion₂.mpr ⟨L,Finset.mem_union_right _ hL,mem⟩

theorem empty_line_cover : HasLineCover ∅ := ⟨∅,by simp,empty_subset _⟩

theorem HasLineCover.biUnion {ι : Type*} (s : Finset ι) (T : ι → Set Plane)
    (h : ∀ i ∈ s, HasLineCover (T i)) : HasLineCover (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty_line_cover
  | @insert i s fresh ih =>
    simpa only [Finset.set_biUnion_insert] using (h i (Finset.mem_insert_self ..)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem segment_line_cover (a b : Plane) : HasLineCover (segment ℝ a b) := by
  classical
  refine ⟨{line a b},by simp,?_⟩
  simp only [Finset.mem_singleton,iUnion_iUnion_eq_left]
  rw [line_eq_affineSpan,←convexHull_pair]
  exact convexHull_subset_affineSpan ..

theorem polygonal_line_cover {S : Set Plane} (h : IsPolygonal S) : HasLineCover S := by
  obtain ⟨vs,rfl⟩ := h
  let rec all : ∀ vs : List Plane, HasLineCover (poly vs)
    | [] => empty_line_cover
    | [a] => by simpa using segment_line_cover a a
    | a :: b :: vs => (segment_line_cover a b).union (all (b :: vs))
  exact all vs

private theorem finite_crossings {F : Finset (Set Plane)} (lines : ∀ L ∈ F, ∃ a b, L = line a b) :
    ∃ V : Set Plane, V.Finite ∧ ∀ L ∈ F, ∀ M ∈ F, L ≠ M → L ∩ M ⊆ V := by
  classical
  have cross {L M : Set Plane} (hl : L ∈ F) (hm : M ∈ F) (ne : L ≠ M) : (L ∩ M).Subsingleton := by
    obtain ⟨a,b,rfl⟩ := lines _ hl
    obtain ⟨c,d,rfl⟩ := lines _ hm
    intro x hx y hy
    by_contra diff
    simp only [line_eq_affineSpan] at hx hy ne
    exact ne (congrArg SetLike.coe ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 diff).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 diff)))
  let V := ⋃ L ∈ F, ⋃ M ∈ F.erase L, L ∩ M
  refine ⟨V,F.finite_toSet.biUnion (fun L hL => (F.erase L).finite_toSet.biUnion (fun M hM =>
    (cross hL (Finset.mem_erase.mp hM).2 (Finset.mem_erase.mp hM).1.symm).finite)),?_⟩
  intro L hL M hM ne x hx
  exact mem_iUnion₂.mpr ⟨L,hL,mem_iUnion₂.mpr ⟨M,Finset.mem_erase.mpr ⟨ne.symm,hM⟩,hx⟩⟩

private theorem connected_off_crossings {F : Finset (Set Plane)} {S V : Set Plane}
    (closed : ∀ L ∈ F, IsClosed L) (cross : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → L ∩ M ⊆ V)
    (conn : IsConnected S) (cover : S ⊆ ⋃ L ∈ F, L) (off : Disjoint S V) :
    ∃ L ∈ F, S ⊆ L := by
  classical
  obtain ⟨p,hp⟩ := conn.nonempty
  obtain ⟨L,hL,lp⟩ := mem_iUnion₂.mp (cover hp)
  let rest := ⋃ M ∈ F.erase L, M
  have split : S ⊆ L ∪ rest := by
    intro x hx
    obtain ⟨M,hM,mx⟩ := mem_iUnion₂.mp (cover hx)
    by_cases eq : M = L
    · exact Or.inl (eq ▸ mx)
    · exact Or.inr (mem_iUnion₂.mpr ⟨M,Finset.mem_erase.mpr ⟨eq,hM⟩,mx⟩)
  refine ⟨L,hL,fun x hx => ?_⟩
  by_contra absent
  have restClosed : IsClosed rest := (F.erase L).finite_toSet.isClosed_biUnion
    (fun M hM => closed M (Finset.mem_of_mem_erase hM))
  obtain ⟨w,hw,wl,wr⟩ := isPreconnected_closed_iff.mp conn.isPreconnected L rest (closed L hL)
    restClosed split ⟨p,hp,lp⟩ ⟨x,hx,(split hx).resolve_left absent⟩
  obtain ⟨M,hM,wm⟩ := mem_iUnion₂.mp wr
  exact disjoint_left.mp off hw (cross L hL M (Finset.mem_of_mem_erase hM) (Finset.mem_erase.mp hM).1.symm ⟨wl,wm⟩)

/-- A Jordan curve carried by a finite union of straight lines is
polygonal. Its parametrization crosses the finitely many line intersections
at finitely many times. Between two such times its image is a segment. -/
theorem polygonal_of_jordan_line_cover {J : Set Plane} (jordan : IsJordanCurve J) (lc : HasLineCover J) :
    IsPolygonal J := by
  classical
  obtain ⟨f,loop,rfl⟩ := jordan
  obtain ⟨F,lines,cover⟩ := lc
  obtain ⟨V,finite,cross⟩ := finite_crossings lines
  have closed (L : Set Plane) (hL : L ∈ F) : IsClosed L := by
    obtain ⟨a,b,rfl⟩ := lines _ hL
    rw [line_eq_affineSpan]
    exact AffineSubspace.isClosed_of_finiteDimensional _
  let C := Ioo (0:ℝ) 1 ∩ f ⁻¹' V
  have imageC : f '' C ⊆ V := by rintro _ ⟨t,ht,rfl⟩; exact ht.2
  have finiteC : C.Finite := (finite.subset imageC).of_finite_image
    (loop.injOn.mono (inter_subset_left.trans Ioo_subset_Ico_self))
  let O := order_cuts zero_lt_one finiteC.toFinset (by simpa only [Finite.coe_toFinset] using (inter_subset_left : C ⊆ _))
  have gapPoly (i : Fin (finiteC.toFinset.card+1)) : IsPolygonal (f '' O.closedGap i) := by
    have small : O.gap i ⊆ Ioo 0 1 := fun t ht =>
      ⟨(O.in_interval _).1.trans_lt ht.1,ht.2.trans_le (O.in_interval _).2⟩
    have within := small.trans Ioo_subset_Icc_self
    have conn := (isConnected_Ioo (O.increasing i)).image f (loop.continuousOn.mono within)
    have off : Disjoint (f '' O.gap i) V := by
      apply disjoint_left.mpr
      rintro _ ⟨t,ht,rfl⟩ hv
      have mem : t ∈ C := ⟨small ht,hv⟩
      exact disjoint_left.mp (O.gap_avoids i) ht (O.image.symm ▸ Or.inr (Or.inr (finiteC.mem_toFinset.mpr mem)))
    obtain ⟨L,hL,hit⟩ := connected_off_crossings closed cross conn ((image_mono within).trans cover) off
    have pre := loop.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (closed _ hL)
    have cl : closure (O.gap i) ⊆ Icc 0 1 ∩ f ⁻¹' L :=
      closure_minimal (fun t ht => ⟨within ht,hit (mem_image_of_mem f ht)⟩) pre
    rw [OrderedCuts.gap,closure_Ioo (O.increasing i).ne] at cl
    obtain ⟨a,b,rfl⟩ := lines _ hL
    obtain ⟨p,q,_,_,eq⟩ := exists_segment_eq_of_isCompact_isConnected
      (S := f '' O.closedGap i) (by rintro _ ⟨t,ht,rfl⟩; exact (cl ht).2)
      (isCompact_Icc.image_of_continuousOn (loop.continuousOn.mono (O.closedGap_subset i)))
      ((isConnected_Icc (O.increasing i).le).image f (loop.continuousOn.mono (O.closedGap_subset i)))
    exact eq ▸ isPolygonal_segment p q
  have whole (i : Fin (finiteC.toFinset.card+2)) : IsPolygonal (f '' Icc 0 (O.time i)) := by
    induction i using Fin.induction with
    | zero => simpa only [O.first,Icc_self,image_singleton,segment_same] using isPolygonal_segment (f 0) (f 0)
    | succ i ih =>
      have hi := (O.increasing i).le
      have lo := (O.in_interval i.castSucc).1
      rw [← Icc_union_Icc_eq_Icc lo hi,image_union]
      exact ih.union (gapPoly i) ⟨_,mem_image_of_mem f (right_mem_Icc.mpr lo),mem_image_of_mem f (left_mem_Icc.mpr hi)⟩
  simpa only [O.last] using whole (Fin.last (finiteC.toFinset.card+1))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection
