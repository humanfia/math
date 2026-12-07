import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.ParallelCrossings
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Concatenate

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Relation
open Schoenflies (Plane poly IsArcBetween IsPolygonal IsJordanCurve)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
  (IsArcBetween.concatenate IsJordanCurve.of_two_arcs)

theorem polygonal_connector (J : PolygonalCircle) {a b : Plane} (ha : a ∈ J.carrier)
    (hb : b ∈ J.carrier) (different : a ≠ b) :
    ∃ S ⊆ J.carrier, IsPolygonal S ∧ IsArcBetween S a b := by
  letI : NeZero J.n := ⟨by have := J.three_le; omega⟩
  have closed (i : ZMod J.n) : IsClosed (J.edgeSegment i) := (Schoenflies.isCompact_segment _ _).isClosed
  have convex (i : ZMod J.n) : Convex ℝ (J.edgeSegment i) := convex_segment _ _
  have cover : J.carrier ⊆ univ ∩ ⋃ i, J.edgeSegment i := fun _ hx => ⟨trivial,hx⟩
  have chain := PolyhedralCrossing.finite_segments J.edgeSegment closed convex isOpen_univ
    J.isConnected_carrier.isPreconnected cover ha hb
  rw [univ_inter] at chain
  obtain ⟨w,_,_,_,sub,arc⟩ := simple_poly_of_chain different ha chain
  exact ⟨poly w,sub,⟨w,rfl⟩,arc⟩

theorem CapCrossing.only_left {A : Set Plane} {H : Plane → ℝ} {l r : ℝ}
    (C : CapCrossing A H l r) (lr : l < r) {z : Plane} (hz : z ∈ C.carrier) (eq : H z = l) :
    z = C.left := by
  by_contra ne
  have last : z ≠ C.right := fun same => lr.ne ((eq.symm.trans (congrArg H same)).trans C.right_height)
  exact (C.between z hz ne last).1.ne eq.symm

theorem CapCrossing.only_right {A : Set Plane} {H : Plane → ℝ} {l r : ℝ}
    (C : CapCrossing A H l r) (lr : l < r) {z : Plane} (hz : z ∈ C.carrier) (eq : H z = r) :
    z = C.right := by
  by_contra ne
  have first : z ≠ C.left := fun same => lr.ne' ((eq.symm.trans (congrArg H same)).trans C.left_height)
  exact (C.between z hz first ne).2.ne eq

/-- Two disjoint crossings of the same two cap rims close up to a polygonal
Jordan curve on the original disk. The two remaining arcs lie wholly on
the respective cap levels, and their endpoint markings are retained. -/
theorem join_crossings_on_rims {A : Set Plane} {H : Plane → ℝ} {l r : ℝ} (lr : l < r)
    (C D : CapCrossing A H l r) (apart : Disjoint C.carrier D.carrier)
    (J K : PolygonalCircle) (left : ∀ z ∈ J.carrier, H z = l)
    (right : ∀ z ∈ K.carrier, H z = r)
    (cl : C.left ∈ J.carrier) (dl : D.left ∈ J.carrier)
    (cr : C.right ∈ K.carrier) (dr : D.right ∈ K.carrier) :
    ∃ B ⊆ J.carrier, ∃ T ⊆ K.carrier,
      IsPolygonal B ∧ IsPolygonal T ∧ IsArcBetween B D.left C.left ∧ IsArcBetween T C.right D.right ∧
      IsJordanCurve ((C.carrier ∪ T) ∪ (D.carrier ∪ B)) ∧
      IsPolygonal ((C.carrier ∪ T) ∪ (D.carrier ∪ B)) := by
  have nl : D.left ≠ C.left := fun eq => disjoint_left.mp apart C.arc.left_mem (eq ▸ D.arc.left_mem)
  have nr : C.right ≠ D.right := fun eq => disjoint_left.mp apart C.arc.right_mem (eq.symm ▸ D.arc.right_mem)
  obtain ⟨B,bj,bp,ba⟩ := polygonal_connector J dl cl nl
  obtain ⟨T,tk,tp,ta⟩ := polygonal_connector K cr dr nr
  have cj : IsArcBetween (C.carrier ∪ T) C.left D.right := IsArcBetween.concatenate C.arc ta
    (fun z hz ht => C.only_right lr hz (right z (tk ht)))
  have dj : IsArcBetween (D.carrier ∪ B) D.right C.left := IsArcBetween.concatenate D.arc.reverse ba
    (fun z hz hb => D.only_left lr hz (left z (bj hb)))
  have loop : IsJordanCurve ((C.carrier ∪ T) ∪ (D.carrier ∪ B)) := by
    apply IsJordanCurve.of_two_arcs cj dj
    rintro z (hc|ht) (hd|hb)
    · exact False.elim (disjoint_left.mp apart hc hd)
    · exact Or.inl (C.only_left lr hc (left _ (bj hb)))
    · exact Or.inr (D.only_right lr hd (right _ (tk ht)))
    · exact False.elim (lr.ne ((left _ (bj hb)).symm.trans (right _ (tk ht))))
  have cpoly := C.polygonal.union tp ⟨C.right,C.arc.right_mem,ta.left_mem⟩
  have dpoly := D.polygonal.union bp ⟨D.left,D.arc.left_mem,ba.left_mem⟩
  exact ⟨B,bj,T,tk,bp,tp,ba,ta,loop,cpoly.union dpoly ⟨C.left,cj.left_mem,dj.right_mem⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
