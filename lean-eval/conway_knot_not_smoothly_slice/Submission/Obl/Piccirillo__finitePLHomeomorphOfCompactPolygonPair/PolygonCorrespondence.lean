import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedMesh
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplicialPairs

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Choose the unique parameter in the fundamental half-open interval on a
simple polygon. The fallback is used only off its image. -/
noncomputable def polygonTime (P : PLKnot) (x : R3) : ℝ := by
  classical
  exact if h : x ∈ P.image then Classical.choose h else 0

theorem polygonTime_spec (P : PLKnot) {x : R3} (hx : x ∈ P.image) :
    polygonTime P x ∈ Ico 0 (P.vertices.length : ℝ) ∧
      plCurve P.vertices (polygonTime P x) = x := by
  classical
  simpa only [polygonTime, dite_eq_left hx] using Classical.choose_spec hx

/-- Follow equal parameter values in two labeled polygons of the same length. -/
noncomputable def matchPolygon (P Q : PLKnot) (x : R3) : R3 :=
  plCurve Q.vertices (polygonTime P x)

theorem matchPolygon_on_curve (P Q : PLKnot) (hP : P.IsSimple)
    (hn : Q.vertices.length = P.vertices.length) {t : ℝ}
    (ht : t ∈ Icc 0 (P.vertices.length : ℝ)) :
    matchPolygon P Q (plCurve P.vertices t) = plCurve Q.vertices t := by
  have interiorTime {s : ℝ} (hs : s ∈ Ico 0 (P.vertices.length : ℝ)) :
      matchPolygon P Q (plCurve P.vertices s) = plCurve Q.vertices s := by
    obtain ⟨hmem, hpt⟩ := polygonTime_spec P (mem_image_of_mem _ hs)
    exact congrArg (plCurve Q.vertices) (hP _ _ hmem hs hpt)
  rcases ht.2.lt_or_eq with h | rfl
  · exact interiorTime ⟨ht.1, h⟩
  · have start (R : PLKnot) : plCurve R.vertices (R.vertices.length : ℝ) = plCurve R.vertices 0 := by
      simpa using (pl_periodic R) 0
    rw [start P, ← hn, start Q]
    exact interiorTime ⟨le_rfl, Nat.cast_pos.mpr (by have := P.three_le; omega)⟩

theorem matchPolygon_image (P Q : PLKnot) (hP : P.IsSimple)
    (hn : Q.vertices.length = P.vertices.length) : matchPolygon P Q '' P.image = Q.image := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨polygonTime P x, hn ▸ (polygonTime_spec P hx).1, rfl⟩
  · rintro ⟨t,ht,rfl⟩
    rw [hn] at ht
    exact ⟨_, mem_image_of_mem _ ht, matchPolygon_on_curve P Q hP hn (Ico_subset_Icc_self ht)⟩

theorem line_on_edge (P : PLKnot) (i : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    plCurve P.vertices ((i : ℝ) + u) =
      lineMap (vertex P i) (vertex P (i + 1)) u := by
  rw [pl_edge P i _ (by push_cast; constructor <;> linarith [hu.1,hu.2])]
  simp only [edgeVelocity, Int.cast_natCast, add_sub_cancel_left, lineMap_apply, vsub_eq_sub, vadd_eq_add]
  abel

/-- The correspondence of polygon parameters is a single ambient affine
formula on each entire source segment. -/
theorem matchPolygon_on_segment (P Q : PLKnot) (hP : P.IsSimple)
    (hn : Q.vertices.length = P.vertices.length) (i : Fin P.vertices.length) :
    ∃ A : R3 →ᵃ[ℝ] R3,
      EqOn (matchPolygon P Q) A (segment ℝ (vertex P i.val) (vertex P (i.val+1))) := by
  classical
  let a := vertex P i.val
  let b := vertex P (i.val+1)
  let a' := vertex Q i.val
  let b' := vertex Q (i.val+1)
  have hmatching (u : ℝ) (hu : u ∈ Icc 0 1) :
      matchPolygon P Q (lineMap a b u) = lineMap a' b' u := by
    rw [← line_on_edge P _ hu, ← line_on_edge Q _ hu]
    have hi : ((i.val : ℝ) + 1) ≤ P.vertices.length := by exact_mod_cast i.isLt
    apply matchPolygon_on_curve P Q hP hn
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) hu.1
    · linarith [hu.2]
  let s : Finset R3 := {a,b}
  have hInd : AffineIndependent ℝ ((↑) : s → R3) := by
    apply (affineIndependent_subtype_iff _).mpr
    simpa only [s, Finset.coe_insert, Finset.coe_singleton] using affineIndepOn_pair ℝ a b
  obtain ⟨A,hA⟩ := SimplicialPairs.interpolate_vertices s hInd (matchPolygon P Q)
  have ha : A a = a' := (hA (by simp [s])).trans (by simpa using hmatching 0 (left_mem_Icc.mpr zero_le_one))
  have hb : A b = b' := (hA (by simp [s])).trans (by simpa using hmatching 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨A, ?_⟩
  rw [segment_eq_image_lineMap]
  rintro _ ⟨u,hu,rfl⟩
  exact (hmatching u hu).trans (by rw [A.apply_lineMap,ha,hb])

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
