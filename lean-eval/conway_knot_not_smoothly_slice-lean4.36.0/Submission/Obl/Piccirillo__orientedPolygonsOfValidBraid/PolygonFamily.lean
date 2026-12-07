import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgeLists

namespace Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidCircuits Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure
open Submission.Lib.OrientedPolygonMoves

private theorem follows_rotate {α β : Type*} {src dst : α → β} {x : β} {es : List α}
    (h : Follows src dst x es x) : (es.map src).rotate 1 = es.map dst := by
  cases es with
  | nil => rfl
  | cons a es =>
    change x :: dst a :: es.map dst = src a :: (es.map src ++ [x]) at h
    obtain ⟨rfl, he⟩ := List.cons.inj h
    simpa using he.symm

private theorem curve_on_edge (P : PLKnot) (es : List ClosureEdge) (m : ℕ) (x : R3)
    (hP : P.vertices = es.map (fun a => a.point m 0)) (h : SpatialPath m x es x)
    (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) (P.vertices.length : ℝ)) :
    ∃ i : Fin es.length, ∃ u ∈ Set.Ico (0:ℝ) 1,
      t = i.val + u ∧ plCurve P.vertices t = es[i.val].point m u := by
  let i := ⌊t⌋₊
  have hp : 0 < P.vertices.length := by have := P.three_le; omega
  have hp' : (0:ℝ) < P.vertices.length := Nat.cast_pos.mpr hp
  have hlen : es.length = P.vertices.length := by simp [hP]
  have hi : i < P.vertices.length := (Nat.floor_lt ht.1).mpr ht.2
  have hie : i < es.length := hlen ▸ hi
  have hrot : P.vertices.rotate 1 = es.map (fun a => a.point m 1) := hP ▸ follows_rotate h
  have hs : P.vertices[i] = es[i].point m 0 := by simp [hP]
  have hfopt := congrArg (fun vs : List R3 => vs[i]?) hrot
  have hmod := Nat.mod_lt (i+1) hp
  simp only [List.getElem?_rotate hi, List.getElem?_map, List.getElem?_eq_getElem hie,
    List.getElem?_eq_getElem hmod, Option.map_some, Option.some.injEq] at hfopt
  have hfl : ⌊t / (P.vertices.length:ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hp'.le, (div_lt_one hp').mpr ht.2⟩
  refine ⟨⟨i,hie⟩, t-i, ⟨sub_nonneg.mpr (Nat.floor_le ht.1),
    by have := Nat.lt_floor_add_one t; dsimp [i]; linarith⟩, by simp, ?_⟩
  rw [ClosureEdge.point_segment]
  delta plCurve
  simp only [dite_eq_right hp.ne', hfl, Int.cast_zero, mul_zero, sub_zero, Int.floor_toNat,
    show ⌊t⌋₊ = i from rfl, Nat.mod_eq_of_lt hi, hs]
  rw [show P.vertices[(i+1) % P.vertices.length] = es[i].point m 1 from Option.some.inj (by
    simpa only [List.getElem?_eq_getElem hmod, Option.some.injEq] using hfopt)]

private theorem simple_of_labels {w : List ℤ} (hw : 0 < w.length) (P : PLKnot)
    (es : List ClosureEdge) (x : R3) (hP : P.vertices = es.map (fun e => e.point w.length 0))
    (h : SpatialPath w.length x es x) (hnd : es.Nodup) (ha : ∀ e ∈ es, e.Valid w) :
    P.IsSimple := by
  intro t s ht hs he
  obtain ⟨i, u, hu, hit, hi⟩ := curve_on_edge P es _ x hP h t ht
  obtain ⟨j, v, hv, hjs, hj⟩ := curve_on_edge P es _ x hP h s hs
  have hsame := ClosureEdge.point_injective hw (ha _ (List.getElem_mem i.isLt))
    (ha _ (List.getElem_mem j.isLt)) hu hv (hi.symm.trans (he.trans hj))
  rw [hit, hjs, hnd.getElem_inj_iff.mp hsame.1, hsame.2]

private theorem disjoint_of_labels {w : List ℤ} (hw : 0 < w.length) (P Q : PLKnot)
    (es fs : List ClosureEdge) (x y : R3) (hP : P.vertices = es.map (fun e => e.point w.length 0))
    (hQ : Q.vertices = fs.map (fun e => e.point w.length 0)) (h₁ : SpatialPath w.length x es x)
    (h₂ : SpatialPath w.length y fs y) (hdj : es.Disjoint fs)
    (ha : ∀ e ∈ es, e.Valid w) (hb : ∀ e ∈ fs, e.Valid w) : Disjoint P.image Q.image := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
  obtain ⟨i, u, hu, _, hi⟩ := curve_on_edge P es _ x hP h₁ t ht
  obtain ⟨j, v, hv, _, hj⟩ := curve_on_edge Q fs _ y hQ h₂ s hs
  have hsame := ClosureEdge.point_injective hw (ha _ (List.getElem_mem i.isLt))
    (hb _ (List.getElem_mem j.isLt)) hu hv (hi.symm.trans (he.symm.trans hj))
  exact hdj (List.getElem_mem i.isLt) (hsame.1.symm ▸ List.getElem_mem j.isLt)

theorem polygonFamily_nonempty (d : Diagram) (hd : d.Valid) (hw : d.word ≠ []) :
    ∃ L, IsLink L ∧ Represents d L := by
  have hm := List.length_pos_iff.mpr hw
  apply exists_representing_family d hd
  · exact fun i => simple_of_labels hm _ _ _ (circuitEdges_vertices d hd hw i)
      (circuitEdges_follow d hd i) (circuitEdges_nodup d hd i) (circuitEdges_valid d hd i)
  · exact fun i j hn => disjoint_of_labels hm _ _ _ _ _ _ (circuitEdges_vertices d hd hw i)
      (circuitEdges_vertices d hd hw j) (circuitEdges_follow d hd i) (circuitEdges_follow d hd j)
      (circuitEdges_disjoint d hd hn) (circuitEdges_valid d hd i) (circuitEdges_valid d hd j)

/-- When the word is empty, use a unit-depth slab missed by all n strands.
Its unused crossing slot is outside the strand set. -/
private def outside (n : ℕ) : ℤ := ((n + 1 : ℕ) : ℤ)

private theorem outside_abs (n : ℕ) : (outside n).natAbs = n + 1 := rfl

private theorem outside_fixed {n : ℕ} (i : Fin n) :
    Submission.Lib.BraidLee.endPos [outside n] (i.val + 1) = i.val + 1 := by
  have hi := i.isLt
  change (if i.val + 1 = n + 1 then n + 1 + 1 else
    if i.val + 1 = n + 1 + 1 then n + 1 else i.val + 1) = i.val + 1
  rw [ite_eq_right (by omega : i.val+1 ≠ n+1), ite_eq_right (by omega : i.val+1 ≠ n+1+1)]

private theorem empty_vertices (n : ℕ) (i : Fin n) :
    vertices ⟨n, []⟩ i = (passEdges [outside n] (i.val+1)).map (fun e => e.point 1 0) := by
  have hg : 0 < outside n := by simp [outside]
  have hp : i.val ≠ n := i.isLt.ne
  let p : ℝ := (i.val + 1 : ℕ)
  change [mkR3 p 0 0, mkR3 p 0 (-1), mkR3 p 100 (-1), mkR3 p 100 0] = _
  simp [passEdges, boxEdges, slabEdges, pieces, overSlot, hg, outside_abs, hp, outside_fixed,
    ClosureEdge.point, slabPoint, SlabPiece.across, SlabPiece.depth, SlabPiece.liftY, p]

theorem polygonFamily_empty (n : ℕ) (hd : (⟨n, []⟩ : Diagram).Valid) :
    ∃ L, IsLink L ∧ Represents ⟨n, []⟩ L := by
  let w := [outside n]
  have hm : 0 < w.length := Nat.zero_lt_one
  have hloop (i : Fin n) : SpatialPath w.length (front (i.val+1) 0) (passEdges w (i.val+1))
      (front (i.val+1) 0) := by
    simpa only [w, outside_fixed] using passEdges_follow w (i.val+1)
  apply exists_representing_family _ hd
  · exact fun i => simple_of_labels hm _ _ _ (empty_vertices n i) (hloop i)
      (passEdges_nodup w _) (passEdges_valid w _)
  · intro i j hne
    refine disjoint_of_labels hm _ _ _ _ _ _ (empty_vertices n i) (empty_vertices n j)
      (hloop i) (hloop j) (passEdges_disjoint _ ?_) (passEdges_valid w _) (passEdges_valid w _)
    intro he
    obtain rfl : i = j := Fin.ext (Nat.add_right_cancel he)
    exact hne (Equiv.Perm.SameCycle.refl _ _)

theorem polygonFamily (d : Diagram) (hd : d.Valid) : ∃ L, IsLink L ∧ Represents d L := by
  obtain ⟨n, w⟩ := d
  cases w with
  | nil => exact polygonFamily_empty n hd
  | cons g w => exact polygonFamily_nonempty _ hd (by simp)

end Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
