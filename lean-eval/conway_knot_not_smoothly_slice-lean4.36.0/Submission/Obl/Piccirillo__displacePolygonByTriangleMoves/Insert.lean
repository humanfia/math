import Submission.Lib.PolygonMotion
import Submission.Lib.PolygonalMoves

open LeanEval.KnotTheory Set
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

private def insertCorner (a x b : R3) (tail : List R3) : PLKnot :=
  ⟨a :: x :: b :: tail, by simp⟩

private theorem insertCorner_vertices (a x b : R3) (tail : List R3) :
    (insertCorner a x b tail).vertices = a :: x :: b :: tail := rfl

private theorem vertex_nat (P : PLKnot) (i : ℕ) :
    vertex P i = P.vertices.getD (i % P.vertices.length) 0 := by
  simp only [vertex, ← Int.natCast_emod, Int.toNat_natCast]

private theorem first_vertices (a x b : R3) (tail : List R3) :
    let M := insertCorner a x b tail
    vertex M 0 = a ∧ vertex M 1 = x ∧ vertex M 2 = b := by
  have hv (i : ℕ) (h : i < (insertCorner a x b tail).vertices.length) :=
    (vertex_nat (insertCorner a x b tail) i).trans (by rw [Nat.mod_eq_of_lt h])
  exact ⟨hv 0 (by simp [insertCorner_vertices]), hv 1 (by simp [insertCorner_vertices]),
    hv 2 (by simp [insertCorner_vertices])⟩

private theorem first_edge {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) {s : ℝ} (hs : s ∈ Icc 0 1) :
    plCurve P.vertices s = a + s • (b - a) := by
  have hv (i : ℕ) (h : i < P.vertices.length) :=
    (vertex_nat P i).trans (by rw [Nat.mod_eq_of_lt h, hp])
  have ha : vertex P 0 = a := hv 0 (by simp [hp])
  have hb : vertex P 1 = b := hv 1 (by simp [hp])
  rw [pl_edge P 0 s (by simpa using hs)]
  simp [ha, hb, edgeVelocity]

private theorem second_edge (a x b : R3) (tail : List R3) {s : ℝ} (hs : s ∈ Icc 1 2) :
    plCurve (insertCorner a x b tail).vertices s = x + (s-1) • (b-x) := by
  obtain ⟨_, hx, hb⟩ := first_vertices a x b tail
  rw [pl_edge _ 1 s (by norm_num; exact hs)]
  simp [hx, hb, edgeVelocity]

private theorem tail_vertex {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) (x : R3) (j : ℕ)
    (hj : 1 ≤ j) (hn : j ≤ P.vertices.length) :
    vertex (insertCorner a x b tail) (j+1 : ℕ) = vertex P j := by
  have hlen : (insertCorner a x b tail).vertices.length = P.vertices.length + 1 := by
    simp [insertCorner_vertices, hp]
  rw [vertex_nat, vertex_nat, hlen]
  rcases hn.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, hp]
    cases j with
    | zero => omega
    | succ j => rfl
  · simp [insertCorner_vertices, hp]

private theorem tail_curve {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) (x : R3) {s : ℝ}
    (hs : s ∈ Ico 1 (P.vertices.length : ℝ)) :
    plCurve (insertCorner a x b tail).vertices (s+1) = plCurve P.vertices s := by
  let j := ⌊s⌋₊
  have hj : 1 ≤ j := (Nat.le_floor_iff (by linarith [hs.1])).mpr (by simpa using hs.1)
  have hn : j < P.vertices.length := (Nat.floor_lt (by linarith [hs.1])).mpr hs.2
  have hcell : s ∈ Icc (j : ℝ) (j+1) :=
    ⟨Nat.floor_le (by linarith [hs.1]), (Nat.lt_floor_add_one s).le⟩
  have he := tail_vertex hp x j hj hn.le
  have he' := tail_vertex hp x (j+1) (by omega) hn
  push_cast at he he'
  rw [pl_edge P (j : ℤ) s (by exact_mod_cast hcell),
    pl_edge _ ((j : ℤ)+1) (s+1) (by push_cast; constructor <;> linarith [hcell.1, hcell.2])]
  simp [edgeVelocity, he, he']

/-- The first two edges move inside a convex set. A common increasing projection controls
injectivity on these edges, including at their junction. -/
private theorem simple_insertCorner {P : PLKnot} {a b x : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) (hsimple : P.IsSimple)
    {D : Set R3} (hD : Convex ℝ D) (ha : a ∈ D) (hx : x ∈ D) (hb : b ∈ D)
    (hclear : ∀ s ∈ Ioo 1 (P.vertices.length : ℝ), plCurve P.vertices s ∉ D)
    (L : R3 →L[ℝ] ℝ) (m : ℝ) (hm : 0 < m) (hl : m ≤ L (x-a)) (hr : m ≤ L (b-x)) :
    (insertCorner a x b tail).IsSimple := by
  let M := insertCorner a x b tail
  have hlen : (M.vertices.length : ℝ) = P.vertices.length + 1 := by
    simp [M, insertCorner_vertices, hp]
  obtain ⟨h₀,h₁,h₂⟩ := first_vertices a x b tail
  have hl' : m ≤ L (edgeVelocity M (1-1)) := by
    simpa [M, edgeVelocity, h₀, h₁] using hl
  have hr' : m ≤ L (edgeVelocity M 1) := by
    simpa [M, edgeVelocity, h₁, h₂] using hr
  have memb {s : ℝ} (hs : s ∈ Icc 0 2) : plCurve M.vertices s ∈ D := by
    rcases le_total s 1 with h | h
    · rw [first_edge (P := M) (a := a) (b := x) rfl ⟨hs.1,h⟩]
      exact hD.add_smul_sub_mem ha hx ⟨hs.1,h⟩
    · rw [show M = insertCorner a x b tail from rfl, second_edge _ _ _ _ ⟨h,hs.2⟩]
      exact hD.add_smul_sub_mem hx hb ⟨by linarith, by linarith [hs.2]⟩
  have strict {s t : ℝ} (hs : s ∈ Icc 0 2) (ht : t ∈ Icc 0 2) (hst : s < t) :
      plCurve M.vertices s ≠ plCurve M.vertices t := by
    have hc {u : ℝ} (hu : u ∈ Icc 0 2) :
        plCurve M.vertices u = corner M 1 u := pl_corner M 1 (by norm_num; exact hu)
    have h := corner_slope M 1 hl' hr' hst.le
    rw [← hc hs, ← hc ht]
      at h
    intro he
    rw [he, sub_self, map_zero] at h
    exact (mul_pos hm (sub_pos.mpr hst)).not_ge h
  have tailEq {s : ℝ} (hs : s ∈ Ioo 2 (M.vertices.length : ℝ)) :
      plCurve M.vertices s = plCurve P.vertices (s-1) := by
    simpa [M] using tail_curve hp x (s := s-1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have outside {s : ℝ} (hs : s ∈ Ioo 2 (M.vertices.length : ℝ)) :
      plCurve M.vertices s ∉ D := by
    rw [tailEq hs]
    exact hclear _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  intro s t hs ht he
  change s ∈ Ico 0 (M.vertices.length : ℝ) at hs
  change t ∈ Ico 0 (M.vertices.length : ℝ) at ht
  change plCurve M.vertices s = plCurve M.vertices t at he
  rcases le_or_gt s 2 with ls | ls <;> rcases le_or_gt t 2 with lt | lt
  · exact le_antisymm (le_of_not_gt fun h => strict ⟨ht.1,lt⟩ ⟨hs.1,ls⟩ h he.symm)
      (le_of_not_gt fun h => strict ⟨hs.1,ls⟩ ⟨ht.1,lt⟩ h he)
  · exact (outside ⟨lt,ht.2⟩ (he ▸ memb ⟨hs.1,ls⟩)).elim
  · exact (outside ⟨ls,hs.2⟩ (he.symm ▸ memb ⟨ht.1,lt⟩)).elim
  · rw [tailEq ⟨ls,hs.2⟩, tailEq ⟨lt,ht.2⟩] at he
    have := hsimple (s-1) (t-1) ⟨by linarith, by linarith [hs.2]⟩
      ⟨by linarith, by linarith [ht.2]⟩ he
    linarith

/-- Inserting an apex in a clear triangle preserves simplicity when the two new
directed edges have no zero convex combination. -/
theorem simple_expansion {P Q : PLKnot} {a b c : R3} {tail : List R3}
    (hp : P.IsSimple) (hP : P.vertices = a :: b :: tail) (hQ : Q.vertices = a :: c :: b :: tail)
    (hclear : ∀ s ∈ Ioo 1 (P.vertices.length : ℝ),
      plCurve P.vertices s ∉ convexHull ℝ ({a,b,c} : Set R3))
    (hzero : 0 ∉ segment ℝ (c-a) (b-c)) : Q.IsSimple := by
  have heq : Q = insertCorner a c b tail := by cases Q; cases hQ; rfl
  rw [heq]
  have hcompact : IsCompact (segment ℝ (c-a) (b-c)) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,m,hm,hL⟩ := geometric_hahn_banach_point_closed
    (convex_segment _ _) hcompact.isClosed hzero
  exact simple_insertCorner hP hp (convex_convexHull ..) (subset_convexHull _ _ (by simp))
    (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)) hclear L m
    (by simpa using hm) (hL _ (left_mem_segment ..)).le (hL _ (right_mem_segment ..)).le

end Submission.Obl.Piccirillo__displacePolygonByTriangleMoves
