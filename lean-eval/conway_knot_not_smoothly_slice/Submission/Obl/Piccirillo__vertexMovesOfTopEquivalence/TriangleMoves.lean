import Submission.Lib.PolygonMotion
import Submission.Lib.PolygonalMoves

open LeanEval.KnotTheory Set
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence

private def insertCorner (a x b : R3) (tail : List R3) : PLKnot :=
  ⟨a :: x :: b :: tail, by simp⟩

private theorem vertex_nat (P : PLKnot) (i : ℕ) :
    vertex P i = P.vertices.getD (i % P.vertices.length) 0 := by
  simp only [vertex, ← Int.natCast_emod, Int.toNat_natCast]

private theorem first_vertices (a x b : R3) (tail : List R3) :
    let M := insertCorner a x b tail
    vertex M 0 = a ∧ vertex M 1 = x ∧ vertex M 2 = b := by
  have hv (i : ℕ) (h : i < (insertCorner a x b tail).vertices.length) :=
    (vertex_nat (insertCorner a x b tail) i).trans (by rw [Nat.mod_eq_of_lt h])
  exact ⟨hv 0 (by simp [insertCorner]), hv 1 (by simp [insertCorner]),
    hv 2 (by simp [insertCorner])⟩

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
    simp [insertCorner, hp]
  rw [vertex_nat, vertex_nat, hlen]
  rcases hn.lt_or_eq with h | rfl
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, hp]
    cases j with
    | zero => omega
    | succ j => rfl
  · simp [insertCorner, hp]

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

/-- On the subdivided edge, the new parameter traverses each half in one unit of time. -/
private theorem midpoint_curve {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) {s : ℝ} (hs : s ∈ Icc 0 2) :
    plCurve (insertCorner a (midpoint ℝ a b) b tail).vertices s =
      plCurve P.vertices (s/2) := by
  rw [first_edge hp (s := s/2) (by constructor <;> linarith [hs.1, hs.2])]
  rcases le_total s 1 with h | h
  · rw [first_edge (P := insertCorner a (midpoint ℝ a b) b tail) rfl ⟨hs.1,h⟩]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  · rw [second_edge a (midpoint ℝ a b) b tail ⟨h,hs.2⟩]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module

private theorem midpoint_image {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) :
    (insertCorner a (midpoint ℝ a b) b tail).image = P.image := by
  let M := insertCorner a (midpoint ℝ a b) b tail
  have hlen : (M.vertices.length : ℝ) = P.vertices.length + 1 := by
    simp [M, insertCorner, hp]
  have hn : (2 : ℝ) < P.vertices.length := by exact_mod_cast P.three_le
  change M.image = P.image
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_or_gt s 2 with h | h
    · exact ⟨s/2, ⟨by linarith [hs.1], by linarith⟩, (midpoint_curve hp ⟨hs.1,h⟩).symm⟩
    · have htail : s-1 ∈ Ico 1 (P.vertices.length : ℝ) :=
        ⟨by linarith, by linarith [hs.2]⟩
      refine ⟨s-1, ⟨by linarith, htail.2⟩, ?_⟩
      simpa [M] using (tail_curve hp (midpoint ℝ a b) htail).symm
  · rintro ⟨s, hs, rfl⟩
    rcases le_or_gt s 1 with h | h
    · refine ⟨2*s, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
      simpa [M] using midpoint_curve hp (s := 2*s) ⟨by linarith [hs.1], by linarith⟩
    · exact ⟨s+1, ⟨by linarith, by linarith [hs.2]⟩,
        tail_curve hp (midpoint ℝ a b) ⟨h.le,hs.2⟩⟩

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
    simp [M, insertCorner, hp]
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

/-- Subdivide the base at its midpoint, then move that vertex linearly to the apex.
The positive corner functional at the final apex is increasing throughout this motion. -/
theorem vertexMoves_of_triangleExpansion {P Q : PLKnot} (hp : P.IsSimple) (hq : Q.IsSimple)
    (h : TriangleExpansion P Q) : Relation.EqvGen VertexStep P Q := by
  obtain ⟨a,b,c,tail,hP,hQ,hclear⟩ := h
  have hQ' : Q = insertCorner a c b tail := by cases Q; cases hQ; rfl
  subst Q
  let D := convexHull ℝ ({a,b,c} : Set R3)
  have hD : Convex ℝ D := convex_convexHull ..
  have ha : a ∈ D := subset_convexHull _ _ (by simp)
  have hb : b ∈ D := subset_convexHull _ _ (by simp)
  have hc : c ∈ D := subset_convexHull _ _ (by simp)
  let d := midpoint ℝ a b
  let x (t : unitInterval) := AffineMap.lineMap d c (t : ℝ)
  let V (t : unitInterval) := insertCorner a (x t) b tail
  have h₀ : x 0 = d := by simp [x]
  have h₁ : x 1 = c := by simp [x]
  obtain ⟨L,m,hm,hl,hr⟩ := positive_corner _ hq 1
  obtain ⟨va,vc,vb⟩ := first_vertices a c b tail
  simp [edgeVelocity, va, vc, vb] at hl hr
  have hd : L d = (L a + L b)/2 := by simp [d, midpoint_eq_smul_add]; ring
  have hx (t : unitInterval) :
      L (x t) = (1 - t.val) * L d + t.val * L c := by
    simp [x,AffineMap.lineMap_apply_module]
  have hsimple (t : unitInterval) : (V t).IsSimple := by
    have hta := t.property.1
    have htb := t.property.2
    have hlm : m ≤ L d - L a := by linarith
    have hrm : m ≤ L b - L d := by linarith
    apply simple_insertCorner hP hp hD ha (hD.lineMap_mem (hD.midpoint_mem ha hb) hc t.property)
      hb hclear L m hm
    · rw [map_sub, hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hlm),
        mul_nonneg hta (sub_nonneg.mpr hl.le)]
    · rw [map_sub, hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hrm),
        mul_nonneg hta (sub_nonneg.mpr hr.le)]
  have hxcont : Continuous x := by
    simp only [x, AffineMap.lineMap_apply_module]
    fun_prop
  have hlast : V 1 = insertCorner a c b tail := by simp [V,h₁]
  refine .trans _ (V 0) _ (.rel _ _ ⟨hp,hsimple 0, Or.inl ?_⟩)
    (.rel _ _ ⟨hsimple 0,hq, Or.inr ⟨V,rfl,hlast,fun t => ⟨hsimple t,rfl⟩,?_⟩⟩)
  · simpa [V, h₀, d] using (midpoint_image hP).symm
  · rintro ⟨i,_⟩
    cases i with
    | zero => exact continuous_const
    | succ i =>
      cases i with
      | zero => exact hxcont
      | succ i => exact continuous_const (X := unitInterval) (y := (b :: tail).getD i 0)

/-- Lift an equivalence of images to polygonal presentations. The two presentations
chosen by consecutive moves at a common image may have different vertex counts. -/
theorem vertexMoves_of_triangleMoves {P Q : PLKnot} (hP : P.IsSimple) (hQ : Q.IsSimple)
    (h : Relation.EqvGen TriangleMove P.image Q.image) : Relation.EqvGen VertexStep P Q := by
  classical
  let existsRep (S : Set R3) := ∃ X : PLKnot, X.IsSimple ∧ X.image = S
  let rep (S : Set R3) : PLKnot := if h : existsRep S then h.choose else P
  have spec {S : Set R3} (h : existsRep S) : (rep S).IsSimple ∧ (rep S).image = S := by
    simpa [rep, h] using h.choose_spec
  have same {X : PLKnot} (hX : X.IsSimple) :
      Relation.EqvGen VertexStep X (rep X.image) := by
    obtain ⟨hr,heq⟩ := spec (S := X.image) ⟨X,hX,rfl⟩
    exact .rel _ _ ⟨hX,hr,Or.inl heq.symm⟩
  have lift {S U : Set R3} (h : Relation.EqvGen TriangleMove S U) :
      Relation.EqvGen VertexStep (rep S) (rep U) := by
    induction h with
    | rel S U h =>
      obtain ⟨X,Y,hx,hy,rfl,rfl,step⟩ := h
      exact .trans _ X _ (.symm _ _ (same hx))
        (.trans _ Y _ (vertexMoves_of_triangleExpansion hx hy step) (same hy))
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ (same hP) (.trans _ _ _ (lift h) (.symm _ _ (same hQ)))

end Submission.Obl.Piccirillo__vertexMovesOfTopEquivalence
