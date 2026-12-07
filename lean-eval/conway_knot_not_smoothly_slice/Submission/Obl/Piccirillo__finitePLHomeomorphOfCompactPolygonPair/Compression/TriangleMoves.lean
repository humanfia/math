-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TriangleMoves.lean.
import Submission.Lib.PolygonMotion
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves.Insert
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Expansion

open LeanEval.KnotTheory Set
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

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
  have h (i : ℕ) (hi : i ≤ 2) : i < (insertCorner a x b tail).vertices.length := by
    change i < (a :: x :: b :: tail).length
    simp only [List.length_cons]
    omega
  exact ⟨hv 0 (h 0 (by decide)), hv 1 (h 1 (by decide)), hv 2 (h 2 (by decide))⟩

private theorem midpoint_image {P : PLKnot} {a b : R3} {tail : List R3}
    (hp : P.vertices = a :: b :: tail) :
    (insertCorner a (midpoint ℝ a b) b tail).image = P.image := by
  rw [image_eq_trace, image_eq_trace P, hp]
  let d := midpoint ℝ a b
  change trace ([a,d] ++ b :: tail) a = trace ([a] ++ b :: tail) a
  rw [trace_append, trace_append [a], List.headD_cons, trace_two, trace_single]
  exact congrArg (· ∪ trace (b :: tail) a) (split_side (midpoint_mem_segment a b))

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
    have hxD : x t ∈ D := hD.lineMap_mem (hD.midpoint_mem ha hb) hc t.property
    have hsub : convexHull ℝ ({a,b,x t} : Set R3) ⊆ D :=
      convexHull_min (by simpa only [insert_subset_iff, singleton_subset_iff] using
        (show a ∈ D ∧ b ∈ D ∧ x t ∈ D from ⟨ha,hb,hxD⟩)) hD
    apply Piccirillo__displacePolygonByTriangleMoves.simple_expansion hp hP rfl
      (fun s hs hsD => hclear s hs (hsub hsD))
    have hleft : m ≤ L (x t - a) := by
      rw [map_sub, hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hlm),
        mul_nonneg hta (sub_nonneg.mpr hl.le)]
    have hright : m ≤ L (b - x t) := by
      rw [map_sub, hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hrm),
        mul_nonneg hta (sub_nonneg.mpr hr.le)]
    rintro ⟨p,q,hp',hq',hpq,heq⟩
    have he := congrArg L heq
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at he
    nlinarith only [mul_nonneg hp' (sub_nonneg.mpr hleft),
      mul_nonneg hq' (sub_nonneg.mpr hright), congrArg (· * m) hpq, hm, he]
  have hxcont : Continuous x := by
    simp only [x, AffineMap.lineMap_apply_module]
    fun_prop
  have hlast : V 1 = insertCorner a c b tail := congrArg (fun y => insertCorner a y b tail) h₁
  refine .trans _ (V 0) _ (.rel _ _ ⟨hp,hsimple 0, Or.inl ?_⟩)
    (.rel _ _ ⟨hsimple 0,hq, Or.inr ⟨V,rfl,hlast,fun t => ⟨hsimple t,rfl⟩,?_⟩⟩)
  · have eq : V 0 = insertCorner a d b tail := congrArg (fun y => insertCorner a y b tail) h₀
    exact (midpoint_image hP).symm.trans (congrArg PLKnot.image eq.symm)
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

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
