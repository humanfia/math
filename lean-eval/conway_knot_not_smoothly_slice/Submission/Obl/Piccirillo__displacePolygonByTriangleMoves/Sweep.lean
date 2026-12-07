import Submission.Lib.PolygonMotion
import Submission.Lib.PolygonalMoves
import Submission.Lib.PolygonPresentations
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves.Insert

open LeanEval.KnotTheory Function Set
open Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves Submission.Lib.PolygonPresentations
open scoped Pointwise

namespace Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

private theorem cyclic_vertices (P : PLKnot) (k : ℕ) :
    (cyclic P k).vertices = P.vertices.rotate k := rfl

private theorem affine_vertices (P : PLKnot) (A : R3 →ᵃ[ℝ] R3) :
    (mapPolygon A P).vertices = P.vertices.map A := rfl

/-- Corresponding vertices lie on the same vertical fibers of a translation strip. -/
structure Lifted (P U : PLKnot) (v : R3) : Prop where
  length_eq : U.vertices.length = P.vertices.length
  vertex_eq : ∀ i : ℤ, ∃ t : unitInterval, vertex U i = vertex P i + t.val • v

theorem Lifted.eval {P U : PLKnot} {v : R3} (h : Lifted P U v) (s : ℝ) :
    ∃ t : unitInterval, plCurve U.vertices s = plCurve P.vertices s + t.val • v := by
  obtain ⟨a,ha⟩ := h.vertex_eq ⌊s⌋
  obtain ⟨b,hb⟩ := h.vertex_eq (⌊s⌋+1)
  have hs : Int.fract s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨⟨AffineMap.lineMap a.val b.val (Int.fract s),
    (convex_Icc (0:ℝ) 1).lineMap_mem a.2 b.2 hs⟩,?_⟩
  rw [pl_floor,pl_floor]
  simp only [edgeVelocity, ha, hb, AffineMap.lineMap_apply_module, smul_eq_mul]
  module

theorem Lifted.simple {P U : PLKnot} {v : R3} (h : Lifted P U v) (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v)) :
    U.IsSimple := by
  intro s t hs ht he
  rw [h.length_eq] at hs ht
  obtain ⟨a,ha⟩ := h.eval s
  obtain ⟨b,hb⟩ := h.eval t
  have eq := hi (a₁ := (⟨_,⟨s,hs,rfl⟩⟩,a)) (a₂ := (⟨_,⟨t,ht,rfl⟩⟩,b)) (ha.symm.trans (he.trans hb))
  exact hp _ _ hs ht (congrArg (fun z : P.image × unitInterval => z.1.val) eq)

def firstTile (P : PLKnot) (v : R3) :=
  segment ℝ (vertex P 0) (vertex P 1) + segment ℝ (0 : R3) v

theorem Lifted.avoids_firstTile {P U : PLKnot} {v : R3} (h : Lifted P U v) (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v))
    {s : ℝ} (hs : s ∈ Ioo 1 (U.vertices.length:ℝ)) :
    plCurve U.vertices s ∉ firstTile P v := by
  rw [h.length_eq] at hs
  obtain ⟨b,hb⟩ := h.eval s
  rintro ⟨z,hz,w,hw,he⟩
  rw [segment_eq_image_lineMap] at hz hw
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨a,ha,rfl⟩ := hw
  have ht' : t ∈ Ico 0 (P.vertices.length:ℝ) := by
    have hn : (2:ℝ) < P.vertices.length := by exact_mod_cast P.three_le
    exact ⟨ht.1,by linarith [ht.2]⟩
  have hs' : s ∈ Ico 0 (P.vertices.length:ℝ) := ⟨by linarith [hs.1],hs.2⟩
  have hbase : AffineMap.lineMap (vertex P 0) (vertex P 1) t = plCurve P.vertices t := by
    rw [pl_edge P 0 t (by simpa using ht)]
    simp [AffineMap.lineMap_apply, edgeVelocity, add_comm]
  rw [hbase, AffineMap.lineMap_apply_module, smul_zero, zero_add, hb] at he
  have eq := hi (a₁ := (⟨_,⟨t,ht',rfl⟩⟩,⟨a,ha⟩)) (a₂ := (⟨_,⟨s,hs',rfl⟩⟩,b)) he
  have := hp _ _ ht' hs' (congrArg (fun z : P.image × unitInterval => z.1.val) eq)
  linarith [ht.2, hs.1]

theorem Lifted.clear_triangle {P U : PLKnot} {v : R3} (h : Lifted P U v) (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v))
    {a b c : R3} (ha : a ∈ firstTile P v) (hb : b ∈ firstTile P v) (hc : c ∈ firstTile P v)
    {s : ℝ} (hs : s ∈ Ioo 1 (U.vertices.length:ℝ)) :
    plCurve U.vertices s ∉ convexHull ℝ ({a,b,c} : Set R3) := by
  apply fun hmem => h.avoids_firstTile hp hi hs (convexHull_min ?_ ?_ hmem)
  · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha (And.intro hb hc)
  · exact (convex_segment ..).add (convex_segment ..)

private theorem cyclic_vertex (P : PLKnot) (k : ℕ) (j : ℤ) :
    vertex (cyclic P k) j = vertex P (j+k) := by
  simpa [pl_floor] using curve_cyclic P k (j : ℝ)

theorem Lifted.cyclic {P U : PLKnot} {v : R3} (h : Lifted P U v) (k : ℕ) :
    Lifted (Submission.Lib.PolygonPresentations.cyclic P k) (Submission.Lib.PolygonPresentations.cyclic U k) v := by
  constructor
  · simpa [cyclic_vertices] using h.length_eq
  · intro j
    simpa only [cyclic_vertex] using h.vertex_eq (j+k)

private theorem firstPair {P : PLKnot} {a b : R3} {tail : List R3}
    (h : P.vertices = a :: b :: tail) : vertex P 0 = a ∧ vertex P 1 = b := by
  have hv (i : ℕ) (hi : i < P.vertices.length) :
      vertex P i = (a :: b :: tail).getD i 0 := by
    simp only [vertex, ← Int.natCast_emod, Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt hi, h]
  exact ⟨hv 0 (by simp [h]),hv 1 (by simp [h])⟩

private theorem over_firstTile {P : PLKnot} {v z : R3}
    (h : z ∈ segment ℝ (vertex P 0) (vertex P 1)) (a : unitInterval) :
    z+a.val • v ∈ firstTile P v := by
  exact add_mem_add h (by simpa [AffineMap.lineMap_apply_module] using
    (lineMap_mem_segment ℝ (0:R3) v a.2))

/-- An edge arriving at a new height over the second vertex followed by a nonconstant
vertical edge cannot retrace. Identify base parameters using the embedded strip. -/
private theorem no_retrace {P : PLKnot} {v : R3} (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v))
    {a b c : R3} (ha : ∃ t : unitInterval, a = vertex P 0+t.val • v)
    (hb : ∃ t : unitInterval, b = vertex P 1+t.val • v)
    (hc : ∃ t : unitInterval, c = vertex P 1+t.val • v) (hne : b ≠ c) :
    0 ∉ segment ℝ (c-a) (b-c) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  rintro ⟨u,t,hu,ht,hsum,hzero⟩
  have hu' : 1-u ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  let h₁ : unitInterval := ⟨AffineMap.lineMap x.val z.val (1-u),
    (convex_Icc (0:ℝ) 1).lineMap_mem x.2 z.2 hu'⟩
  let h₂ : unitInterval := ⟨AffineMap.lineMap z.val y.val t,
    (convex_Icc (0:ℝ) 1).lineMap_mem z.2 y.2 ht'⟩
  have e : plCurve P.vertices (1-u) + h₁.val • v = plCurve P.vertices 1 + h₂.val • v := by
    rw [pl_edge P 0 (1-u) (by simpa using hu'), pl_edge P 1 1 (by norm_num)]
    simp only [h₁,h₂,edgeVelocity, AffineMap.lineMap_apply_module, smul_eq_mul] 
    norm_num
    rw [hx,hy,hz] at hzero
    linear_combination (norm := module) -hzero
  have hn : (2:ℝ) < P.vertices.length := by exact_mod_cast P.three_le
  have hm₁ : 1-u ∈ Ico 0 (P.vertices.length:ℝ) := ⟨hu'.1,by linarith [hu'.2]⟩
  have hm₂ : (1:ℝ) ∈ Ico 0 (P.vertices.length:ℝ) := ⟨by norm_num,by linarith⟩
  have H := hi (a₁ := (⟨_,⟨1-u,hm₁,rfl⟩⟩,h₁)) (a₂ := (⟨_,⟨1,hm₂,rfl⟩⟩,h₂)) e
  have hpar := hp _ _ hm₁ hm₂ (congrArg (fun p : P.image × unitInterval => p.1.val) H)
  rw [show u = 0 by linarith,show t = 1 by linarith] at hzero
  exact hne (sub_eq_zero.mp (by simpa using hzero))

/-- Change the height of the second vertex by expanding over the preceding edge and
contracting over the following one. The intermediate polygon contains the vertical edge. -/
theorem vertex_height_change {P U W : PLKnot} {v : R3} (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v))
    (hU : Lifted P U v) (hW : Lifted P W v)
    {a b b' c : R3} {tail : List R3}
    (hu : U.vertices = a :: b :: c :: tail) (hw : W.vertices = a :: b' :: c :: tail) :
    Relation.EqvGen TriangleMove U.image W.image := by
  by_cases hbb : b = b'
  · have he : U = W := by cases U; cases W; congr 1; exact hu.trans (hbb ▸ hw.symm)
    rw [he]
    exact .refl _
  let M : PLKnot := ⟨a :: b' :: b :: c :: tail,by simp⟩
  have hu' := firstPair hu
  have hw' := firstPair hw
  have h₀ := hU.vertex_eq 0
  have h₁ := hU.vertex_eq 1
  have h₁' := hW.vertex_eq 1
  rw [hu'.1] at h₀
  rw [hu'.2] at h₁
  rw [hw'.2] at h₁'
  have mem {Q R : PLKnot} (h : Lifted Q R v) :
      vertex R 0 ∈ firstTile Q v ∧ vertex R 1 ∈ firstTile Q v := by
    obtain ⟨t,ht⟩ := h.vertex_eq 0
    obtain ⟨s,hs⟩ := h.vertex_eq 1
    exact ⟨ht ▸ over_firstTile (left_mem_segment ..) t, hs ▸ over_firstTile (right_mem_segment ..) s⟩
  have hclear {s : ℝ} := hU.clear_triangle (s := s) hp hi (hu'.1 ▸ (mem hU).1) (hu'.2 ▸ (mem hU).2)
    (hw'.2 ▸ (mem hW).2)
  have hm : M.IsSimple := simple_expansion (hU.simple hp hi) hu rfl
    (fun s hs => hclear hs) (no_retrace hp hi h₀ h₁ h₁' hbb)
  have hfirst : TriangleMove U.image M.image := ⟨U,M,hU.simple hp hi,hm,rfl,rfl,
    a,b,b',c::tail,hu,rfl,fun s hs => hclear hs⟩
  have hwr : (cyclic W 1).vertices = b' :: c :: (tail ++ [a]) := by
    simp [cyclic_vertices,hw,List.rotate_cons_succ]
  have hur : (cyclic U 1).vertices = b :: c :: (tail ++ [a]) := by
    simp [cyclic_vertices,hu,List.rotate_cons_succ]
  have hmr : (cyclic M 1).vertices = b' :: b :: c :: (tail ++ [a]) := by
    change (a :: b' :: b :: c :: tail).rotate 1 = _
    simp [List.rotate_cons_succ]
  have hir : Injective (fun p : (cyclic P 1).image × unitInterval => p.1.val + p.2.val • v) := by
    revert hi
    rw [cyclic_image]
    exact id
  have hlast : TriangleMove W.image M.image :=
    ⟨cyclic W 1,cyclic M 1,cyclic_simple (hW.simple hp hi) 1,cyclic_simple hm 1,
      cyclic_image ..,cyclic_image ..,b',c,b,tail ++ [a],hwr,hmr,fun s hs =>
        (hW.cyclic 1).clear_triangle (cyclic_simple hp 1) hir
          ((firstPair hwr).1 ▸ (mem (hW.cyclic 1)).1) ((firstPair hwr).2 ▸ (mem (hW.cyclic 1)).2)
          ((firstPair hur).1 ▸ (mem (hU.cyclic 1)).1) hs⟩
  exact .trans _ _ _ (.rel _ _ hfirst) (.symm _ _ (.rel _ _ hlast))

private theorem three_vertices (P : PLKnot) :
    ∃ (a b c : R3) (tail : List R3), P.vertices = a :: b :: c :: tail := by
  obtain ⟨l,h⟩ := P
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l => exact ⟨a,b,c,l,rfl⟩

/-- Rotate the changed vertex into the second position, including when it was the
first or last entry of a list. -/
theorem vertex_height_change_at {P U W : PLKnot} {v : R3} (hp : P.IsSimple)
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v))
    (hU : Lifted P U v) (hW : Lifted P W v) (j : Fin P.vertices.length)
    (hrest : ∀ i : ℕ, i ≠ j.val → U.vertices[i]? = W.vertices[i]?) :
    Relation.EqvGen TriangleMove U.image W.image := by
  let n := P.vertices.length
  have hn : 3 ≤ n := P.three_le
  let : NeZero n := ⟨by omega⟩
  let k : Fin n := j-1
  have hrot (i : ℕ) (hne : i ≠ 1) : (cyclic U k.val).vertices[i]? = (cyclic W k.val).vertices[i]? := by
    change (U.vertices.rotate k.val)[i]? = (W.vertices.rotate k.val)[i]?
    by_cases h : i < n
    · have hu : i < U.vertices.length := hU.length_eq.symm ▸ h
      have hw : i < W.vertices.length := hW.length_eq.symm ▸ h
      rw [List.getElem?_rotate hu,List.getElem?_rotate hw,hU.length_eq,hW.length_eq]
      apply hrest _
      intro he
      have e : (⟨i,h⟩ : Fin n)+k = j := Fin.ext he
      have e' : (1:Fin n)+k = j := by dsimp [k]; abel
      have es := congrArg Fin.val (add_right_cancel (e.trans e'.symm))
      exact hne (es.trans ((Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))))
    · rw [List.getElem?_eq_none (by simp only [List.length_rotate,hU.length_eq]; omega),
          List.getElem?_eq_none (by simp only [List.length_rotate,hW.length_eq]; omega)]
  obtain ⟨a,b,c,l,hu⟩ := three_vertices (cyclic U k.val)
  obtain ⟨a',b',c',l',hw⟩ := three_vertices (cyclic W k.val)
  have ha : a = a' := by simpa [hu,hw] using hrot 0 (by decide)
  have hc : c = c' := by simpa [hu,hw] using hrot 2 (by decide)
  have hl : l = l' := by
    apply List.ext_getElem?
    intro i
    simpa only [hu,hw,List.getElem?_cons_succ] using hrot (i+3) (by omega)
  subst a' c' l'
  have hinj : Injective (fun p : (cyclic P k.val).image × unitInterval => p.1.val + p.2.val • v) := by
    revert hi
    rw [cyclic_image]
    exact id
  simpa only [cyclic_image] using vertex_height_change (cyclic_simple hp k.val) hinj
    (hU.cyclic k.val) (hW.cyclic k.val) hu hw

private def liftPrefix (P : PLKnot) (v : R3) (k : ℕ) : PLKnot :=
  ⟨List.ofFn (fun i : Fin P.vertices.length => P.vertices[i.val] + if i.val < k then v else 0),
   by simpa using P.three_le⟩

private theorem liftPrefix_vertices (P : PLKnot) (v : R3) (k : ℕ) :
    (liftPrefix P v k).vertices = List.ofFn (fun i : Fin P.vertices.length =>
      P.vertices[i.val] + if i.val < k then v else 0) := rfl

private theorem prefix_lifted (P : PLKnot) (v : R3) (k : ℕ) : Lifted P (liftPrefix P v k) v := by
  have hl : (liftPrefix P v k).vertices.length = P.vertices.length := by simp [liftPrefix_vertices]
  refine ⟨hl,?_⟩
  intro i
  let j := (i % (P.vertices.length:ℤ)).toNat
  have hlen : (0:ℤ) < P.vertices.length := by have := P.three_le; omega
  have hj : j < P.vertices.length := by
    have := Int.emod_nonneg i hlen.ne'
    have := Int.emod_lt_of_pos i hlen
    dsimp [j]; omega
  simp only [vertex, hl]
  change ∃ t : unitInterval, (liftPrefix P v k).vertices.getD j 0 = P.vertices.getD j 0 + t.val • v
  by_cases hk : j < k
  · refine ⟨1,?_⟩
    simp [liftPrefix_vertices, List.getD_eq_getElem?_getD,hj,hk]
  · refine ⟨0,?_⟩
    simp [liftPrefix_vertices, List.getD_eq_getElem?_getD,hj,hk]

private theorem knot_ext {P Q : PLKnot} (h : P.vertices = Q.vertices) : P = Q := by
  cases P; cases Q; congr 1

/-- Sweep an embedded translation strip by moving its vertices in cyclic order. -/
theorem translate_by_triangles (P : PLKnot) (hp : P.IsSimple) {v : R3}
    (hi : Injective (fun p : P.image × unitInterval => p.1.val + p.2.val • v)) :
    Relation.EqvGen TriangleMove P.image ((fun x : R3 => x+v) '' P.image) := by
  have hz : liftPrefix P v 0 = P := by
    have hl : (liftPrefix P v 0).vertices = P.vertices := by
      apply List.ext_getElem (by simp [liftPrefix_vertices])
      intro i h1 h2
      simp [liftPrefix_vertices]
    exact knot_ext hl
  have steps (k : ℕ) (hk : k ≤ P.vertices.length) :
      Relation.EqvGen TriangleMove P.image (liftPrefix P v k).image := by
    induction k with
    | zero => rw [hz]; exact .refl _
    | succ k ih =>
      refine .trans _ _ _ (ih (by omega)) (vertex_height_change_at hp hi (prefix_lifted P v k)
        (prefix_lifted P v (k+1)) ⟨k,hk⟩ ?_)
      intro i hne
      have ht : i < k+1 ↔ i < k := by change i ≠ k at hne; omega
      simp only [liftPrefix_vertices,List.getElem?_ofFn,ht]
  let A := (AffineEquiv.constVAdd ℝ R3 v).toAffineMap
  have he : (liftPrefix P v P.vertices.length).vertices = (mapPolygon A P).vertices := by
    apply List.ext_getElem (by simp [liftPrefix_vertices,affine_vertices])
    intro i h₁ h₂
    simp [liftPrefix_vertices,affine_vertices,A,add_comm]
  have he' : liftPrefix P v P.vertices.length = mapPolygon A P := by
    exact knot_ext he
  have h := steps P.vertices.length le_rfl
  rw [he',mapPolygon_image] at h
  simpa [A, add_comm] using h

end Submission.Obl.Piccirillo__displacePolygonByTriangleMoves
