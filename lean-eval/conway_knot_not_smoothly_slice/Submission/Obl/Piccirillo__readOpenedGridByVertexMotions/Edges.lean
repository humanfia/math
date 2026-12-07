import Submission.Lib.GridReturnMarks
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgeLists
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Polygon

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory Set Function Equiv
open Submission.Lib.GridReturnMarks Submission.Lib.OrientedPolygonMoves
open Submission.Lib.BraidCircuits Submission.Lib.BraidBands
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
open Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary (polygonEdge pl_on_side)
open scoped unitInterval

noncomputable section

abbrev Track := I → R3
abbrev MovingEdge := Track × Track

def mix {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) (u : ℝ) : V :=
  (1 - u) • a + u • b

@[simp] theorem mix_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    mix a b 0 = a := by simp [mix]

@[simp] theorem mix_one {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    mix a b 1 = b := by simp [mix]

@[simp] theorem mix_self {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V) (u : ℝ) :
    mix a a u = a := by rw [mix, ← add_smul]; simp

def edgePoint (e : MovingEdge) (t : I) (u : ℝ) := mix (e.1 t) (e.2 t) u

def edgeUnion (E : Multiset MovingEdge) (t : I) : Set R3 :=
  ⋃ e ∈ E, segment ℝ (e.1 t) (e.2 t)

def EdgeInjective (E : Multiset MovingEdge) : Prop :=
  ∀ t, ∀ e ∈ E, ∀ f ∈ E, ∀ u ∈ Ico (0:ℝ) 1, ∀ v ∈ Ico (0:ℝ) 1,
    edgePoint e t u = edgePoint f t v → e = f ∧ u = v

theorem mem_edgeUnion {E : Multiset MovingEdge} {t : I} {x : R3} :
    x ∈ edgeUnion E t ↔ ∃ e ∈ E, ∃ u ∈ Icc (0:ℝ) 1, edgePoint e t u = x := by
  simp only [edgeUnion, mem_iUnion, exists_prop, segment_eq_image_lineMap,
    mem_image, AffineMap.lineMap_apply_module, edgePoint, mix]

/-- Read an edge in a polygon specified by a cyclic list of labels. -/
theorem on_label {α : Type*} {es : List α} (a b : α → R3) (x : R3)
    (h : Follows a b x es x) (P : PLKnot) (hp : P.vertices = es.map a)
    (k : Fin es.length) (u : I) :
    plCurve P.vertices (k.val + u) = mix (a es[k.val]) (b es[k.val]) u := by
  have hl : P.vertices.length = es.length := by simp [hp]
  let j : Fin P.vertices.length := ⟨k.val, by simpa only [hl] using k.isLt⟩
  have hr : (es.map a).rotate 1 = es.map b := by
    cases es with
    | nil => rfl
    | cons e l =>
      change x :: b e :: l.map b = a e :: (l.map a ++ [x]) at h
      obtain ⟨rfl, h⟩ := List.cons.inj h
      simpa using h.symm
  have hv := List.getElem_of_eq hr (i := k.val) (by simpa using k.isLt)
  have hs : (polygonEdge P j).1 = a es[k.val] := by simp [polygonEdge, j, hp]
  have hd : (polygonEdge P j).2 = b es[k.val] := by
    simpa only [polygonEdge, Piccirillo__differenceFillingsOfPolygonBoundary.nextVertex, j, hp,
      List.length_map, List.getElem_rotate, List.getElem_map] using hv
  rw [show (k.val : ℝ) = j.val from rfl, pl_on_side, Path.segment_apply,
    AffineMap.lineMap_apply_module, hs, hd]
  rfl

theorem decompose_clock {n : ℕ} {s : ℝ} (hs : s ∈ Ico (0:ℝ) n) :
    ∃ k : Fin n, ∃ u : I, (u:ℝ) < 1 ∧ s = k.val + u := by
  let k : Fin n := ⟨⌊s⌋₊, (Nat.floor_lt hs.1).mpr hs.2⟩
  have hu : s - k.val < 1 := by dsimp [k]; linarith [Nat.lt_floor_add_one s]
  exact ⟨k, ⟨s-k.val, sub_nonneg.mpr (Nat.floor_le hs.1), hu.le⟩, hu, by simp⟩

/-- The image of a polygon with a closed list of labels is the union of its closed edges. -/
theorem image_labels {α : Type*} {es : List α} {a b : α → R3} {x : R3}
    (h : Follows a b x es x) (P : PLKnot) (hp : P.vertices = es.map a) :
    P.image = ⋃ e ∈ es, segment ℝ (a e) (b e) := by
  have hl : P.vertices.length = es.length := by simp [hp]
  ext z
  simp only [mem_iUnion, segment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [hl] at hs
    obtain ⟨k,u,_,rfl⟩ := decompose_clock hs
    exact ⟨_, List.getElem_mem k.isLt, u, u.2, (on_label a b x h P hp k u).symm⟩
  · rintro ⟨e, he, u, hu, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    rw [Submission.Lib.PolygonPresentations.image_eq_range_curve]
    exact ⟨k + u, on_label a b x h P hp ⟨k,hk⟩ ⟨u,hu⟩⟩

theorem loop_at_label {α : Type*} {es : List α} {a b : α → R3} {x : R3}
    (h : Follows a b x es x) (P : PLKnot) (hp : P.vertices = es.map a)
    (k : Fin es.length) (u : I) :
    loop P ((k.val + u) / es.length) = mix (a es[k.val]) (b es[k.val]) u := by
  have hn : (es.length : ℝ) ≠ 0 := by exact_mod_cast (by have := k.isLt; omega : es.length ≠ 0)
  change plCurve _ (_ * _) = _
  rw [show P.vertices.length = es.length by simp [hp], div_mul_cancel₀ _ hn]
  exact on_label a b x h P hp k u

/-- Balance of the endpoint lists supplies the successor permutation. Its orbits
give a fixed choice of polygons for the entire motion. -/
theorem motion_of_edges {ι : Type} (E : Multiset MovingEdge)
    (balance : E.map Prod.fst = E.map Prod.snd)
    (cont : ∀ e ∈ E, Continuous e.1)
    (inj : EdgeInjective E) (A B : MarkedCarrier ι)
    (h₀ : edgeUnion E 0 = A.carrier) (h₁ : edgeUnion E 1 = B.carrier)
    (marks : ∀ k, ∃ e ∈ E, ∃ u : I,
      edgePoint e 0 u = A.mark k ∧ edgePoint e 1 u = B.mark k) :
    VertexMotion A B := by
  classical
  let F := E.toFinset
  let lab := (Fintype.equivFin F).symm
  let e (i : Fin (Fintype.card F)) : MovingEdge := (lab i).val
  have emem i : e i ∈ E := Multiset.mem_toFinset.mp (lab i).property
  have onto {v : MovingEdge} (hv : v ∈ E) : ∃ i, e i = v :=
    ⟨lab.symm ⟨v,Multiset.mem_toFinset.mpr hv⟩, by simp [e]⟩
  have ei : Injective e := Subtype.val_injective.comp lab.injective
  have startinj : Injective (fun i => (e i).1) := by
    intro i j he
    exact ei ((inj 0 _ (emem i) _ (emem j) 0 (by simp) 0 (by simp)
      (by simpa [edgePoint] using congrFun he 0)).1)
  have ran : range (fun i => (e i).1) = range (fun i => (e i).2) := by
    have h (f : MovingEdge → Track) : range (fun i => f (e i)) = {x | x ∈ E.map f} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact Multiset.mem_map.mpr ⟨e i, emem i, rfl⟩
      · intro hx
        obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨i,rfl⟩ := onto hv
        exact mem_range_self i
    rw [h Prod.fst, h Prod.snd, balance]
  choose succ hsucc using fun i => (ran ▸ mem_range_self i :
    (e i).2 ∈ range (fun j => (e j).1))
  have sur : Surjective succ := by
    intro j
    obtain ⟨i,hi⟩ := (ran ▸ mem_range_self j : (e j).1 ∈ range (fun i => (e i).2))
    exact ⟨i, startinj ((hsucc i).trans hi)⟩
  let p := Equiv.ofBijective succ ((Finite.surjective_iff_bijective).mp sur)
  have step (i) : (e (p i)).1 = (e i).2 := hsucc i
  have pointInj (t i j u v) (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1)
      (he : edgePoint (e i) t u = edgePoint (e j) t v) : i = j ∧ u = v :=
    (inj t _ (emem i) _ (emem j) u hu v hv he).imp (fun h => ei h) id
  have ne₁ (i) : p i ≠ i := by
    intro he
    have h := step i
    rw [he] at h
    have := (pointInj 0 i i 0 (1/2) (by norm_num) (by norm_num)
      (by simp [edgePoint, ← h])).2
    norm_num at this
  have ne₂ (i) : p (p i) ≠ i := by
    intro he
    have h := step (p i)
    rw [he] at h
    apply ne₁ i
    exact (pointInj 0 (p i) i (1/2) (1/2) (by norm_num) (by norm_num)
      (by rw [edgePoint, edgePoint, ← h, step i]; unfold mix; norm_num; abel)).1
  let es (q : Orbits p) := orbitStrands p q.out
  have length (q : Orbits p) : 3 ≤ (es q).length := by
    let i := q.out
    have h : ({i, p i, p (p i)} : Finset _) ⊆ (es q).toFinset := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      apply List.mem_toFinset.mpr
      apply mem_orbitStrands_iff.mpr
      rcases hj with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact (Equiv.Perm.SameCycle.refl p i).apply_right
      · exact (Equiv.Perm.SameCycle.refl p i).apply_right.apply_right
    have hh := Finset.card_le_card h
    simpa [Ne.symm (ne₁ i), Ne.symm (ne₂ i), Ne.symm (ne₁ (p i)),
      List.toFinset_card_of_nodup (orbitStrands_nodup p q.out), es] using hh
  let a t i := (e i).1 t
  let b t i := (e i).2 t
  let P (t : I) (q : Orbits p) : PLKnot :=
    ⟨(es q).map (a t), by simpa using length q⟩
  have follows (t : I) (q : Orbits p) : Follows (a t) (b t) (a t q.out) (es q) (a t q.out) := by
    have hh := congrArg (List.map (a t)) (orbit_follows p q.out)
    simpa [Follows, List.map_map, Function.comp_def, es, a, b, step] using hh
  have occ {i} {q : Orbits p} (hi : i ∈ es q) : orbit p i = q :=
    (Quotient.sound (s := Equiv.Perm.SameCycle.setoid p) (mem_orbitStrands_iff.mp hi)).symm.trans
      (Quotient.out_eq q)
  have covers i : i ∈ es (orbit p i) :=
    mem_orbitStrands_iff.mpr (Quotient.exact (Quotient.out_eq (orbit p i)))
  have sample (t : I) (q : Orbits p) (s : ℝ) (hs : s ∈ Ico (0:ℝ) (P t q).vertices.length) :
      ∃ k : Fin (es q).length, ∃ u : I, (u:ℝ) < 1 ∧ s = k.val + u ∧
        plCurve (P t q).vertices s = edgePoint (e (es q)[k.val]) t u := by
    rw [show (P t q).vertices.length = (es q).length by simp [P]] at hs
    obtain ⟨k,u,hu,rfl⟩ := decompose_clock hs
    exact ⟨k,u,hu,rfl,on_label _ _ _ (follows t q) _ rfl k u⟩
  let idx := (Fintype.equivFin (Orbits p)).symm
  have images t : (⋃ i, (P t (idx i)).image) = edgeUnion E t := by
    ext x
    simp only [edgeUnion, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [image_labels (follows t _) _ rfl] at hi
      obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hi
      exact ⟨e j, emem j, hj⟩
    · rintro ⟨v, hv, hx⟩
      obtain ⟨j,rfl⟩ := onto hv
      obtain ⟨i,hi⟩ := idx.surjective (orbit p j)
      refine ⟨i, ?_⟩
      rw [hi, image_labels (follows t _) _ rfl]
      exact mem_iUnion₂.mpr ⟨j,covers j,hx⟩
  refine ⟨_, fun t i => P t (idx i), fun _ _ => by simp [P], ?_, ?_, ?_,
    (images 0).trans h₀, (images 1).trans h₁, ?_⟩
  · intro i k
    have hk : k.val < (es (idx i)).length := by simpa [P] using k.isLt
    simpa [P, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, a]
      using cont _ (emem ((es (idx i))[k.val]))
  · intro t i r s hr hs he
    obtain ⟨j,u,hu,rfl,hj⟩ := sample t _ r hr
    obtain ⟨k,v,hv,rfl,hk⟩ := sample t _ s hs
    obtain ⟨hl, h⟩ := pointInj _ _ _ _ _ ⟨u.2.1,hu⟩ ⟨v.2.1,hv⟩ (hj.symm.trans (he.trans hk))
    rw [(orbitStrands_nodup p _).getElem_inj_iff.mp hl,h]
  · intro t i j hij
    apply disjoint_left.mpr
    rintro _ ⟨r,hr,rfl⟩ ⟨s,hs,he⟩
    obtain ⟨k,u,hu,_,hk⟩ := sample t _ r hr
    obtain ⟨l,v,hv,_,hl⟩ := sample t _ s hs
    have hh := (pointInj _ _ _ _ _ ⟨u.2.1,hu⟩ ⟨v.2.1,hv⟩ (hk.symm.trans (he.symm.trans hl))).1
    exact hij (idx.injective ((occ (List.getElem_mem k.isLt)).symm.trans
      ((congrArg (orbit p) hh).trans (occ (List.getElem_mem l.isLt)))))
  · intro k
    obtain ⟨v,hv,u,hA,hB⟩ := marks k
    obtain ⟨j,rfl⟩ := onto hv
    obtain ⟨i,hi⟩ := idx.surjective (orbit p j)
    obtain ⟨l,hl,hj⟩ := List.mem_iff_getElem.mp (hi ▸ covers j : j ∈ es (idx i))
    refine ⟨i, (l + u) / (es (idx i)).length, ?_, ?_⟩
    · exact (loop_at_label (follows 0 _) _ rfl ⟨l,hl⟩ u).trans (hj ▸ hA)
    · exact (loop_at_label (follows 1 _) _ rfl ⟨l,hl⟩ u).trans (hj ▸ hB)

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
