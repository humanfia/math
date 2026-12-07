-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.RegularDiagram

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open GraphPerturbation

noncomputable section

/-- Two pieces of an embedded graph intersect in at most one common endpoint. -/
def MeetAtEnds (a b c d : R3) : Prop :=
  (segment ℝ a b ∩ segment ℝ c d).Subsingleton ∧
    ∀ x ∈ segment ℝ a b ∩ segment ℝ c d, (x = a ∨ x = b) ∧ (x = c ∨ x = d)

theorem MeetAtEnds.swap {a b c d : R3} (h : MeetAtEnds a b c d) : MeetAtEnds c d a b := by
  constructor
  · exact fun _ hx _ hy => h.1 ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩
  · exact fun x hx => (h.2 x ⟨hx.2,hx.1⟩).symm

/-- An embedded graph can be refined inside injective images of its edges.
Only pieces belonging to the same original edge need a local incidence check. -/
theorem embedded_refinement {ι κ : Type*} {a b : ι → R3} (E : EmbeddedEdges a b)
    (f : R3 → R3) (inj : Injective f) (parent : κ → ι) (u v : κ → R3)
    (nd : ∀ j, u j ≠ v j)
    (inside : ∀ j, segment ℝ (u j) (v j) ⊆ f '' segment ℝ (a (parent j)) (b (parent j)))
    (endpoint : ∀ j x, x ∈ segment ℝ (u j) (v j) →
      x = f (a (parent j)) ∨ x = f (b (parent j)) → x = u j ∨ x = v j)
    (siblings : ∀ j k, j ≠ k → parent j = parent k → MeetAtEnds (u j) (v j) (u k) (v k)) :
    EmbeddedEdges u v := by
  have pairs (j k : κ) (ne : j ≠ k) : MeetAtEnds (u j) (v j) (u k) (v k) := by
    by_cases h : parent j = parent k
    · exact siblings j k ne h
    have pre {x} (hx : x ∈ segment ℝ (u j) (v j) ∩ segment ℝ (u k) (v k)) :
        ∃ z ∈ segment ℝ (a (parent j)) (b (parent j)) ∩ segment ℝ (a (parent k)) (b (parent k)), f z = x := by
      obtain ⟨z,hz,ez⟩ := inside j hx.1
      obtain ⟨w,hw,ew⟩ := inside k hx.2
      exact ⟨z,⟨hz,inj (ew.trans ez.symm) ▸ hw⟩,ez⟩
    constructor
    · intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := pre hx
      obtain ⟨w,hw,rfl⟩ := pre hy
      exact congrArg f (E.distinct _ _ h hz hw)
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := pre hx
      obtain ⟨hj,hk⟩ := E.endpoints _ _ h _ hz
      exact ⟨endpoint _ _ hx.1 (hj.imp (congrArg f) (congrArg f)),
        endpoint _ _ hx.2 (hk.imp (congrArg f) (congrArg f))⟩
  exact ⟨nd,fun j k h => (pairs j k h).1,fun j k h => (pairs j k h).2⟩

theorem EdgeCuts.endpoint_zero {ι : Type*} {f g : ι → R3} {a b : R3} (C : EdgeCuts f g a b) :
    C.point 0 = a := by simp [point,C.start]

theorem EdgeCuts.endpoint_last {ι : Type*} {f g : ι → R3} {a b : R3} (C : EdgeCuts f g a b) :
    C.point (Fin.last C.size) = b := by simp [point,C.finish]

theorem EdgeCuts.point_injective {ι : Type*} {f g : ι → R3} {a b : R3}
    (C : EdgeCuts f g a b) (ne : a ≠ b) : Injective C.point :=
  (lineMap_injective (k := ℝ) ne).comp C.increasing.injective

theorem EdgeCuts.cut_meeting {ι : Type*} {f g : ι → R3} {a b : R3}
    (C : EdgeCuts f g a b) (hne : a ≠ b) {i j : Fin C.size} (ne : i ≠ j) :
    MeetAtEnds (C.point i.castSucc) (C.point i.succ) (C.point j.castSucc) (C.point j.succ) := by
  have ordered (k l : Fin C.size) (h : k < l) {x : R3}
      (hx : x ∈ segment ℝ (C.point k.castSucc) (C.point k.succ) ∩
        segment ℝ (C.point l.castSucc) (C.point l.succ)) : x = C.point l.castSucc := by
    have rep (r : Fin C.size) : segment ℝ (C.point r.castSucc) (C.point r.succ) =
        (lineMap a b) '' Icc (C.parameter r.castSucc) (C.parameter r.succ) := by
      rw [← segment_eq_Icc (C.increasing.monotone r.castSucc_le_succ),image_segment]
      rfl
    obtain ⟨r,hr,rfl⟩ := rep k ▸ hx.1
    obtain ⟨s,hs,he⟩ := rep l ▸ hx.2
    obtain rfl := lineMap_injective (k := ℝ) hne he
    exact congrArg (lineMap a b) (le_antisymm (hr.2.trans (C.increasing.monotone (show k.succ ≤ l.castSucc from h))) hs.1)
  refine ⟨?_,fun x hx => ⟨C.piece_intersection hne ne.symm ⟨hx.2,hx.1⟩,C.piece_intersection hne ne hx⟩⟩
  intro x hx y hy
  rcases lt_or_gt_of_ne ne with h | h
  · exact (ordered i j h hx).trans (ordered i j h hy).symm
  · exact (ordered j i h ⟨hx.2,hx.1⟩).trans (ordered j i h ⟨hy.2,hy.1⟩).symm

abbrev Others {ι : Type*} (i : ι) := {j : ι // j ≠ i}
abbrev CutsAt {ι : Type*} (a b : ι → R3) (i : ι) :=
  EdgeCuts (fun j : Others i => a j) (fun j : Others i => b j) (a i) (b i)

namespace CutGraph

variable {ι : Type*} {a b : ι → R3} {i : ι} (C : CutsAt a b i)

abbrev Index := Others i ⊕ Fin C.size

def first : Index C → R3 := Sum.elim (fun j => a j) (fun k => C.point k.castSucc)
def last : Index C → R3 := Sum.elim (fun j => b j) (fun k => C.point k.succ)

/-- Subdividing just one edge preserves an embedded straight graph. -/
theorem embedded (E : EmbeddedEdges a b) : EmbeddedEdges (first C) (last C) := by
  let parent : Index C → ι := Sum.elim Subtype.val (fun _ => i)
  apply embedded_refinement E id injective_id parent
  · rintro (j | k)
    · exact E.nondegenerate j
    · exact fun eq => k.castSucc_lt_succ.ne (C.point_injective (E.nondegenerate i) eq)
  · rintro (j | k)
    · exact fun x hx => ⟨x,hx,rfl⟩
    · exact fun x hx => ⟨x,C.piece_subset k hx,rfl⟩
  · rintro (j | k) x hx h
    · exact h
    · have vertex (v : Fin (C.size+1)) (e : x = C.point v) : x = C.point k.castSucc ∨ x = C.point k.succ := by
        obtain rfl := e
        exact (C.vertex_on_piece (E.nondegenerate i) v k hx).imp (congrArg C.point) (congrArg C.point)
      exact h.elim (fun e => vertex 0 (e.trans C.endpoint_zero.symm))
        (fun e => vertex (Fin.last _) (e.trans C.endpoint_last.symm))
  · rintro (j | j) (k | k) ne eq
    · exact (ne (congrArg Sum.inl (Subtype.ext eq))).elim
    · exact (j.property eq).elim
    · exact (k.property eq.symm).elim
    · exact C.cut_meeting (E.nondegenerate i) (fun e => ne (congrArg Sum.inr e))

end CutGraph

private theorem side_intersection {u v c : R3} (ne : u ≠ v) (H : R3 →ᵃ[ℝ] ℝ)
    (hu : H u = 0) (hv : H v = 0) (hc : H c ≠ 0) {x : R3}
    (hx : x ∈ segment ℝ u c ∩ segment ℝ v c) : x = c := by
  obtain ⟨s,_,rfl⟩ := segment_eq_image_lineMap ℝ u c ▸ hx.1
  obtain ⟨t,_,eq⟩ := segment_eq_image_lineMap ℝ v c ▸ hx.2
  have heights := congrArg H eq
  simp only [H.apply_lineMap,hu,hv,lineMap_apply_ring,mul_zero,zero_add] at heights
  obtain rfl := mul_right_cancel₀ hc heights
  rcases eq_or_ne t 1 with rfl | ht
  · exact lineMap_apply_one ..
  · rw [lineMap_apply_module,lineMap_apply_module,add_left_inj] at eq
    exact (ne ((smul_right_injective R3 (sub_ne_zero.mpr ht.symm)) eq).symm).elim

/-- The marked spatial data of a simultaneous swing of the pieces of one
negative edge. The direction of every replacement side is specified. -/
structure Swing {ι : Type*} {a b : ι → R3} {i : ι} (C : CutsAt a b i) where
  apex : Fin C.size → R3
  isotopy : TopAmbientIsotopy
  forward : C.Forward (horizontal ∘ apex)
  obstacles : ∀ t (j : Others i), EqOn (isotopy.H t) id (segment ℝ (a j) (b j))
  points : ∀ t k, isotopy.H t (C.point k) = C.point k
  images : ∀ k : Fin C.size, isotopy.H 1 '' segment ℝ (C.point k.castSucc) (C.point k.succ) =
    segment ℝ (C.point k.castSucc) (apex k) ∪ segment ℝ (C.point k.succ) (apex k)

namespace Swing

variable {ι : Type*} {a b : ι → R3} {i : ι} {C : CutsAt a b i}

abbrev Index (C : CutsAt a b i) := Others i ⊕ (Fin C.size × Bool)

def first (M : Swing C) : Index C → R3 :=
  Sum.elim (fun j => a j) (fun k => if k.2 then M.apex k.1 else C.point k.1.castSucc)

def last (M : Swing C) : Index C → R3 :=
  Sum.elim (fun j => b j) (fun k => if k.2 then C.point k.1.succ else M.apex k.1)

theorem side_positive (M : Swing C) (k : Fin C.size × Bool) :
    0 < turn (horizontal (M.first (.inr k))) (horizontal (M.last (.inr k))) := by
  rcases k with ⟨k,_ | _⟩
  exacts [(M.forward k).1,(M.forward k).2]

theorem fixes_vertices (M : Swing C) (t : ℝ) : EqOn (M.isotopy.H t) id (vertices a b) := by
  rintro x (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · rcases eq_or_ne j i with rfl | h
    · simpa only [C.endpoint_zero,id_eq] using M.points t 0
    · exact M.obstacles t ⟨j,h⟩ (left_mem_segment ..)
  · rcases eq_or_ne j i with rfl | h
    · simpa only [C.endpoint_last,id_eq] using M.points t (Fin.last _)
    · exact M.obstacles t ⟨j,h⟩ (right_mem_segment ..)

theorem exists_near [Finite ι] (R : RegularDiagram a b) (E : EmbeddedEdges a b)
    (neg : turn (horizontal (a i)) (horizontal (b i)) < 0)
    {P : Set R3} (compact : IsCompact P) (support : P ⊆ ⋃ j : Others i, segment ℝ (a j) (b j))
    (disjoint : Disjoint P (segment ℝ (a i) (b i))) :
    ∃ (C : CutsAt a b i) (M : Swing C) (U : Set R3), IsOpen U ∧ P ⊆ U ∧ ∀ t, EqOn (M.isotopy.H t) id U := by
  obtain ⟨C⟩ := R.cuts E i
  have has (k : Fin C.size) := (apex_region (C.negative_piece neg k)).2
  choose q hq using has
  have att (j : Others i) : segment ℝ (a j) (b j) ∩ segment ℝ (a i) (b i) ⊆ {a i,b i} :=
    fun x hx => (E.endpoints _ _ j.property _ hx).2
  obtain ⟨c,Φ,U,hU,cover,fix,proj,obs,points,images⟩ := C.ambient_swing_near neg att compact support disjoint q hq
  have pro : horizontal ∘ c = q := funext proj
  exact ⟨C,⟨c,Φ,pro ▸ hq,obs,points,images⟩,U,hU,cover,fix⟩

theorem embedded (M : Swing C) (E : EmbeddedEdges a b) (neg : turn (horizontal (a i)) (horizontal (b i)) < 0) :
    EmbeddedEdges M.first M.last := by
  let parent : Index C → CutGraph.Index C := Sum.map id Prod.fst
  let f := M.isotopy.H 1
  have inverse : LeftInverse (M.isotopy.Hinv 1) f := M.isotopy.inv_left 1
  have old (j : Others i) : f '' segment ℝ (a j) (b j) = segment ℝ (a j) (b j) :=
    (image_congr (M.obstacles 1 j)).trans (image_id _)
  let H := (signedArea (horizontal (a i)) (horizontal (b i))).comp projection
  have zero (k : Fin (C.size+1)) : H (C.point k) = 0 := by
    change signedArea _ _ (projection (lineMap (a i) (b i) (C.parameter k))) = 0
    rw [projection.apply_lineMap]
    exact signedArea_lineMap ..
  have off (k : Fin C.size) : H (M.apex k) ≠ 0 := C.off_line neg M.forward k
  have joint (k : Fin C.size) : MeetAtEnds (C.point k.castSucc) (M.apex k) (M.apex k) (C.point k.succ) := by
    have only {x : R3} (hx : x ∈ segment ℝ (C.point k.castSucc) (M.apex k) ∩
        segment ℝ (M.apex k) (C.point k.succ)) : x = M.apex k :=
      side_intersection (fun h => k.castSucc_lt_succ.ne (C.point_injective (E.nondegenerate i) h))
        H (zero _) (zero _) (off k) ⟨hx.1,segment_symm ℝ (M.apex k) _ ▸ hx.2⟩
    exact ⟨fun _ hx _ hy => (only hx).trans (only hy).symm,fun _ hx => ⟨Or.inr (only hx),Or.inl (only hx)⟩⟩
  have ab : horizontal (a i) ≠ horizontal (b i) := by
    rintro he
    rw [he,turn_self] at neg
    exact (lt_irrefl 0) neg
  apply embedded_refinement (CutGraph.embedded C E) f inverse.injective parent
  · rintro (j | k)
    · exact E.nondegenerate _
    · intro eq
      have pos := M.side_positive k
      rw [eq,turn_self] at pos
      exact (lt_irrefl 0) pos
  · rintro (j | ⟨k,bit⟩)
    · exact (old j).symm.subset
    · change segment ℝ _ _ ⊆ M.isotopy.H 1 '' segment ℝ (C.point k.castSucc) (C.point k.succ)
      rw [M.images]
      cases bit
      · exact subset_union_left
      · exact (segment_symm ℝ (M.apex k) (C.point k.succ)).subset.trans subset_union_right
  · rintro (j | ⟨k,bit⟩) x hx endpt
    · exact endpt.imp (fun h => h.trans (M.obstacles 1 j (left_mem_segment ..)))
        (fun h => h.trans (M.obstacles 1 j (right_mem_segment ..)))
    · change x = M.isotopy.H 1 (C.point k.castSucc) ∨ x = M.isotopy.H 1 (C.point k.succ) at endpt
      rw [M.points,M.points] at endpt
      have base : x ∈ segment ℝ (a i) (b i) := endpt.elim (fun h => h ▸ C.point_mem _) (fun h => h ▸ C.point_mem _)
      cases bit
      · exact Or.inl (leg_intersection ab (off k) _ hx base rfl).1
      · exact Or.inr (leg_intersection ab (off k) _ (segment_symm ℝ (M.apex k) (C.point k.succ) ▸ hx) base rfl).1
  · rintro (j | ⟨j,s⟩) (k | ⟨k,t⟩) ne eq
    · exact (ne (congrArg Sum.inl (Sum.inl.inj eq))).elim
    · cases eq
    · cases eq
    · obtain rfl : j = k := Sum.inr.inj eq
      cases s <;> cases t
      · exact (ne rfl).elim
      · exact joint _
      · exact (joint _).swap
      · exact (ne rfl).elim

end Swing

end
end Submission.Lib.RelativeGraphBraiding
