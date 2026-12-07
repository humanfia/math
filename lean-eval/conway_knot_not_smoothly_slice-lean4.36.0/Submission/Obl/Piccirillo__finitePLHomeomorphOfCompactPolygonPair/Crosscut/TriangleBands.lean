import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolyhedralCrossing
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.SimpleArc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Relation Metric
open scoped Topology
open Schoenflies (Plane poly IsArcBetween)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
  (exists_simple_poly_of_poly poly_cons_of_ne_nil)

theorem simple_poly_of_chain {S : Set Plane} {a b : Plane} (hne : a ≠ b) (ha : a ∈ S)
    (chain : ReflTransGen (fun x y => segment ℝ x y ⊆ S) a b) :
    ∃ l : List Plane, ∃ ne : l ≠ [], l.head ne = a ∧ l.getLast ne = b ∧
      poly l ⊆ S ∧ IsArcBetween (poly l) a b := by
  have build {z : Plane} (c : ReflTransGen (fun x y => segment ℝ x y ⊆ S) a z) :
      ∃ l : List Plane, ∃ ne : l ≠ [], l.head ne = z ∧ a ∈ poly l ∧ poly l ⊆ S := by
    induction c with
    | refl => exact ⟨[a],by simp,rfl,rfl,singleton_subset_iff.mpr ha⟩
    | @tail v w path edge ih =>
      obtain ⟨l,ne,head,base,sub⟩ := ih
      refine ⟨w :: l,List.cons_ne_nil w l,rfl,?_,?_⟩
      · rw [poly_cons_of_ne_nil ne]
        exact Or.inr base
      · rw [poly_cons_of_ne_nil ne,head,segment_symm ℝ w v]
        exact union_subset edge sub
  obtain ⟨l,ne,head,base,sub⟩ := build chain
  obtain ⟨q,nq,s,t,ss,arc⟩ := exists_simple_poly_of_poly (Schoenflies.isConnected_poly ne).isPreconnected
    hne base (head ▸ Schoenflies.head_mem_poly ne)
  exact ⟨q,nq,s,t,ss.trans sub,arc⟩

/-- The horizontal parameter joins the two sides of each barycentric slice. -/
noncomputable def triangleSquare (p : AffineBasis (Fin 3) ℝ Plane)
    (z : RectangleContinuation.Square) : Plane :=
  AffineMap.lineMap (AffineMap.lineMap (p 0) (p 1) z.1.val) (p 2) z.2.val

theorem triangleSquare_continuous (p : AffineBasis (Fin 3) ℝ Plane) : Continuous (triangleSquare p) := by
  unfold triangleSquare
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

theorem triangleSquare_mem (p : AffineBasis (Fin 3) ℝ Plane) (z : RectangleContinuation.Square) :
    triangleSquare p z ∈ MeridianBall.triangle p := by
  have all (i : Fin 3) : p i ∈ MeridianBall.triangle p := subset_convexHull ℝ _ (mem_range_self i)
  have cv := convex_convexHull ℝ (range p)
  exact cv.segment_subset (cv.segment_subset (all 0) (all 1) (lineMap_mem_segment ℝ _ _ z.1.property))
    (all 2) (lineMap_mem_segment ℝ _ _ z.2.property)

theorem triangleSquare_weights (p : AffineBasis (Fin 3) ℝ Plane) (z : RectangleContinuation.Square) :
    p.coord 0 (triangleSquare p z) = (1-z.2.val)*(1-z.1.val) ∧
    p.coord 1 (triangleSquare p z) = (1-z.2.val)*z.1.val ∧
    p.coord 2 (triangleSquare p z) = z.2.val := by
  simp [triangleSquare,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]

theorem triangleSquare_boundary (p : AffineBasis (Fin 3) ℝ Plane) (z : RectangleContinuation.Square)
    (side : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) :
    triangleSquare p z ∈ frontier (MeridianBall.triangle p) := by
  refine ⟨subset_closure (triangleSquare_mem p z),?_⟩
  change _ ∉ interior (convexHull ℝ (range p))
  rw [p.interior_convexHull]
  intro interiorP
  change ∀ j, 0 < p.coord j (triangleSquare p z) at interiorP
  have w := triangleSquare_weights p z
  rcases side with h | h | h | h
  · simpa [w.2.1,h] using interiorP 1
  · simpa [w.1,h] using interiorP 0
  · simpa [w.2.2,h] using interiorP 2
  · simpa [w.1,h] using interiorP 0

/-- A continuous plane projection fixing the rim of a triangle admits
simple polygonal crosscuts in arbitrarily thin inverse images of each
parallel open strip. The endpoints are the two exact rim markings. -/
theorem simple_crosscut_in_band (p : AffineBasis (Fin 3) ℝ Plane)
    (F : C(MeridianBall.triangle p,Plane))
    (fix : ∀ x : MeridianBall.triangle p, x.val ∈ frontier (MeridianBall.triangle p) → F x = x.val)
    (c : unitInterval) (hc : c.val < 1) {ε : ℝ} (pos : 0 < ε) :
    ∃ l : List Plane, ∃ ne : l ≠ [],
      l.head ne = triangleSquare p (0,c) ∧ l.getLast ne = triangleSquare p (1,c) ∧
      poly l ⊆ MeridianBall.triangle p ∧
      (∀ x : MeridianBall.triangle p, x.val ∈ poly l → |p.coord 2 (F x) - c.val| < ε) ∧
      IsArcBetween (poly l) (triangleSquare p (0,c)) (triangleSquare p (1,c)) := by
  let A := MeridianBall.triangle p
  let chart : C(RectangleContinuation.Square,Plane) := ⟨triangleSquare p,triangleSquare_continuous p⟩
  let u : C(RectangleContinuation.Square,A) :=
    ⟨fun z => ⟨chart z,triangleSquare_mem p z⟩,chart.continuous.subtype_mk _⟩
  let height : C(A,ℝ) := ⟨fun x => p.coord 2 (F x),(p.coord 2).continuous_of_finiteDimensional.comp F.continuous⟩
  let f : C(RectangleContinuation.Square,ℝ) := ⟨fun z => c.val - height (u z),continuous_const.sub
    (height.continuous.comp u.continuous)⟩
  have side (z : RectangleContinuation.Square) (hs : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) :
      f z = c.val-z.2.val := by
    change c.val - p.coord 2 (F (u z)) = _
    rw [fix (u z) (triangleSquare_boundary p z hs)]
    exact congrArg (c.val - ·) (triangleSquare_weights p z).2.2
  let V := {x : A | |height x - c.val| < ε}
  have ov : IsOpen V := isOpen_lt (height.continuous.sub continuous_const).abs continuous_const
  obtain ⟨W,ow,hw⟩ := isOpen_induced_iff.mp ov
  have inside (x : A) : x.val ∈ W ↔ |height x - c.val| < ε := Set.ext_iff.mp hw x
  let cell (_ : Unit) := A
  have comp : IsCompact A := (finite_range p).isCompact_convexHull ℝ
  obtain ⟨s,t,fs,ft,chain⟩ := PolyhedralCrossing.crossing cell (fun _ => comp.isClosed)
    (fun _ => convex_convexHull ℝ (range p)) f chart ow
    (fun z => by rw [side (z,0) (Or.inr (Or.inr (Or.inl rfl)))]; simpa using c.property.1)
    (fun z => by rw [side (z,1) (Or.inr (Or.inr (Or.inr rfl)))]; simpa using c.property.2)
    (fun z eq => ⟨(inside (u z)).mpr (by
      change c.val - height (u z) = 0 at eq
      rw [← sub_eq_zero.mp eq,sub_self,abs_zero]
      exact pos),mem_iUnion.mpr ⟨(),triangleSquare_mem p z⟩⟩)
  have hs : c = s := Subtype.ext (sub_eq_zero.mp ((side (0,s) (Or.inl rfl)).symm.trans fs))
  have ht : c = t := Subtype.ext (sub_eq_zero.mp ((side (1,t) (Or.inr (Or.inl rfl))).symm.trans ft))
  subst s t
  let a := triangleSquare p (0,c)
  let b := triangleSquare p (1,c)
  have different : a ≠ b := by
    intro eq
    have ca := (triangleSquare_weights p (0,c)).2.1
    have cb := (triangleSquare_weights p (1,c)).2.1
    have ee := congrArg (p.coord 1) eq
    change p.coord 1 (triangleSquare p (0,c)) = p.coord 1 (triangleSquare p (1,c)) at ee
    rw [ca,cb] at ee
    simp at ee
    linarith
  have union_eq : (⋃ i : Unit, cell i) = A := by ext; simp [cell]
  rw [union_eq] at chain
  have aa : a ∈ W ∩ A := by
    refine ⟨(inside (u (0,c))).mpr ?_,triangleSquare_mem p _⟩
    change c.val - height (u (0,c)) = 0 at fs
    rw [← sub_eq_zero.mp fs,sub_self,abs_zero]
    exact pos
  obtain ⟨l,ne,aend,bend,sub,arc⟩ := simple_poly_of_chain different aa chain
  exact ⟨l,ne,aend,bend,sub.trans inter_subset_right,fun x hx => (inside x).mp (sub hx).1,arc⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
