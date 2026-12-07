import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolarDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PlanarSpatialArcs

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric LeanEval.KnotTheory
open Schoenflies (Plane IsArcBetween IsPolygonal)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc Independent)
open Submission.Lib.PolygonalMoves (FinitePL)

/-- A crossing in source coordinates. Its physical image already has a
finite polygonal structure, even though its source need only be an arc. -/
structure TubeArc (h : R3 ≃ₜ R3) (δ l r : ℝ) where
  S : Set R3
  a : R3
  b : R3
  box : S ⊆ thinBox δ
  has_a : a ∈ S
  has_b : b ∈ S
  physical : PolyArc (h a) (h b) (h '' S)
  low : a 1 = l
  high : b 1 = r
  middle : ∀ x ∈ S, x ≠ a → x ≠ b → x 1 ∈ Ioo l r

theorem TubeArc.bounds {h : R3 ≃ₜ R3} {δ l r : ℝ} (X : TubeArc h δ l r)
    (lr : l < r) {x : R3} (hx : x ∈ X.S) : x 1 ∈ Icc l r := by
  by_cases a : x = X.a
  · rw [a,X.low]; exact left_mem_Icc.mpr lr.le
  by_cases b : x = X.b
  · rw [b,X.high]; exact right_mem_Icc.mpr lr.le
  exact Ioo_subset_Icc_self (X.middle x hx a b)

theorem TubeArc.at_low {h : R3 ≃ₜ R3} {δ l r : ℝ} (X : TubeArc h δ l r)
    (lr : l < r) {x : R3} (hx : x ∈ X.S) (eq : x 1 = l) : x = X.a := by
  by_contra ne
  have b : x ≠ X.b := fun e => lr.ne ((eq.symm.trans (congrArg (fun z : R3 => z 1) e)).trans X.high)
  exact (X.middle x hx ne b).1.ne eq.symm

theorem TubeArc.at_high {h : R3 ≃ₜ R3} {δ l r : ℝ} (X : TubeArc h δ l r)
    (lr : l < r) {x : R3} (hx : x ∈ X.S) (eq : x 1 = r) : x = X.b := by
  by_contra ne
  have a : x ≠ X.a := fun e => lr.ne' ((eq.symm.trans (congrArg (fun z : R3 => z 1) e)).trans X.low)
  exact (X.middle x hx a ne).2.ne eq

structure TubeData (h : R3 ≃ₜ R3) (δ : ℝ) where
  l : ℝ
  r : ℝ
  s : ℝ
  south : l ∈ Ioo (-1+δ) (-1+2*δ)
  north : r ∈ Ioo (1-2*δ) (1-δ)
  s_pos : 0 < s
  C : TubeArc h δ l r
  D : TubeArc h δ l r
  inside : ∀ x ∈ C.S, x 0 < s
  outside : ∀ x ∈ D.S, s < x 0
  B : Set R3
  T : Set R3
  bottom : PolyArc C.a D.a B
  top : PolyArc C.b D.b T
  bottom_physical : PolyArc (h C.a) (h D.a) (h '' B)
  top_physical : PolyArc (h C.b) (h D.b) (h '' T)
  bottom_box : B ⊆ thinBox δ
  top_box : T ⊆ thinBox δ
  bottom_flat : ∀ z ∈ B, z 1 = l
  top_flat : ∀ z ∈ T, z 1 = r
  unknot : ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
    g '' (h '' ((C.S ∪ T) ∪ (D.S ∪ B))) = DiskSweep.boundaryEdges {u,v,w}

theorem tube_data (h : R3 ≃ₜ R3) {δ : ℝ} (col : PolarCollars h δ) (P : PolarDisk h δ) :
    Nonempty (TubeData h δ) := by
  classical
  let s := h.symm ∘ P.f
  have hs (z : Plane) : h (s z) = P.f z := h.apply_symm_apply _
  have im (S : Set Plane) : h '' (s '' S) = P.f '' S := by
    rw [image_image]; exact image_congr (fun z _ => hs z)
  have ci : ContinuousOn s P.A := h.symm.continuous.comp_continuousOn P.continuous
  have ii : InjOn s P.A := fun _ hx _ hy eq => P.injective hx hy (h.symm.injective eq)
  have phys {U : Set Plane} {a b : Plane} (sub : U ⊆ P.A) (arc : IsArcBetween U a b) (poly : IsPolygonal U) :
      PolyArc (h (s a)) (h (s b)) (h '' (s '' U)) := by
    rw [hs,hs,im]
    exact polygonal_arc_image arc poly (P.continuous.mono sub) (P.injective.mono sub) P.F
      (fun x hx => P.formulas x (sub hx))
  let crossing (C : CapCrossing P.A (fun z => s z 1) P.low P.high) : TubeArc h δ P.low P.high :=
    { S := s '' C.carrier
      a := s C.left
      b := s C.right
      box := by rintro _ ⟨x,hx,rfl⟩; exact P.box x (C.inside hx)
      has_a := mem_image_of_mem s C.arc.left_mem
      has_b := mem_image_of_mem s C.arc.right_mem
      physical := phys C.inside C.arc C.polygonal
      low := C.left_height
      high := C.right_height
      middle := by
        rintro _ ⟨x,hx,rfl⟩ h₁ h₂
        exact C.between x hx (fun e => h₁ (congrArg s e)) (fun e => h₂ (congrArg s e)) }
  have bot : P.arcs.bottom ⊆ P.A := fun _ hx => interior_subset (P.arcs.inside (Or.inr (Or.inr hx)))
  have top : P.arcs.top ⊆ P.A := fun _ hx => interior_subset (P.arcs.inside (Or.inl (Or.inr hx)))
  have source {U : Set Plane} {a b : Plane} (sub : U ⊆ P.A) (arc : IsArcBetween U a b) (poly : IsPolygonal U)
      (G : Finset (R3 →ᵃ[ℝ] R3)) (localG : ∀ z ∈ U, ∃ M ∈ G, s z = M (P.f z)) :
      PolyArc (s a) (s b) (s '' U) := by
    apply polygonal_arc_image arc poly (ci.mono sub) (ii.mono sub) (Finset.image₂ AffineMap.comp G P.F)
    intro z hz
    obtain ⟨M,hM,e⟩ := localG z hz
    obtain ⟨L,hL,v⟩ := P.formulas z (sub hz)
    exact ⟨_,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,e.trans (congrArg M v)⟩
  have bplace (z : Plane) (hz : z ∈ P.arcs.bottom) : s z ∈ ball (point 0 (-1) 0) (4*δ) := by
    apply box_polar_distance (P.box z (bot hz))
    rw [P.arcs.bottom_height z hz,abs_lt]
    constructor <;> linarith [P.low_bounds.1,P.low_bounds.2,col.positive]
  have tplace (z : Plane) (hz : z ∈ P.arcs.top) : s z ∈ ball (point 0 1 0) (4*δ) := by
    apply box_polar_distance (P.box z (top hz))
    rw [P.arcs.top_height z hz,abs_lt]
    constructor <;> linarith [P.high_bounds.1,P.high_bounds.2,col.positive]
  have bs := source bot P.arcs.bottom_arc P.arcs.bottom_poly col.invSouth (fun z hz => by
    simpa only [hs z] using col.south_inverse (s z) (bplace z hz))
  have ts := source top P.arcs.top_arc P.arcs.top_poly col.invNorth (fun z hz => by
    simpa only [hs z] using col.north_inverse (s z) (tplace z hz))
  refine ⟨⟨P.low,P.high,P.arcs.separator,P.low_bounds,P.high_bounds,P.separator_positive,
    crossing P.arcs.first,crossing P.arcs.second,?_,?_,s '' P.arcs.bottom,s '' P.arcs.top,
    bs.symm,ts,(phys bot P.arcs.bottom_arc P.arcs.bottom_poly).symm,phys top P.arcs.top_arc P.arcs.top_poly,?_,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩; exact P.arcs.below ⟨z,P.arcs.first.inside hz⟩ hz
  · rintro _ ⟨z,hz,rfl⟩; exact P.arcs.above ⟨z,P.arcs.second.inside hz⟩ hz
  · rintro _ ⟨z,hz,rfl⟩; exact P.box z (bot hz)
  · rintro _ ⟨z,hz,rfl⟩; exact P.box z (top hz)
  · rintro _ ⟨z,hz,rfl⟩; exact P.arcs.bottom_height z hz
  · rintro _ ⟨z,hz,rfl⟩; exact P.arcs.top_height z hz
  · obtain ⟨g,u,v,w,pg,ind,eq⟩ := P.unknot
    refine ⟨g,u,v,w,pg,ind,?_⟩
    change g '' (h '' ((s '' P.arcs.first.carrier ∪ s '' P.arcs.top) ∪ (s '' P.arcs.second.carrier ∪ s '' P.arcs.bottom))) = _
    rwa [← image_union,← image_union,← image_union,im,← P.carrier]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
