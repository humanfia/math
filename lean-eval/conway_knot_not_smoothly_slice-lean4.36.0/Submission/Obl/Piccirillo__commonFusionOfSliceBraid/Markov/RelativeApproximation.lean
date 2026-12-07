import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MotionSubdivision

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Geometry Metric LeanEval.KnotTheory
open Lib.AffineArrangement Lib.PolyhedralRegions Lib.PolyhedralPairs Lib.CubicalNeighborhood
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped NNReal Topology

/-- Interpolate prescribed vertex values on a common triangulation of finitely
many polyhedra. On each polyhedron the values stay in its prescribed convex
hull, and an affine prescription is reproduced exactly. -/
theorem interpolate_on_polyhedra {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    (h : R3 → V) (S : ι → Set R3) (compact : ∀ i, IsCompact (S i)) (cuts : ∀ i, HasCutPlanes (S i)) :
    ∃ (f : R3 → V) (k : ℝ≥0), Formulas f ∧ LipschitzWith k f ∧
      (∀ i, MapsTo f (S i) (convexHull ℝ (h '' S i))) ∧
      ∀ i (A : R3 →ᵃ[ℝ] V), EqOn h A (S i) → EqOn f h (S i) := by
  classical
  let D := ⋃ i, S i
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family S cuts
  let T := ofForms F
  have cells := hF T (fun _ hf => mem_ofForms hf)
  let M := complex T D
  let C (s : M.faces) := convexHull ℝ (s.val : Set R3)
  let _ : Finite M.faces := (faces_finite T D).to_subtype
  obtain ⟨A,val,coh⟩ := face_interpolants M h
  obtain ⟨f,k,_,form,lip,_,_,_,eq⟩ := extend_polyhedral_weights C
    (fun s => s.val.finite_toSet.isCompact_convexHull ℝ) (fun s => cuts_convexHull s.val) A
    coh isOpen_univ (fun _ => subset_univ _)
  have face (i : ι) (x : R3) (hx : x ∈ S i) := face_on_prescribed_set (subset_iUnion S i) (compact i).isBounded (cells i) hx
  refine ⟨f,k,form,lip,fun i x hx => ?_,fun i B marked x hx => ?_⟩
  · obtain ⟨s,hs,sub⟩ := face i x hx
    rw [eq s hs]
    have inside := mem_image_of_mem (A s) hs
    rw [(A s).image_convexHull,(val s).image_eq] at inside
    exact convexHull_mono (image_mono sub) inside
  · obtain ⟨s,hs,sub⟩ := face i x hx
    exact (eq s hs).trans ((agree_on_hull (fun y hy => (val s hy).trans (marked (sub hy))) hs).trans (marked hx).symm)

private theorem polyhedral_nbhd {U : Set R3} (op : IsOpen U) {x : R3} (hx : x ∈ U) :
    ∃ S : Set R3, IsCompact S ∧ HasCutPlanes S ∧ x ∈ interior S ∧ S ⊆ U := by
  obtain ⟨c,r,_,hin,sub,comp,_,_⟩ := exists_boxRegion (isCompact_singleton (x := x)) op (singleton_subset_iff.mpr hx)
  obtain ⟨F,cut,_⟩ := boxRegion_cuts c r
  exact ⟨_,comp,⟨F,fun T hT z hz y h => cut z hz y (fun L hl => h L (hT hl))⟩,hin (mem_singleton x),sub⟩

private theorem interpolate_with_marks {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Finite ι] [Finite κ] (h : R3 → V) (P : ι → Set R3) (M : κ → Set R3)
    (cP : ∀ i, IsCompact (P i)) (pP : ∀ i, HasCutPlanes (P i))
    (cM : ∀ j, IsCompact (M j)) (pM : ∀ j, HasCutPlanes (M j))
    (aff : ∀ j, ∃ L : R3 →ᵃ[ℝ] V, EqOn h L (M j)) (centers : ι → V) (ε : ℝ)
    (small : ∀ i, MapsTo h (P i) (ball (centers i) (ε/2))) :
    ∃ (f : R3 → V) (k : ℝ≥0), Formulas f ∧ LipschitzWith k f ∧
      (∀ j, EqOn f h (M j)) ∧ ∀ i x, x ∈ P i → dist (f x) (h x) < ε := by
  let S : ι ⊕ κ → Set R3 := Sum.elim P M
  have cs (i : ι ⊕ κ) : IsCompact (S i) := by cases i with | inl i => exact cP i | inr j => exact cM j
  have ps (i : ι ⊕ κ) : HasCutPlanes (S i) := by cases i with | inl i => exact pP i | inr j => exact pM j
  obtain ⟨f,k,form,lip,intoHull,hold⟩ := interpolate_on_polyhedra h S cs ps
  refine ⟨f,k,form,lip,fun j => ?_,fun i x hx => ?_⟩
  · obtain ⟨A,hA⟩ := aff j
    exact hold (.inr j) A hA
  · have hf : f x ∈ convexHull ℝ (h '' P i) := intoHull (.inl i) hx
    have sub := convexHull_min (image_subset_iff.mpr (small i)) (convex_ball (centers i) (ε/2))
    have left : dist (f x) (centers i) < ε/2 := sub hf
    have right : dist (h x) (centers i) < ε/2 := small i hx
    have tr := dist_triangle (f x) (centers i) (h x)
    rw [dist_comm (centers i) (h x)] at tr
    linarith only [left,right,tr]

/-- Approximate a continuous map arbitrarily closely on a compact set by a
globally Lipschitz finite-affine map, preserving it exactly on a neighborhood
of a prescribed compact set of regular germs. -/
theorem relative_polyhedral_approximation (h : R3 → R3) (cont : Continuous h) {D K : Set R3}
    (hd : IsCompact D) (hk : IsCompact K) (germs : ∀ x ∈ K, AffineGerm h x) {ε : ℝ} (pos : 0 < ε) :
    ∃ (f : R3 → R3) (k : ℝ≥0) (U : Set R3), Formulas f ∧ LipschitzWith k f ∧ IsOpen U ∧
      K ⊆ U ∧ EqOn f h U ∧ ∀ x ∈ D, dist (f x) (h x) < ε := by
  classical
  obtain ⟨A,hin,marks⟩ := tetrahedra_of_germs h cont hk germs
  have nb (x : D) : ∃ P : Set R3, IsCompact P ∧ HasCutPlanes P ∧ x.val ∈ interior P ∧
      MapsTo h P (ball (h x.val) (ε/2)) := by
    let U := h ⁻¹' ball (h x.val) (ε/2)
    have op : IsOpen U := isOpen_ball.preimage cont
    have atX : x.val ∈ U := by
      change h x.val ∈ ball (h x.val) (ε/2)
      exact mem_ball_self (half_pos pos)
    exact polyhedral_nbhd (U := U) (x := x.val) op atX
  choose P compact poly atP into using nb
  obtain ⟨B,cover⟩ := hd.elim_finite_subcover (fun x => interior (P x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,atP ⟨x,hx⟩⟩)
  have cuts (d : A) : HasCutPlanes (solid d.val) := by
    simpa only [solid,Finset.coe_image,Finset.coe_univ,image_univ] using cuts_convexHull (Finset.univ.image d.val)
  obtain ⟨f,k,form,lip,hold,approx⟩ := interpolate_with_marks h (fun i : B => P i.val) (fun d : A => solid d.val)
    (fun i => compact i.val) (fun i => poly i.val) (fun d => (finite_range d.val).isCompact_convexHull ℝ)
    cuts (fun d => (marks d.val d.2).2) (fun i => h i.val.val) ε (fun i => into i.val)
  refine ⟨f,k,_,form,lip,isOpen_interior,hin,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨d,hd,mem⟩ := mem_iUnion₂.mp (interior_subset hx)
    exact hold ⟨d,hd⟩ mem
  · obtain ⟨z,hz,atZ⟩ := mem_iUnion₂.mp (cover hx)
    exact approx ⟨z,hz⟩ x (interior_subset atZ)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
