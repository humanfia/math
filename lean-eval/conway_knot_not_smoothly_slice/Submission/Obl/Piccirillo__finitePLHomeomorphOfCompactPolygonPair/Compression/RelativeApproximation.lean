-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RelativeApproximation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FaceApproximation

/-! Relative piecewise affine approximation on a compact polyhedron. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

theorem AffineOnPolytopes.continuousOn {f : R3 → R3} {S : Set R3}
    (hf : AffineOnPolytopes f S) : ContinuousOn f S := by
  obtain ⟨P,cover,form⟩ := hf
  let V (s : P) := (Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3) : Set S)
  have hV (s : P) : IsClosed (V s) :=
    (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (locallyFinite_of_finite V).continuous _ hV
  · intro s
    obtain ⟨L,hL⟩ := form s.val s.property
    exact (L.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
      (fun x hx => hL ⟨x.property,hx⟩)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp (cover x.property)
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,h⟩

theorem extend_continuous_R3 {h : R3 → R3} {X : Set R3} (hX : IsClosed X)
    (hc : ContinuousOn h X) : ∃ g : C(R3,R3), EqOn g h X := by
  let : TietzeExtension.{0,0} R3 := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  let f : C(X,R3) := ⟨X.domRestrict h, continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hX
  exact ⟨g,fun x hx => congrArg (fun u : C(X,R3) => u ⟨x,hx⟩) hg⟩

/-- On a compact polyhedron, approximate a continuous map relative to a
polyhedral subspace of any dimension where it already has affine formulas.
The resulting ambient map is continuous everywhere. -/
theorem approximate_relative_polyhedron {X S : Set R3} (hX : IsCompact X)
    (cutX : HasCutPlanes X) (cutS : HasCutPlanes S) (inc : S ⊆ X)
    {h : R3 → R3} (hc : ContinuousOn h X) (aff : AffineOnPolytopes h S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(R3,R3), EqOn f h S ∧ AffineOnPolytopes f X ∧
      ∀ x ∈ X, dist (f x) (h x) < ε := by
  classical
  obtain ⟨r,hr⟩ := extend_continuous_R3 hX.isClosed hc
  obtain ⟨A,hA⟩ := cutX
  obtain ⟨B,hB⟩ := cutS
  obtain ⟨P,cover,forms⟩ := aff
  obtain ⟨C,hC⟩ := HasCutPlanes.finite_family (fun v : P => convexHull ℝ (v.val : Set R3))
    (fun v => cuts_convexHull v.val)
  obtain ⟨E,hE⟩ := cuts_for_small_images hX r.continuous (half_pos hε)
  let T := ofForms ((A ∪ B) ∪ (C ∪ E))
  have xa : IsUnionOfCells T X := hA T (fun _ h => mem_ofForms (by simp [h]))
  have sb : IsUnionOfCells T S := hB T (fun _ h => mem_ofForms (by simp [h]))
  have sc := hC T (fun _ h => mem_ofForms (by simp [h]))
  have se := hE T (fun _ h => mem_ofForms (by simp [h]))
  let K := complex T X
  let M := complex T S
  have sub : M ≤ K := by
    rintro v ⟨hn,hchain,x,hx,hd⟩
    exact ⟨hn,hchain,x,inc hx,hd⟩
  have ksp : K.space = X := space_eq_of_cells hX.isBounded xa
  have msp : M.space = S := space_eq_of_cells (hX.isBounded.subset inc) sb
  obtain ⟨g,hg⟩ := interpolate_complex K h
  have gf := affineOnPolytopes_of_faces (faces_finite T X) (fun s hs => (hg s hs).imp (fun _ h => h.1))
  rw [ksp] at gf
  obtain ⟨f,hf⟩ := extend_continuous_R3 hX.isClosed gf.continuousOn
  refine ⟨f,?_,?_,?_⟩
  · intro x hx
    rw [hf (inc hx)]
    obtain ⟨s,hs,hxs⟩ := M.mem_space_iff.mp (msp.symm ▸ hx)
    obtain ⟨p,hp,hull⟩ := hull_subset_cell_of_face hs
    obtain ⟨v,hv,hpv⟩ := mem_iUnion₂.mp (cover hp)
    obtain ⟨L,hL⟩ := forms v hv
    have agrees : EqOn h L (convexHull ℝ (s : Set R3)) :=
      hL.mono (subset_inter (hull.trans (sb p hp)) (hull.trans (sc ⟨v,hv⟩ p hpv)))
    obtain ⟨N,gN,Nh⟩ := hg s (sub hs)
    exact (gN hxs).trans ((AffineMap.eqOn_affineSpan (Nh.trans (agrees.mono (subset_convexHull ..)))
      (convexHull_subset_affineSpan _ hxs)).trans (agrees hxs).symm)
  · obtain ⟨V,hV,hv⟩ := gf
    exact ⟨V,hV,fun v h => (hv v h).imp (fun _ hL => (hf.mono inter_subset_left).trans hL)⟩
  · intro x hx
    rw [hf hx]
    obtain ⟨s,hs,hxs⟩ := K.mem_space_iff.mp (ksp.symm ▸ hx)
    obtain ⟨p,hp,hull⟩ := hull_subset_cell_of_face hs
    obtain ⟨z,hz⟩ := se p hp
    obtain ⟨L,gL,Lh⟩ := hg s hs
    have disk : MapsTo h (convexHull ℝ (s : Set R3)) (ball z (ε/2)) := by
      intro u hu
      rw [← hr (xa p hp (hull hu))]
      exact hz (hull hu)
    have fit : MapsTo L (convexHull ℝ (s : Set R3)) (ball z (ε/2)) := by
      rw [mapsTo_iff_image_subset,L.image_convexHull]
      apply convexHull_min _ (convex_ball ..)
      rintro _ ⟨w,hw,rfl⟩
      rw [Lh hw]
      exact disk (subset_convexHull ℝ _ hw)
    rw [gL hxs]
    exact (dist_triangle_right (L x) (h x) z).trans_lt (by
      linarith [mem_ball.mp (fit hxs),mem_ball.mp (disk hxs)])

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
