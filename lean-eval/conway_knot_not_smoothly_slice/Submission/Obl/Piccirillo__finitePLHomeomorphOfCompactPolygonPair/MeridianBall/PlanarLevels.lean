-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/PlanarLevels.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Marking
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RegularChartSection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PrismBall
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallChart

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- The positive regular levels of a finite-affine height supported in a
triangle are disjoint unions of polygons. The height is realized as the top
of a sheared triangular prism, whose bottom and sides lie below these levels. -/
theorem regular_planar_levels (p : AffineBasis (Fin 3) ℝ Plane) (f : Plane → ℝ)
    (cf : Continuous f) (ff : Formulas f) (bound : ∀ x, f x ≤ 1)
    (outside : ∀ x ∉ interior (triangle p), f x = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ F : Finset PolygonalCircle,
      (∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier) ∧
      ∀ x : Plane, f x = t ↔ ∃ J ∈ F, x ∈ J.carrier := by
  classical
  let s := Pyramid.basis p
  let T := triangle p
  let L := T ×ˢ Icc (-2 : ℝ) 0
  let q := Pyramid.pack.symm.toAffineEquiv
  let H := q.toContinuousAffineEquiv.toHomeomorph
  let u : Plane × ℝ ≃ₜ Plane × ℝ :=
    { toFun := fun z => (z.1,z.2 + f z.1)
      invFun := fun z => (z.1,z.2 - f z.1)
      left_inv := fun z => Prod.ext rfl (add_sub_cancel_right ..)
      right_inv := fun z => Prod.ext rfl (sub_add_cancel ..)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (cf.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (cf.comp continuous_fst)) }
  let S := u '' frontier L
  let g := u.symm.trans H.symm
  have fstF : Formulas (Prod.fst : Plane × ℝ → Plane) := Formulas.affine (AffineMap.fst : Plane × ℝ →ᵃ[ℝ] Plane)
  have sndF : Formulas (Prod.snd : Plane × ℝ → ℝ) := Formulas.affine (AffineMap.snd : Plane × ℝ →ᵃ[ℝ] ℝ)
  have gf : AffineCharts g :=
    ⟨(Formulas.affine q.symm.toAffineMap).comp (fstF.pair (sndF.sub (ff.comp fstF))),
      (fstF.pair (sndF.add (ff.comp fstF))).comp (Formulas.affine q.toAffineMap)⟩
  have hs : g '' S = frontier (Prism.region q T (-2) 0) := by
    change (H.symm ∘ u.symm) '' (u '' frontier L) = frontier (H ⁻¹' L)
    rw [image_comp,show u.symm '' (u '' frontier L) = frontier L from u.toEquiv.symm_image_image _]
    exact (H.toEquiv.image_symm_eq_preimage _).trans (H.preimage_frontier _)
  obtain ⟨d,df,_⟩ := Prism.triangle_chart q s p (show (-2:ℝ) < 0 by norm_num)
  have hc := (finite_range s).isCompact_convexHull ℝ
  have rc : IsClosed (Prism.region q T (-2) 0) :=
    ((compact_triangle p).isClosed.prod isClosed_Icc).preimage H.continuous
  have m : Slicing.Marked s (g '' S) := by
    rw [hs]
    use onFrontier hc.isClosed rc d
    obtain ⟨A,hA⟩ := df
    exact ⟨A,fun x => hA ⟨x.val,hc.isClosed.frontier_subset x.2⟩⟩
  obtain ⟨t,ht,F,hd,levels⟩ := Slicing.section_of_marked s g gf m hab
  have tp := ha.trans_lt ht.1
  refine ⟨t,ht,F,hd,fun x => Iff.trans ?_ (levels x)⟩
  have mem : (x,t) ∈ S ↔ (x,t - f x) ∈ frontier L :=
    Set.mem_image_equiv (f := u.toEquiv)
  rw [mem]
  change f x = t ↔ (x,t - f x) ∈ frontier (T ×ˢ Icc (-2 : ℝ) 0)
  rw [frontier_prod_eq,(compact_triangle p).isClosed.closure_eq,isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-2:ℝ) ≤ 0)]
  constructor
  · intro he
    have hin : x ∈ interior T := by_contra fun hn => tp.ne ((outside x hn).symm.trans he)
    exact Or.inl ⟨interior_subset hin,by simp [he]⟩
  · rintro (⟨_,h⟩ | ⟨hx,h⟩)
    · rcases h with h|h
      · change t - f x = -2 at h
        linarith [bound x]
      · change t - f x = 0 at h
        linarith
    · have eq := outside x hx.2
      exact False.elim (tp.not_ge (by simpa [eq] using h.2))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
