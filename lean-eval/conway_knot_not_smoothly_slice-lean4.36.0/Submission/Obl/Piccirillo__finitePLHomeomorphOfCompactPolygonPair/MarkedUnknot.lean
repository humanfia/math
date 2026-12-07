import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonDiskUnknot
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplexRimExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TriangleFrame

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
noncomputable section

/-- Embed the plane of a prescribed source polygon at height zero. -/
def planeAtZero : LinkPlane →ᵃ[ℝ] R3 :=
  Pyramid.pack.toAffineEquiv.toAffineMap.comp
    ((AffineMap.id ℝ LinkPlane).prod (AffineMap.const ℝ LinkPlane 0))

theorem charts_of_formulas {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
    (h : V ≃ₜ W) (fh : Formulas h) : AffineCharts h := by
  let u := (h.image univ).trans (Homeomorph.setCongr (show h '' univ = univ by rw [image_univ,h.surjective.range_eq]))
  obtain ⟨F,hF⟩ := fh
  obtain ⟨G,hG⟩ := inverse_formulas_of_closed_source u isClosed_univ (by simp) F
    (fun x => hF x.val)
  refine ⟨⟨F,hF⟩,G,fun x => ?_⟩
  exact hG ⟨x,mem_univ _⟩

private theorem triangle_placement (b : AffineBasis (Fin 3) ℝ LinkPlane) {u v w : R3}
    (hi : Independent u v w) : ∃ k : R3 ≃ᵃ[ℝ] R3,
      (k.toAffineMap.comp Pyramid.lift) '' frontier (convexHull ℝ (range b)) = boundaryEdges {u,v,w} := by
  obtain ⟨C,C₁,C₂,C₃⟩ := ThinTriangle.frame_of_triangle hi
  let k := ShellDisk.changeFrame (Pyramid.basis b) C
  have val (i : Fin 3) : k (Pyramid.lift (b i)) = C i.succ :=
    ShellDisk.changeFrame_vertex (Pyramid.basis b) C i.succ
  refine ⟨k,?_⟩
  rw [DiskModel.triangleRim_image (a := w) (b := u) (c := v) b (k.toAffineMap.comp Pyramid.lift) (by
    intro i
    change k (Pyramid.lift (b i)) = _
    rw [val]
    fin_cases i
    exacts [C₁,C₂,C₃]),boundaryEdges_three]
  change (side w u ∪ side w v) ∪ side v u = (side u v ∪ side v w) ∪ side w u
  rw [show side w v = side v w from segment_symm ..,show side v u = side u v from segment_symm ..]
  ac_rfl

/-- A specified PL parametrization of an unknotted physical polygon by a
planar perimeter extends pointwise to a global PL ambient chart. -/
theorem realize_marked_unknot (J : Moise.PolygonalCircle) {K : Set R3}
    (clock : J.carrier ≃ₜ K) (pieces : ChartFormulas clock)
    {g : R3 ≃ₜ R3} (pl : FinitePL g) {u v w : R3} (ind : Independent u v w)
    (flat : g '' K = boundaryEdges {u,v,w}) :
    ∃ Q : R3 ≃ₜ R3, AffineCharts Q ∧
      ∀ x : J.carrier, Q (planeAtZero x.val) = (clock x).val := by
  classical
  obtain ⟨q,qf,⟨T,⟨s,hind,eT⟩,rim,-⟩,-⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let b : AffineBasis (Fin 3) ℝ LinkPlane :=
    ⟨s,hind,hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  let D := convexHull ℝ (range b)
  have qT : q '' J.carrier = frontier D := rim.trans (congrArg frontier eT)
  let c := (q.image J.carrier).trans (Homeomorph.setCongr qT)
  let f := (g.image K).trans (Homeomorph.setCongr flat)
  obtain ⟨k,hk⟩ := triangle_placement b ind
  let p := k.toAffineMap.comp Pyramid.lift
  have pi : Injective p := k.injective.comp (fun _ _ eq =>
    congrArg Prod.fst (Pyramid.pack.injective eq))
  obtain ⟨n,left⟩ := DiskModel.Meridian.affine_retraction p pi
  have dcom : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  let m := compactImageChart (dcom.of_isClosed_subset isClosed_frontier dcom.isClosed.frontier_subset)
    p p.continuous_of_finiteDimensional.continuousOn pi.injOn hk
  have inv (y : boundaryEdges {u,v,w}) : (m.symm y).val = n y.val := by
    have eq : p (m.symm y).val = y.val := congrArg Subtype.val (m.apply_symm_apply y)
    rw [← eq,left]
  have gfw : Formulas g := ((finitePL_iff_formulas g).mp pl).2
  have gi : Formulas g.symm := ((finitePL_iff_formulas g.symm).mp (finitePL_symm pl)).2
  let e := ((c.symm.trans clock).trans f).trans m.symm
  have fe : ChartFormulas e :=
    (((ChartFormulas.of_ambient qf.backward (d := c.symm) (fun _ => rfl)).trans pieces).trans
      (ChartFormulas.of_ambient gfw (d := f) (fun _ => rfl))).trans
        (ChartFormulas.of_ambient (Formulas.affine n) inv)
  obtain ⟨G,gp,agree⟩ := RimCone.simplex_rim_extension b dcom (convex_convexHull ..)
    ⟨_,b.centroid_mem_interior_convexHull⟩ e fe
  let H := (q.trans G).prodCongr (Homeomorph.addLeft (1:ℝ))
  let pack := Pyramid.pack.toContinuousLinearEquiv.toHomeomorph
  let Q := (((pack.symm.trans H).trans pack).trans k.toContinuousAffineEquiv.toHomeomorph).trans g.symm
  have pH : Formulas H :=
    ((gp.comp qf.forward).comp Formulas.id.fst).pair
      ((Formulas.const (1:ℝ)).add Formulas.id.snd)
  have pQ : Formulas Q := gi.comp ((Formulas.affine k.toAffineMap).comp
    ((Formulas.affine Pyramid.pack.toAffineEquiv.toAffineMap).comp
      (pH.comp (Formulas.affine Pyramid.pack.symm.toAffineEquiv.toAffineMap))))
  refine ⟨Q,charts_of_formulas Q pQ,fun x => ?_⟩
  have h₁ := agree (c x)
  have onRim : G (q x.val) = (m.symm (f (clock x))).val := by
    change G (q x.val) = (m.symm (f (clock (c.symm (c x))))).val at h₁
    rwa [c.symm_apply_apply] at h₁
  apply g.symm_apply_eq.mpr
  change k (Pyramid.pack (H (Pyramid.pack.symm (Pyramid.pack (x.val,0))))) = g (clock x).val
  rw [Pyramid.pack.symm_apply_apply]
  change k (Pyramid.pack (G (q x.val),1+0)) = _
  rw [add_zero,onRim]
  exact congrArg Subtype.val (m.apply_symm_apply (f (clock x)))

/-- The marked chart is available from a finite-affine embedded filling
of any planar polygon with the prescribed physical boundary as its image. -/
theorem marked_ambient_of_disk (I J : Moise.PolygonalCircle) (f : LinkPlane → R3)
    (cf : ContinuousOn f I.closedRegion) (inj : InjOn f I.closedRegion)
    (F : Finset (LinkPlane →ᵃ[ℝ] R3)) (sel : ∀ x ∈ I.closedRegion, ∃ A ∈ F, f x = A x)
    (clock : J.carrier ≃ₜ (f '' I.carrier)) (hf : ChartFormulas clock) :
    ∃ Q : R3 ≃ₜ R3, AffineCharts Q ∧ ∀ x : J.carrier, Q (planeAtZero x.val) = (clock x).val := by
  obtain ⟨g,u,v,w,pl,ind,flat⟩ := ambient_unknot_of_polygon I f cf inj F sel
  exact realize_marked_unknot J clock hf pl ind flat

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
