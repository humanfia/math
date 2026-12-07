-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PanelCut.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EndPanels
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EmbeddedCut

open Set Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A marked embedded cap meeting a sphere exactly along its boundary provides
both marked children and reconstruction from their unmarked fillings. -/
theorem marked_disk_surgery_on_rim (b : AffineBasis (Fin 4) ℝ R3) {S C : Set R3} (hm : Marked b S)
    (J : PolygonalCircle) (u : DiskPlane → R3) (d : J.closedRegion ≃ₜ C) (df : ChartFormulas d)
    (dg : ChartFormulas d.symm) (hd : ∀ x : J.closedRegion, x.val ∈ J.carrier → (d x).val = u x.val)
    (hc : ContinuousOn u J.carrier) (hi : InjOn u J.carrier) (hcon : S ∩ C = u '' J.carrier)
    (hproper : ¬ S ⊆ u '' J.carrier) :
    ∃ D : DiskDivision S J u, (∀ i, Marked b (D.side i ∪ C)) ∧
      ((∀ i, BoundsPLBall (D.side i ∪ C)) → BoundsPLBall S) := by
  obtain ⟨m,mf⟩ := hm
  obtain ⟨_,_,_,_,G,hG⟩ := marked_sphere_mesh b m mf
  obtain ⟨F,hF⟩ := df
  obtain ⟨D⟩ := divide_marked_sphere b m mf ⟨G,hG⟩ J u hc hi
    (hcon.symm.subset.trans inter_subset_left) hproper F (fun z hz => by
      let x : J.closedRegion := ⟨z,J.closedRegion_eq_union.symm.subset (Or.inr hz)⟩
      obtain ⟨L,hL,he⟩ := hF x
      exact ⟨L,hL,(hd x hz).symm.trans he⟩)
  refine ⟨D,fun i => ?_,?_⟩
  · have hinter : D.side i ∩ C = u '' J.carrier := Subset.antisymm
      ((inter_subset_inter_left C (D.side_subset i)).trans hcon.subset)
      (subset_inter (D.rim_subset i) (hcon.symm.subset.trans inter_subset_right))
    obtain ⟨e,he⟩ := D.cap_marking i d ⟨F,hF⟩ dg hd hinter
    exact ⟨m.trans e,mf.trans he⟩
  · obtain ⟨t,p,hp⟩ := Prism.polygon_chart J
    exact undo_embedded_disk b m mf J u D hcon t (p.trans d) (hp.trans ⟨F,hF⟩)

theorem marked_disk_surgery (b : AffineBasis (Fin 4) ℝ R3) {S C : Set R3} (hm : Marked b S)
    (J : PolygonalCircle) (u : DiskPlane → R3) (d : J.closedRegion ≃ₜ C) (df : ChartFormulas d)
    (dg : ChartFormulas d.symm) (hd : ∀ x : J.closedRegion, (d x).val = u x.val)
    (hc : ContinuousOn u J.carrier) (hi : InjOn u J.carrier) (hcon : S ∩ C = u '' J.carrier)
    (hproper : ¬ S ⊆ u '' J.carrier) :
    ∃ D : DiskDivision S J u, (∀ i, Marked b (D.side i ∪ C)) ∧
      ((∀ i, BoundsPLBall (D.side i ∪ C)) → BoundsPLBall S) :=
  marked_disk_surgery_on_rim b hm J u d df dg (fun x _ => hd x) hc hi hcon hproper

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Slicing

/-- The two remnants of a sphere cut at a clean horizontal rim, kept in slab
coordinates. The markings and fillings refer to the selected ambient chart. -/
structure PanelCut (b : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (S : Set Space)
    (J : PolygonalCircle) (t : ℝ) where
  side : Bool → Set Space
  closed : ∀ i, IsClosed (side i)
  cover : side false ∪ side true = S
  common : side false ∩ side true = J.carrier ×ˢ {t}
  marked : ∀ i, Marked b (g '' (side i ∪ capFace J t))
  undo : (∀ i, BoundsPLBall (g '' (side i ∪ capFace J t))) → BoundsPLBall (g '' S)

theorem cut_end_panel (b : AffineBasis (Fin 4) ℝ R3) (g : Space ≃ₜ R3) (hg : AffineCharts g)
    {S : Set Space} (hm : Marked b (g '' S)) (J : PolygonalCircle) (t : ℝ)
    (hcut : J.closedRegion ∩ (fun z => (z,t)) ⁻¹' S = J.carrier)
    (off : ∃ x ∈ S, x.2 ≠ t) : Nonempty (PanelCut b g S J t) := by
  let l : Plane →ᵃ[ℝ] Space := (AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane t)
  let u := g ∘ l
  let C := g '' capFace J t
  have hu : Continuous u := g.continuous.comp l.continuous_of_finiteDimensional
  have hi : Function.Injective u := fun x y he => congrArg Prod.fst (g.injective he)
  have him (K : Set Plane) : g '' (K ×ˢ ({t} : Set ℝ)) = u '' K := by
    ext y
    constructor
    · rintro ⟨⟨z,c⟩,⟨hz,ht⟩,he⟩
      change c = t at ht
      subst c
      exact ⟨z,hz,he⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨(z,t),⟨hz,rfl⟩,he⟩
  let d := compactImageChart J.isCompact_closedRegion u hu.continuousOn hi.injOn (him J.closedRegion).symm
  have df : ChartFormulas d := .of_ambient (hg.forward.comp (Formulas.affine l)) (fun _ => rfl)
  have de (x : J.closedRegion) : (d x).val = u x.val := rfl
  have dg : ChartFormulas d.symm := by
    apply ChartFormulas.of_ambient hg.backward.fst
    intro x
    have e : g (l (d.symm x).val) = x.val :=
      (de (d.symm x)).symm.trans (congrArg Subtype.val (d.apply_symm_apply x))
    have e' := congrArg g.symm e
    rw [g.symm_apply_apply] at e'
    exact congrArg Prod.fst e'
  have hcon : g '' S ∩ C = u '' J.carrier := by
    rw [← him,show C = g '' capFace J t from rfl,← image_inter g.injective]
    apply congrArg (g '' ·)
    ext x
    constructor
    · rintro ⟨hs,hx,ht⟩
      obtain ⟨z,c⟩ := x
      change c = t at ht
      subst c
      exact ⟨hcut.subset ⟨hx,hs⟩,rfl⟩
    · rintro ⟨hz,ht⟩
      obtain ⟨z,c⟩ := x
      change c = t at ht
      subst c
      exact ⟨(hcut.symm.subset hz).2,(hcut.symm.subset hz).1,rfl⟩
  have hproper : ¬ g '' S ⊆ u '' J.carrier := by
    obtain ⟨x,hx,hne⟩ := off
    intro h
    obtain ⟨z,_,he⟩ := h (mem_image_of_mem g hx)
    exact hne (congrArg Prod.snd (g.injective he).symm)
  obtain ⟨D,hmark,hundo⟩ := marked_disk_surgery b hm J u d df dg de hu.continuousOn hi.injOn hcon hproper
  let sides (i : Bool) := g ⁻¹' D.side i
  have child (i) : g '' (sides i ∪ capFace J t) = D.side i ∪ C := by
    rw [image_union,g.surjective.image_preimage]
  refine ⟨⟨sides,fun i => (D.compact_side i).isClosed.preimage g.continuous,?_,?_,
    fun i => (child i).symm ▸ hmark i,fun fill => hundo (fun i => child i ▸ fill i)⟩⟩
  · rw [← g.injective.preimage_image S,← D.cover]
    rfl
  · change g ⁻¹' (D.side false ∩ D.side true) = _
    rw [D.overlap,← him, g.injective.preimage_image]

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
