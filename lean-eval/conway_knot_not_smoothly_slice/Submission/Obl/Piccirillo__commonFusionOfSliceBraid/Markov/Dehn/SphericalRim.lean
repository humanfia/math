import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.Schoenflies
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceOpenness
import Mathlib.Analysis.Convex.GaugeRescale

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Metric Topology LeanEval.KnotTheory
open _root_.Schoenflies (IsJordanCurve)
open Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph (jordan_schoenflies_of_homeomorph isJordanCurve_sphere)

private abbrev EPlane := EuclideanSpace ℝ (Fin 2)

/-- Composing the parametrized Jordan loop with an embedding preserves its
Jordan property even when the embedding is only defined on the curve. -/
theorem jordan_embedding_range {J : Set EPlane} (jordan : IsJordanCurve J)
    (f : C(J,EPlane)) (inj : Injective f) : IsJordanCurve (range f) := by
  classical
  let g (x : EPlane) := if hx : x ∈ J then f ⟨x,hx⟩ else 0
  have val (x : J) : g x.val = f x := by simp [g,x.property]
  have cont : ContinuousOn g J := continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr (fun x => (val x).symm))
  have ig : InjOn g J := fun x hx y hy eq => congrArg Subtype.val (inj ((val ⟨x,hx⟩).symm.trans (eq.trans (val ⟨y,hy⟩))))
  obtain ⟨a,loop,curve⟩ := jordan
  have maps : MapsTo a (Icc (0:ℝ) 1) J := image_subset_iff.mp curve.subset
  refine ⟨g ∘ a,⟨cont.comp loop.continuousOn maps,congrArg g loop.closes,ig.comp loop.injOn
    (maps.mono_left Ico_subset_Icc_self)⟩,?_⟩
  change (fun x => g (a x)) '' (Icc (0:ℝ) 1) = range f
  rw [← image_image g a,curve]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,(val ⟨y,hy⟩).symm⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,val y⟩

/-- A compact convex plane region with interior has a Jordan frontier. -/
theorem jordan_convex_frontier {C : Set EPlane} (compact : IsCompact C) (conv : Convex ℝ C)
    (inside : (interior C).Nonempty) : IsJordanCurve (frontier C) := by
  obtain ⟨h,_,_,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv inside compact.isBounded
  let g : C(sphere (0:EPlane) 1,EPlane) := ⟨fun z => h.symm z.val,h.symm.continuous.comp continuous_subtype_val⟩
  have rg : range g = frontier C := by
    change range (h.symm ∘ (Subtype.val : sphere (0:EPlane) 1 → EPlane)) = _
    rw [range_comp,Subtype.range_coe,← rim]
    exact h.symm_image_image _
  exact rg ▸ jordan_embedding_range isJordanCurve_sphere g (h.symm.injective.comp Subtype.val_injective)

private theorem missing_point {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace EPlane X]
    {J : Set EPlane} (jordan : IsJordanCurve J) (thin : interior J = ∅) (c : C(J,X)) (inj : Injective c) :
    ∃ p : X, p ∉ range c := by
  classical
  by_contra! full
  have onto : Surjective c := fun x => full x
  let := isCompact_iff_compactSpace.mp jordan.isCompact
  let e : J ≃ₜ X := (show Continuous (Equiv.ofBijective c ⟨inj,onto⟩) from c.continuous).homeoOfEquivCompactToT2
  let f (x : (univ : Set X)) := (e.symm x.val).val
  have openF := Piccirillo__plBallOfPolyhedralBoundaryImage.open_surface_range isOpen_univ f
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val))
    (Subtype.val_injective.comp (e.symm.injective.comp Subtype.val_injective))
  have img : range f = J := by
    apply Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact (e.symm x.val).property)
    intro z hz
    exact ⟨⟨e ⟨z,hz⟩,mem_univ _⟩,congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)⟩
  rw [img] at openF
  exact jordan.nonempty.ne_empty (openF.interior_eq.symm.trans thin)

/-- A parametrized Jordan rim on a two-sphere extends over an entire
punctured-sphere chart. In these plane coordinates either side of the given
source rim can be restricted without changing its marking. -/
theorem spherical_rim_chart {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace EPlane X]
    (e : X ≃ₜ sphere (0 : R3) 1) {J : Set EPlane} (jordan : IsJordanCurve J)
    (thin : interior J = ∅) (c : C(J,X)) (inj : Injective c) :
    ∃ (p : X) (H : EPlane ≃ₜ ({p}ᶜ : Set X)), ∀ z : J, (H z.val).val = c z := by
  classical
  obtain ⟨p,away⟩ := missing_point jordan thin c inj
  let := isCompact_iff_compactSpace.mp jordan.isCompact
  let : Fact (Module.finrank ℝ R3 = 2+1) := ⟨by simp [R3]⟩
  let t := e.subtype (p := fun x => x ≠ p) (q := fun x => x ≠ e p) (fun _ => e.injective.ne_iff.symm)
  let P : ({p}ᶜ : Set X) ≃ₜ EPlane := t.trans ((Homeomorph.setCongr (stereographic'_source (n := 2) (e p)).symm).trans
    ((stereographic' 2 (e p)).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (e p))).trans (Homeomorph.Set.univ _))))
  let g : C(J,({p}ᶜ : Set X)) := ⟨fun z => ⟨c z,fun eq => away ⟨z,eq⟩⟩,c.continuous.subtype_mk _⟩
  let f : C(J,EPlane) := ⟨fun z => P (g z),P.continuous.comp g.continuous⟩
  have fi : Injective f := fun x y eq => inj (congrArg Subtype.val (P.injective eq))
  let k := (f.continuous.isClosedEmbedding fi).isEmbedding.toHomeomorph
  obtain ⟨G,mark⟩ := jordan_schoenflies_of_homeomorph jordan (jordan_embedding_range jordan f fi) k
  refine ⟨p,G.trans P.symm,fun z => ?_⟩
  change (P.symm (G z.val)).val = _
  rw [mark z]
  exact congrArg Subtype.val (P.symm_apply_apply (g z))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
