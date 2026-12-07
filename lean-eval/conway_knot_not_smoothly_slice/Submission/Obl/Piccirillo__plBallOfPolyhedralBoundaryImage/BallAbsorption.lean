-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BallAbsorption.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RoofBlockChart
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskRoof
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallChart
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Flatten

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Attach or excise a PL ball along a marked facet of a compact collared
region. The region may have arbitrary topology. The map fixes boundary points
away from the attaching disk. -/
theorem absorb_marked_ball {E B : Set R3} (hc : IsCompact E) (c : Unfolding E)
    [ChartedSpace ModelPlane (frontier E)] (b : AffineBasis (Fin 3) ℝ ModelPlane)
    (q : solid (Pyramid.basis b) ≃ₜ B) (hq : HasAffineFormulas q (solid (Pyramid.basis b)))
    (hi : HasAffineFormulas q.symm B) (hD : E ∩ B ⊆ frontier E)
    (hmark : ∀ x : solid (Pyramid.basis b), (q x).val ∈ E ↔ (FacetRoof.coords b x.val).2 = 0) :
    ∃ g : E ≃ₜ (E ∪ B : Set R3), HasAffineFormulas g E ∧
      ∀ x : E, x.val ∈ frontier E \ B → (g x).val = x.val := by
  obtain ⟨d,k,hk,hkd,hd⟩ := FacetRoof.marked_facet_chart b q hi hmark
  obtain ⟨h,hf,hcon,hb,hh,hz⟩ := roof_on_surface b d hD k hk hkd
  obtain ⟨v,u,hu,hvu,hv⟩ := FacetRoof.block_chart b d k hk hkd h hh fun x => (hb x).1
  obtain ⟨a,ha,hqa⟩ := extend_chart_formulas q hq
  have hB : IsCompact B := by
    let _ : CompactSpace (solid (Pyramid.basis b)) :=
      isCompact_iff_compactSpace.mp ((finite_range (Pyramid.basis b)).isCompact_convexHull ℝ)
    exact isCompact_iff_compactSpace.mpr q.compactSpace
  have hbase (x : R3) (hx : x ∈ E ∩ B) :
      ((v.trans q) ⟨(x,0),hx,le_rfl,(hb x).1⟩).val = x := by
    let y : (E ∩ B : Set R3) := ⟨x,hx⟩
    let p : roofBlock (E ∩ B) h := ⟨(x,0),hx,le_rfl,(hb x).1⟩
    let u := d.symm y
    have he : v p = ⟨linkLift u.val,(FacetRoof.base_mem b _).mpr u.2⟩ := Subtype.ext (hv y)
    exact (congrArg (fun z => (q z).val) he).trans ((hd u).symm.trans
      (congrArg (fun z : (E ∩ B : Set R3) => z.val) (d.apply_symm_apply y)))
  obtain ⟨g,hg,hfix⟩ := absorb_parametrized_roof hc hB c h hf hcon hb hD hz (v.trans q)
    (a ∘ u) (ha.comp hu) (fun z => (hqa (v z)).symm.trans (congrArg a (hvu z))) hbase Subset.rfl
  exact ⟨g,hg,fun x hx => hfix x ⟨hx.1,fun h => hx.2 h.2⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
