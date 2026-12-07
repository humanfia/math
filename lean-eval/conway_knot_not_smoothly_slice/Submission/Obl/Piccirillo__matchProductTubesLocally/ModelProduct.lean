-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/ModelProduct.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.MarkedDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.SquareDiskCoordinates
import Submission.Obl.Piccirillo__matchProductTubesLocally.OpenExtension
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.Slide

/-! Transport compact disk matching into the interior of the square tube and
carry the concentric boundary product along the resulting ambient map. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.SquareTubeGeometry Submission.Lib.TorusRegions
open Submission.Lib.ChartMotion (transport_compact_support)
open Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct (map_product)

private theorem complex_tube_chart {s : ℝ} (hs : 0 ≤ s) (h₁ : s < 1) :
    ∃ (e : OpenPartialHomeomorph (Circle × ℂ) R3) (R : ℝ),
      e.source = univ ∧ e.target = interior tube ∧
      e '' (univ ×ˢ ({0} : Set ℂ)) = core ∧ e '' (univ ×ˢ closedBall 0 R) = sublevel s := by
  obtain ⟨d,ds,dt,dz,levels⟩ := OpenExtension.interior_tube_chart
  obtain ⟨R,dr⟩ := levels s hs h₁
  let c := squareDiskCoordinates
  let e := c.toOpenPartialHomeomorph.trans d
  have dom : e.source = univ := eq_univ_of_forall fun x => ⟨trivial,ds ▸ mem_univ _⟩
  have ran : e.target = interior tube := by
    rw [← dt]
    exact Set.ext fun _ => ⟨fun hx => hx.1,fun hx => ⟨hx,trivial⟩⟩
  have mapped (r : ℝ) : e '' (univ ×ˢ closedBall 0 r) = d '' productDisk r := by
    change (d ∘ squareDiskCoordinates) '' _ = _
    rw [image_comp,squareDiskCoordinates_disk]
  refine ⟨e,R,dom,ran,?_,(mapped R).trans dr⟩
  simpa using (mapped 0).trans dz

/-- Any chart sharing the model core cobounds a compact product with the
outer boundary of the model. -/
theorem product_of_same_core (straighten : LongitudeStraightening) (models : CylinderEndpointRealization)
    (p : Chart tube) (hm : p.mark = core) : HasBoundaryProduct p.carrier tube := by
  obtain ⟨s,H,hs,h₁,Hs,Ht,car,coreH⟩ := OpenExtension.match_interior_tube p hm
  obtain ⟨e,R,es,et,ez,er⟩ := complex_tube_chart hs.le h₁
  let f := (e.trans H).trans e.symm
  have full (x : Circle × ℂ) : x ∈ e.source := es ▸ mem_univ _
  have inside (x : Circle × ℂ) : e x ∈ interior tube := et ▸ e.map_source (full x)
  have forward (x : Circle × ℂ) : H (e x) ∈ e.target :=
    et.symm ▸ Ht ▸ H.map_source (Hs.symm ▸ inside x)
  have backward (x : Circle × ℂ) : H.symm (e x) ∈ e.target :=
    et.symm ▸ Hs ▸ H.map_target (Ht.symm ▸ inside x)
  have fs : f.source = univ := eq_univ_of_forall fun x => ⟨⟨full x,Hs.symm ▸ inside x⟩,forward x⟩
  have ft : f.target = univ := eq_univ_of_forall fun x => ⟨full x,Ht.symm ▸ inside x,backward x⟩
  let h := f.toHomeomorphOfSourceEqUnivTargetEqUniv fs ft
  have hc : h '' (univ ×ˢ ({0} : Set ℂ)) = univ ×ˢ {0} := by
    change (e.symm ∘ H ∘ e) '' _ = _
    rw [image_comp,image_comp,ez,coreH,← ez]
    exact e.symm_image_image_of_subset_source (fun x _ => full x)
  obtain ⟨g,L,hL,fix,agree⟩ := compact_centered_disk straighten models h hc R
  obtain ⟨v,vact,vfix⟩ := transport_compact_support e g L hL (fun x _ => full x) fix
  have inner : v '' sublevel s = p.carrier := calc
    v '' sublevel s = v '' (e '' (univ ×ˢ closedBall 0 R)) := congrArg _ er.symm
    _ = e '' (g '' (univ ×ˢ closedBall 0 R)) := image_comm fun x => vact x (full x)
    _ = e '' (h '' (univ ×ˢ closedBall 0 R)) := congrArg _ agree
    _ = H '' (e '' (univ ×ˢ closedBall 0 R)) := image_comm fun x => e.right_inv (forward x)
    _ = p.carrier := (congrArg (H '' ·) er).trans car
  have support : e '' L ⊆ tube := by
    rintro _ ⟨x,_,rfl⟩
    exact interior_subset (inside x)
  have off : EqOn v id tubeᶜ := vfix.mono (compl_subset_compl.mpr support)
  have outer : v '' tube = tube := by
    apply compl_injective
    rw [← v.image_compl,off.image_eq,image_id]
  have con : HasBoundaryProduct (sublevel s) tube := concentric_product hs h₁ (by norm_num)
  have prod := map_product v.toOpenPartialHomeomorph (sublevel_compact (h₁.trans (by norm_num)))
    (sublevel_compact (r:=1) (by norm_num)) (sublevel_mono h₁.le) (subset_univ _) con
  change HasBoundaryProduct (v '' sublevel s) (v '' tube) at prod
  rwa [inner,outer] at prod

end Submission.Obl.Piccirillo__matchProductTubesLocally
