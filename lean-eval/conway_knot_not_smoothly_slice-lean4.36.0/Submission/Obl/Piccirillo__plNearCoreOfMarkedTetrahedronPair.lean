import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.Certificate
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.Charts
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.Pasting
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle
import Submission.Obl.Piccirillo__matchCollaredSolidTori
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

set_option linter.unusedVariables false

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

variable {D : Set R3} (e f : Chart D) (g : D ≃ₜ D) (hm : Carries g e.carrier f.carrier)

/-- Restrict the ambient map to the two tube carriers inside D. -/
private def tubeRestriction : carrierIn e ≃ₜ carrierIn f :=
  g.subtype (fun x => hm x)

/-- Express the restriction to the matched closed tubes in model coordinates. -/
def modelMap : tube ≃ₜ tube :=
  ((paramIn e).trans (tubeRestriction e f g hm)).trans (paramIn f).symm

/-- Install a boundary-compatible model filling and retain the exterior of the tube. -/
theorem pasteTube [CompactSpace D] (hg : FixesBoundary g) (v : tube ≃ₜ tube)
    (hb : ∀ z : tube, z.val ∈ frontier tube → v z = modelMap e f g hm z)
    (hv : Carries v core core) :
    ∃ k : D ≃ₜ D, FixesBoundary k ∧ Carries k e.mark f.mark ∧
      ∀ z : tube, k (paramIn e z).val = (paramIn f (v z)).val := by
  let w := ((paramIn e).symm.trans v).trans (paramIn f)
  have hw (x : carrierIn e) (hx : x.val ∈ frontier (carrierIn e)) : (w x).val = g x.val := by
    obtain ⟨z, rfl⟩ := (paramIn e).surjective x
    change (paramIn f (v ((paramIn e).symm (paramIn e z)))).val = _
    rw [(paramIn e).symm_apply_apply, hb z (frontier_in_chart e z hx)]
    change (paramIn f ((paramIn f).symm ((tubeRestriction e f g hm) (paramIn e z)))).val = _
    rw [(paramIn f).apply_symm_apply]
    rfl
  obtain ⟨k, hkin, hkout⟩ :=
    replaceOnClosed g (T := carrierIn f) (closed_carrierIn e) (fun x => hm x) w hw
  have hk (z : tube) : k (paramIn e z).val = (paramIn f (v z)).val := by
    rw [hkin]
    change (paramIn f (v ((paramIn e).symm (paramIn e z)))).val = _
    rw [(paramIn e).symm_apply_apply]
  refine ⟨k, ?_, ?_, hk⟩
  · intro x hx
    exact (hkout x (fun hxS => hx.2 (e.inside hxS))).trans (hg x hx)
  · intro x
    by_cases hx : x ∈ carrierIn e
    · obtain ⟨z, hz⟩ := (paramIn e).surjective ⟨x,hx⟩
      have heq : (paramIn e z).val = x := congrArg Subtype.val hz
      rw [← heq, hk]
      exact (mem_mark_iff e z).trans ((hv z).trans (mem_mark_iff f (v z)).symm)
    · rw [hkout x hx]
      exact iff_of_false (fun h => hx (mark_subset_carrier e h))
        (fun h => hx ((hm x).mpr (mark_subset_carrier f h)))

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

open Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

theorem Submission.Piccirillo.plNearCoreOfMarkedTetrahedronPair : ∀ (b : AffineBasis (Fin 4) ℝ LeanEval.KnotTheory.R3) (A B : Set LeanEval.KnotTheory.R3), A ⊆ interior (Submission.Lib.PolyhedralPairs.solid b) → B ⊆ interior (Submission.Lib.PolyhedralPairs.solid b) → Nonempty (Circle ≃ₜ A) → Nonempty (Circle ≃ₜ B) → Submission.Lib.PolyhedralPairs.HasEdgeTriangulation (Submission.Lib.PolyhedralPairs.solid b) A → Submission.Lib.PolyhedralPairs.HasEdgeTriangulation (Submission.Lib.PolyhedralPairs.solid b) B → ∀ h : (Submission.Lib.PolyhedralPairs.solid b) ≃ₜ (Submission.Lib.PolyhedralPairs.solid b), Submission.Lib.PolyhedralPairs.FixesBoundary h → Submission.Lib.PolyhedralPairs.Carries h A B → ∃ k : (Submission.Lib.PolyhedralPairs.solid b) ≃ₜ (Submission.Lib.PolyhedralPairs.solid b), Submission.Lib.PolyhedralPairs.FixesBoundary k ∧ Submission.Lib.PolyhedralPairs.Carries k A B ∧ Submission.Lib.PolyhedralPairs.PLNear k A := by
  intro b A B hA hB hCA hCB hTA hTB h hfix hAB
  let : CompactSpace (solid b) := isCompact_iff_compactSpace.mp
    ((finite_range b).isCompact_convexHull ℝ)
  obtain ⟨e, rfl, he⟩ := Submission.Piccirillo.productTubeOfEdgeCircle b A hA hCA hTA
  obtain ⟨f, rfl, hf⟩ := Submission.Piccirillo.productTubeOfEdgeCircle b B hB hCB hTB
  obtain ⟨g, hg, hm⟩ := Submission.Piccirillo.matchCollaredSolidTori b e f h hfix hAB
  obtain ⟨v, hb, hv, U, hU, hCU, hUM, hvU⟩ :=
    Submission.Piccirillo.fillModelSolidTorusBoundary (modelMap e f g hm)
  obtain ⟨k, hk, hmark, hchart⟩ := pasteTube e f g hm hg v hb hv
  refine ⟨k, hk, hmark, ?_⟩
  apply plNear_of_affineFormulas (U := e.coord '' U) k
  · exact isCompact_iff_compactSpace.mpr hCA.some.compactSpace
  · exact e.coord.isOpen_image_of_subset_source hU (hUM.trans e.definedOn)
  · exact image_mono hCU
  · exact (image_mono hUM).trans e.inside
  · exact chart_formulas e f v k he hf hchart hUM hvU
