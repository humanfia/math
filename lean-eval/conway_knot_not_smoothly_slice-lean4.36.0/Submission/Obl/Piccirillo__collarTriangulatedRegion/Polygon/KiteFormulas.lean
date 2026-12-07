import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PLMoves
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

open LeanEval.Topology.ClassificationOfSurfaces.Moise Set

/-- On the finite patch use the faces' formulas. Outside, include the identity formula. -/
private theorem formulas_of_patch {e : Plane ≃ₜ Plane} {S : Set Plane}
    (F : FinitePLHomeomorphOn e S) (hfix : EqOn e id Sᶜ) : Formulas e := by
  classical
  choose A hA using (fun s : F.complex.simplexes => F.affineOn s s.2)
  refine ⟨insert (AffineMap.id ℝ Plane) (Finset.univ.image A),fun x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp
      (F.support_eq.symm ▸ hx : x ∈ F.complex.support)
    let i : F.complex.simplexes := ⟨s,hs⟩
    exact ⟨A i,Finset.mem_insert_of_mem (Finset.mem_image_of_mem A (Finset.mem_univ i)),hA i hxs⟩
  · exact ⟨_,Finset.mem_insert_self ..,hfix hx⟩

theorem transportedKite_charts (a : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ) :
    AffineCharts (transportedThinKiteHomeomorph a δ hδ) := by
  let F := transportedThinKiteHomeomorphFinitePL a δ hδ
  have hfix := transportedThinKiteHomeomorph_eqOn_compl a δ hδ
  refine ⟨formulas_of_patch F hfix, formulas_of_patch
    (F.symm.congrSet (transportedThinKiteHomeomorph_image a δ hδ)) (fun x hx => ?_)⟩
  exact (transportedThinKiteHomeomorph a δ hδ).symm_apply_eq.mpr (hfix hx).symm

end Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
