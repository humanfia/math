-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/Solid.lean.
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open LeanEval.KnotTheory Set Function Filter
open Submission.Lib.PolyhedralPairs Submission.Lib.PolygonalMoves
open scoped Topology Pointwise

/-- Enclose the entire support and both marked carriers strictly inside one tetrahedron. -/
theorem enclosing_solid {K : Set R3} (hK : IsCompact K) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, K ⊆ interior (solid b) := by
  have hbasis := exists_mem_interior_convexHull_affineBasis
    (x := (0 : R3)) (s := univ) univ_mem
  have hd : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [hd] at hbasis
  obtain ⟨b, hb, _⟩ := hbasis
  have hv := (NormedSpace.isVonNBounded_iff ℝ).mpr hK.isBounded
  obtain ⟨r, hr, h⟩ := (hv (isOpen_interior.mem_nhds hb)).exists_pos
  refine ⟨Units.mk0 r hr.ne' • b, ?_⟩
  simpa [solid, Pi.smul_def, range_smul, convexHull_smul, interior_smul₀ hr.ne',
    abs_of_pos hr] using h r (by simp [abs_of_pos hr])

/-- A compactly supported map restricts to the enclosing region and fixes its frontier. -/
theorem restrict_supported {D K : Set R3} (h : R3 ≃ₜ R3) (hKD : K ⊆ interior D)
    (hfix : EqOn h id Kᶜ) :
    ∃ k : D ≃ₜ D, FixesBoundary k ∧ ∀ x : D, (k x : R3) = h x := by
  have he' {x : R3} (hx : x ∉ D) : h x = x := hfix fun hxK => hx (interior_subset (hKD hxK))
  have hD : h '' D = D := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      exact hn ((h.injective (he' hn)).symm ▸ hx)
    · intro x hx
      refine ⟨h.symm x, ?_, h.apply_symm_apply _⟩
      by_contra hn
      exact hn (by rwa [← he' hn, h.apply_symm_apply])
  let k := (h.image D).trans (Homeomorph.setCongr hD)
  refine ⟨k, ?_, fun _ => rfl⟩
  intro x hx
  exact Subtype.ext (hfix (fun hmem => hx.2 (hKD hmem)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
