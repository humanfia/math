import Mathlib
import ChallengeDeps
import LeanPool.JacobianDiffgeo.Path.Perturb
import LeanPool.JacobianDiffgeo.ProjectiveLine.Charts

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set Topology LeanEval.KnotTheory OnePoint
open scoped OnePoint

-- Adapted from LeanPool.JacobianDiffgeo, SphereTopology/SimplyConnectedP1.lean.
-- Perturb the loop off a pole, then contract it in the remaining plane chart.
private theorem simplyConnectedOnePoint : SimplyConnectedSpace (OnePoint ℂ) := by
  have hfin : IsSimplyConnected ({(∞ : OnePoint ℂ)}ᶜ) := by
    have h : IsSimplyConnected (univ : Set ℂ) :=
      (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
    simpa [← compl_infty] using isOpenEmbedding_coe.isEmbedding.isSimplyConnected_image.mpr h
  have hzero : IsSimplyConnected ({((0 : ℂ) : OnePoint ℂ)}ᶜ) := by
    have heq : ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) =
        RS.P1.inversionHomeomorph ⁻¹' {(∞ : OnePoint ℂ)}ᶜ := by
      ext p
      exact not_congr RS.P1.inversion_eq_infty_iff.symm
    rw [heq, Homeomorph.isSimplyConnected_preimage]
    exact hfin
  have := ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  refine simply_connected_iff_loops_nullhomotopic.mpr
    ⟨PathConnectedSpace.of_locallyPathConnectedSpace, fun x γ => ?_⟩
  obtain ⟨a, hxa, hcap⟩ : ∃ a : OnePoint ℂ, x ≠ a ∧ IsSimplyConnected ({a}ᶜ) := by
    by_cases hx : x = ∞
    · exact ⟨((0 : ℂ) : OnePoint ℂ), hx ▸ (coe_ne_infty (0 : ℂ)).symm, hzero⟩
    · exact ⟨∞, hx, hfin⟩
  obtain ⟨p, hp, hdis⟩ := RS.Loop.exists_homotopic_avoiding γ (finite_singleton a) hxa
  obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hcap).2 x p
    (fun t => disjoint_left.mp hdis (mem_range_self t))
  exact hp.trans ⟨F⟩

abbrev Puncture := ({0}ᶜ : Set R3)

theorem simplyConnectedPuncture : SimplyConnectedSpace Puncture := by
  let := simplyConnectedOnePoint
  let : SimplyConnectedSpace (Metric.sphere (0 : R3) 1) :=
    (onePointEquivSphereOfFinrankEq (V := ℂ) (by simp)).symm.toHomotopyEquiv.simplyConnectedSpace
  let : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))
  let e := (ContinuousMap.HomotopyEquiv.refl (Metric.sphere (0 : R3) 1)).prodCongr h
  exact ((homeomorphUnitSphereProd R3).toHomotopyEquiv.trans
    (e.trans (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)).simplyConnectedSpace

end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
