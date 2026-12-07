import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology
variable {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.fderiv_parameter_of_transport, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/TransportDerivative.lean:13-42, lib 73afa41051ce.
theorem fderiv_parameter_of_transport {u : A × G → ℝ} {g : G → ℝ}
    {x : G} {v : A} {γ : ℝ → G} {r : ℝ}
    (hu : DifferentiableAt ℝ u (0, x))
    (hbase : (fun y => u (0, y)) =ᶠ[𝓝 x] g)
    (hγ : DifferentiableAt ℝ γ 0) (hγ₀ : γ 0 = x)
    (hpath : HasDerivAt (fun t => g (γ t)) r 0)
    (htransport : (fun t : ℝ => u (t • v, γ t)) =ᶠ[𝓝 0] fun _ => g x) :
    fderiv ℝ u (0, x) (v, 0) = -r := by
  let b := deriv γ 0
  have hγd : HasDerivAt γ b 0 := hγ.hasDerivAt
  have hfixed : HasDerivAt (fun t : ℝ => ((0 : A), γ t)) (0, b) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : A)).prodMk hγd
  have hfull : HasDerivAt (fun t : ℝ => (t • v, γ t)) (v, b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).prodMk hγd
  have hu' : HasFDerivAt u (fderiv ℝ u (0, x)) (0, γ 0) := by
    simpa only [hγ₀] using hu.hasFDerivAt
  have hs := hu'.comp_hasDerivAt 0 hfixed
  have he : (fun t => u (0, γ t)) =ᶠ[𝓝 0] fun t => g (γ t) := by
    have hc : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt
    exact hbase.comp_tendsto hc
  have hsval : fderiv ℝ u (0, x) (0, b) = r :=
    (hs.congr_of_eventuallyEq he.symm).unique hpath
  have hu'' : HasFDerivAt u (fderiv ℝ u (0, x)) ((0 : ℝ) • v, γ 0) := by
    simpa only [zero_smul, hγ₀] using hu.hasFDerivAt
  have hf := hu''.comp_hasDerivAt 0 hfull
  have hfval : fderiv ℝ u (0, x) (v, b) = 0 :=
    (hf.congr_of_eventuallyEq htransport.symm).unique (hasDerivAt_const (0 : ℝ) (g x))
  have hsplit : (v, b) = (v, (0 : G)) + (0, b) := by simp
  rw [hsplit, map_add, hsval] at hfval
  exact eq_neg_of_add_eq_zero_left hfval

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
