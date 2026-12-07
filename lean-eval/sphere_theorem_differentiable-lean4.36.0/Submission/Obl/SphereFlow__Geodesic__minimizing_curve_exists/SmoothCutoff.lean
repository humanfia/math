import Mathlib

open Set Filter
open scoped ContDiff Topology Manifold

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A smooth map on a neighborhood admits a compactly supported smooth representative near
its center. -/
theorem exists_compact_smooth_eventuallyEq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 p] f := by
  have hUn := hU.mem_nhds hp
  obtain ⟨ρ, hρ, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) hUn).mem_iff.mp hUn
  have hρsmooth : ContDiff ℝ ∞ (ρ : E → ℝ) := ρ.contMDiff.contDiff
  refine ⟨fun z => ρ z • f z, ?_, ρ.hasCompactSupport.smul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hρsmooth.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hz))
    · have hzero : (ρ : E → ℝ) =ᶠ[𝓝 z] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hρ h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hzero] with w hw
      simp only [Pi.zero_apply] at hw
      simp [hw]
  · filter_upwards [ρ.eventuallyEq_one] with z hz
    simpa only [hz, Pi.one_apply, one_smul]

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
