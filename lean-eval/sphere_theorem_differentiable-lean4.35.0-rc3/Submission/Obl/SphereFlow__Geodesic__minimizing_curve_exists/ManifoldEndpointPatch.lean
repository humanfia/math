import Mathlib

open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Patching preserves the full endpoint germs, so endpoint velocities are preserved too. -/
theorem exists_smooth_manifold_endpoint_patch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ χ ψ : ℝ → M} {L ε₀ ε₁ : ℝ} (hL : 0 < L) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 L))
    (hχ : ContMDiff 𝓘(ℝ, ℝ) I ∞ χ) (hψ : ContMDiff 𝓘(ℝ, ℝ) I ∞ ψ)
    (hleft : EqOn χ γ (Icc 0 ε₀)) (hright : EqOn ψ γ (Icc (L - ε₁) L)) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      c =ᶠ[𝓝 0] χ ∧ c =ᶠ[𝓝 L] ψ := by
  classical
  let c : ℝ → M := fun t => if t ≤ 0 then χ t else if L ≤ t then ψ t else γ t
  have hcγ : EqOn c γ (Icc 0 L) := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · have he : t = 0 := le_antisymm ht0 ht.1
      subst t
      simpa only [c, ite_eq_left le_rfl] using hleft (show (0 : ℝ) ∈ Icc 0 ε₀ from ⟨le_rfl, hε₀.le⟩)
    · by_cases htL : L ≤ t
      · have he : t = L := le_antisymm ht.2 htL
        subst t
        simpa only [c, ite_eq_right (not_le.mpr hL), ite_eq_left le_rfl] using
          hright (show L ∈ Icc (L - ε₁) L from ⟨by linarith, le_rfl⟩)
      · simp only [c, ite_eq_right ht0, ite_eq_right htL]
  have hzero : c =ᶠ[𝓝 0] χ := by
    filter_upwards [Iio_mem_nhds hε₀, Iio_mem_nhds hL] with u huε huL
    change u < ε₀ at huε
    change u < L at huL
    by_cases hu0 : u ≤ 0
    · simp only [c, ite_eq_left hu0]
    · simp only [c, ite_eq_right hu0, ite_eq_right (not_le.mpr huL)]
      exact (hleft ⟨(lt_of_not_ge hu0).le, huε.le⟩).symm
  have hlast : c =ᶠ[𝓝 L] ψ := by
    filter_upwards [Ioi_mem_nhds (show L - ε₁ < L by linarith), Ioi_mem_nhds hL] with u huε hu0
    change L - ε₁ < u at huε
    change 0 < u at hu0
    by_cases huL : L ≤ u
    · simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_left huL]
    · simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_right huL]
      exact (hright ⟨huε.le, (lt_of_not_ge huL).le⟩).symm
  refine ⟨c, ?_, hcγ, hzero, hlast⟩
  intro t
  by_cases ht0 : t < 0
  · apply (hχ t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht0] with u hu
    change u < 0 at hu
    simp only [c, ite_eq_left hu.le]
  by_cases he0 : t = 0
  · subst t
    exact (hχ 0).congr_of_eventuallyEq hzero
  have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm he0)
  by_cases htL : L < t
  · apply (hψ t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds htL] with u hu
    change L < u at hu
    simp only [c, ite_eq_right (not_le.mpr (hL.trans hu)), ite_eq_left hu.le]
  by_cases heL : t = L
  · subst t
    exact (hψ L).congr_of_eventuallyEq hlast
  have htlt : t < L := lt_of_le_of_ne (le_of_not_gt htL) heL
  apply (hγ.contMDiffAt (Icc_mem_nhds htpos htlt)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds htpos, Iio_mem_nhds htlt] with u hu0 huL
  change 0 < u at hu0
  change u < L at huL
  simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_right (not_le.mpr huL)]

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
