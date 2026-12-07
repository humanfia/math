import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Smooth endpoint extensions that agree on short inner intervals can be patched with a
curve smooth on the closed interval. The resulting global curve preserves a specified range. -/
theorem exists_smooth_endpoint_patch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {γ χ ψ : ℝ → E} {L ε₀ ε₁ : ℝ} (hL : 0 < L)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 L)) (hγU : MapsTo γ (Icc 0 L) U)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχU : ∀ t, χ t ∈ U) (hψU : ∀ t, ψ t ∈ U)
    (hleft : EqOn χ γ (Icc 0 ε₀)) (hright : EqOn ψ γ (Icc (L - ε₁) L)) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ EqOn c γ (Icc 0 L) ∧ ∀ t, c t ∈ U := by
  classical
  let c : ℝ → E := fun t => if t ≤ 0 then χ t else if L ≤ t then ψ t else γ t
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
  have hcU (t : ℝ) : c t ∈ U := by
    by_cases ht0 : t ≤ 0
    · simpa only [c, ite_eq_left ht0] using hχU t
    · by_cases htL : L ≤ t
      · simpa only [c, ite_eq_right ht0, ite_eq_left htL] using hψU t
      · simpa only [c, ite_eq_right ht0, ite_eq_right htL] using
          hγU ⟨(lt_of_not_ge ht0).le, (lt_of_not_ge htL).le⟩
  refine ⟨c, ?_, hcγ, hcU⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht0 : t < 0
  · apply hχ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht0] with u hu
    change u < 0 at hu
    simp only [c, ite_eq_left (le_of_lt hu)]
  by_cases he0 : t = 0
  · subst t
    apply hχ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hε₀, Iio_mem_nhds hL] with u huε huL
    change u < ε₀ at huε
    change u < L at huL
    by_cases hu0 : u ≤ 0
    · simp only [c, ite_eq_left hu0]
    · simp only [c, ite_eq_right hu0, ite_eq_right (not_le.mpr huL)]
      exact (hleft ⟨(lt_of_not_ge hu0).le, (le_of_lt huε)⟩).symm
  have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm he0)
  by_cases htL : L < t
  · apply hψ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds htL] with u hu
    change L < u at hu
    simp only [c, ite_eq_right (not_le.mpr (hL.trans hu)), ite_eq_left (le_of_lt hu)]
  by_cases heL : t = L
  · subst t
    apply hψ.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show L - ε₁ < L by linarith), Ioi_mem_nhds hL] with u huε hu0
    change L - ε₁ < u at huε
    change 0 < u at hu0
    by_cases huL : L ≤ u
    · simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_left huL]
    · simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_right huL]
      exact (hright ⟨(le_of_lt huε), (lt_of_not_ge huL).le⟩).symm
  have htlt : t < L := lt_of_le_of_ne (le_of_not_gt htL) heL
  apply (hγ.contDiffAt (Icc_mem_nhds htpos htlt)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds htpos, Iio_mem_nhds htlt] with u hu0 huL
  change 0 < u at hu0
  change u < L at huL
  simp only [c, ite_eq_right (not_le.mpr hu0), ite_eq_right (not_le.mpr huL)]

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
