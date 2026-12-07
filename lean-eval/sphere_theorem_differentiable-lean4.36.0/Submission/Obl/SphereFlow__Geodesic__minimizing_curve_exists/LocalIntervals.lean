import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Each point of a nondegenerate closed interval has an arbitrarily short nondegenerate
closed relative neighborhood contained in the original interval. -/
theorem exists_short_closed_interval {L τ R : ℝ} (hL : 0 < L)
    (hτ : τ ∈ Icc 0 L) (hR : 0 < R) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ τ ∈ Icc a b ∧
      Icc a b ∈ 𝓝[Icc (0 : ℝ) L] τ ∧
      (∀ r ∈ Icc a b, |r - τ| < R / 3) ∧ b - a < R / 3 := by
  let ε := R / 12
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε < R / 3 := by dsimp [ε]; linarith
  have h2εR : 2 * ε < R / 3 := by dsimp [ε]; linarith
  let a := max 0 (τ - ε)
  let b := min L (τ + ε)
  have hab : a < b := by
    apply max_lt
    · exact lt_min hL (by linarith [hτ.1])
    · exact lt_min (by linarith [hτ.2]) (by linarith)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ L := min_le_left _ _
  have hτab : τ ∈ Icc a b :=
    ⟨max_le hτ.1 (by linarith), le_min hτ.2 (by linarith)⟩
  have hleft : τ - ε ≤ a := le_max_right _ _
  have hright : b ≤ τ + ε := min_le_right _ _
  refine ⟨a, b, ha, hab, hb, hτab, ?_, ?_, by linarith⟩
  · have hJ : Ioo (τ - ε) (τ + ε) ∈ 𝓝 τ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ] with r hr hJr
    exact ⟨max_le hr.1 hJr.1.le, le_min hr.2 hJr.2.le⟩
  · intro r hr
    rw [abs_lt]
    constructor <;> linarith [hr.1, hr.2]

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
