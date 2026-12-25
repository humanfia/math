import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

/-- The one dimensional viscosity convexity argument, in the exact slope form
needed here. A concave quadratic above a chord gives an interior upper test. -/
lemma slope_monotone_of_quadratic_tests {g : ℝ → ℝ}
    (hc : ContinuousOn g (Set.Ici 0))
    (htest : ∀ z : ℝ, 0 < z → ∀ a b c : ℝ,
      a + b * z + c * z ^ 2 = g z →
      (∀ᶠ s : ℝ in 𝓝 z, g s ≤ a + b * s + c * s ^ 2) → 0 ≤ c)
    (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    (g r - g 0) / r ≤ (g R - g 0) / R := by
  have hR : 0 < R := hr.trans_le hrR
  rcases hrR.eq_or_lt with rfl | hrR
  · exact le_rfl
  by_contra! hbad
  let k := (g R - g 0) / R
  have hgap : 0 < g r - (g 0 + k * r) := by
    have hh := (lt_div_iff₀ hr).mp hbad
    dsimp [k]
    linarith only [hh]
  let ε := (g r - (g 0 + k * r)) / (2 * r * (R - r))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let q : ℝ → ℝ := fun s => g 0 + (k + ε * R) * s + (-ε) * s ^ 2
  have hq0 : q 0 = g 0 := by simp [q]
  have hkR : k * R = g R - g 0 := by dsimp [k]; field_simp
  have hqR : q R = g R := by dsimp [q]; nlinarith only [hkR]
  have hqr : q r < g r := by
    have heq : ε * (2 * r * (R - r)) = g r - (g 0 + k * r) := by
      dsimp [ε]
      field_simp
    dsimp [q]
    nlinarith only [heq, hgap]
  have hgc : ContinuousOn g (Set.Icc 0 R) :=
    hc.mono (fun x hx => hx.1)
  have hqc : ContinuousOn q (Set.Icc 0 R) := by dsimp [q]; fun_prop
  have hcont : ContinuousOn (fun s => g s - q s) (Set.Icc 0 R) := hgc.sub hqc
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp [hR.le]⟩ hcont
  have hm : 0 < g z - q z := by
    have hh := hmax (show r ∈ Set.Icc 0 R from ⟨hr.le, hrR.le⟩)
    change g r - q r ≤ g z - q z at hh
    linarith only [hh, hqr]
  have hz0 : 0 < z := by
    rcases hz.1.eq_or_lt with hzero | hpos
    · rw [← hzero, hq0] at hm
      linarith
    · exact hpos
  have hzR : z < R := by
    rcases hz.2.eq_or_lt with hzero | hpos
    · rw [hzero, hqR] at hm
      linarith
    · exact hpos
  have htouch : (g 0 + (g z - q z)) + (k + ε * R) * z + (-ε) * z ^ 2 = g z := by
    dsimp [q]
    ring
  have hupper : ∀ᶠ s : ℝ in 𝓝 z,
      g s ≤ (g 0 + (g z - q z)) + (k + ε * R) * s + (-ε) * s ^ 2 := by
    filter_upwards [Ioo_mem_nhds hz0 hzR] with s hs
    have hh := hmax (show s ∈ Set.Icc 0 R from ⟨hs.1.le, hs.2.le⟩)
    change g s - q s ≤ g z - q z at hh
    dsimp [q] at hh ⊢
    linarith only [hh]
  have hh := htest z hz0 (g 0 + (g z - q z)) (k + ε * R) (-ε) htouch hupper
  linarith only [hh, hε]

end Submission.Obl.iharm_constant_slope_comparison
