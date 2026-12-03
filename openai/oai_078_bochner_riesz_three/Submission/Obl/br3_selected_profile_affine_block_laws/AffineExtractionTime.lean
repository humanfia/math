import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Set
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Differentiability at the base time controls each fixed block prefix. -/
theorem time_prefix_derivative_limit {S : ℝ → ℝ} {u s : ℝ}
    (HS : HasDerivAt S s u) {h : ℕ → ℝ} (hh : ∀ l, 0 < h l)
    (hlim : Tendsto h atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun l => (S (u + h l * a) - S u) / h l) atTop (𝓝 (s * a)) := by
  have Haff : HasDerivAt (fun t : ℝ => u + t * a) a 0 := by
    simpa only [one_mul, id_eq] using! ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u
  have Hcomp : HasDerivAt (fun t : ℝ => S (u + t * a)) (s * a) 0 := by
    simpa only [Function.comp_def] using! HS.comp_of_eq 0 Haff (by simp)
  have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hh⟩
  have H := Hcomp.tendsto_slope_zero_right.comp ht
  simpa only [Function.comp_def, zero_add, zero_mul, mul_zero, add_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using! H

/-- The same derivative controls every fixed pair of parameter prefixes,
which is the exponent needed for the tied joint child comparison. -/
theorem time_child_derivative_limit {S : ℝ → ℝ} {u s : ℝ}
    (HS : HasDerivAt S s u) {h : ℕ → ℝ} (hh : ∀ l, 0 < h l)
    (hlim : Tendsto h atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun l => (S (u + h l * b) - S (u + h l * a)) / h l)
      atTop (𝓝 (s * (b - a))) := by
  have H := (time_prefix_derivative_limit HS hh hlim b).sub
    (time_prefix_derivative_limit HS hh hlim a)
  convert H using 1
  · funext l
    ring
  · congr 1
    ring

end Submission.Obl.br3_selected_profile_affine_block_laws
