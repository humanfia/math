import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter Asymptotics
open scoped Topology

namespace Submission.Obl.iharm_barycentric_limit

/-- The common logarithmic growth, with any affine correction, is subquadratic. -/
lemma log_growth_subquadratic (G A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ K : ℝ in atTop,
      G * K * (1 + Real.log K) ^ 2 + A * K + B ≤ c * K ^ 2 := by
  have hlog : (fun K : ℝ => (1 + Real.log K) ^ 2) =o[atTop] id := by
    have h := ((Real.isLittleO_pow_log_id_atTop (n := 0)).add
      ((Real.isLittleO_pow_log_id_atTop (n := 1)).const_mul_left 2)).add
      (Real.isLittleO_pow_log_id_atTop (n := 2))
    exact h.congr_left (fun K => by simp; ring)
  have hlin : (fun K : ℝ => G * (1 + Real.log K) ^ 2 + A) =o[atTop] id :=
    (hlog.const_mul_left G).add (isLittleO_const_id_atTop A)
  have hquad : (fun K : ℝ => (G * (1 + Real.log K) ^ 2 + A) * K) =o[atTop]
      (fun K : ℝ => K ^ 2) := by
    simpa only [id_eq, ← sq] using hlin.mul_isBigO (isBigO_refl id atTop)
  have hconst : (fun _ : ℝ => B) =o[atTop] (fun K : ℝ => K ^ 2) := by
    simpa only [pow_zero, mul_one] using
      (isLittleO_pow_pow_atTop_of_lt (show (0 : ℕ) < 2 by decide)).const_mul_left B
  filter_upwards [(hquad.add hconst).bound hc] with K hK
  calc
    _ = (G * (1 + Real.log K) ^ 2 + A) * K + B := by ring
    _ ≤ |(G * (1 + Real.log K) ^ 2 + A) * K + B| := le_abs_self _
    _ ≤ _ := by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg K)] using hK

end Submission.Obl.iharm_barycentric_limit
