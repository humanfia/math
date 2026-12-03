import Submission.Obl.br3_affine_block_law_closure_rules.RadialCodeGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.ProjectiveCounts

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- A spatial dyadic parent of width h sees only O(1/sep) occupied
coarse direction codes from a pin at distance at least sep in its chart. -/
theorem radial_coarse_code_count {Ω : Type*} (S : Finset Ω) (x y : Ω → ℝ)
    {h sep u v : ℝ} (hh : 0 < h) (hsep : 0 < sep) (hsmall : 2 * h ≤ sep)
    (hu : sep ≤ |u|) (hslope : |v / u| ≤ 1)
    (hxy : ∀ a ∈ S, |x a| ≤ 1 ∧ |y a| ≤ 1) (b : ℕ)
    (hmesh : 1 / (2 : ℝ) ^ b = h) :
    ((S.image (fun a => ProjectiveDirection.dyadicCode b
      (projectiveDirection (u - h * x a) (v - h * y a)))).card : ℝ) ≤ 32 / sep + 4 := by
  classical
  let D := fun a => projectiveDirection (u - h * x a) (v - h * y a)
  let w := fun a => (v - h * y a) / (u - h * x a)
  have hden (a : Ω) (ha : a ∈ S) : u - h * x a ≠ 0 :=
    chord_denominator_ne_zero hh hsep hsmall hu (hxy a ha).1
  have hw (a : Ω) (ha : a ∈ S) : |w a - v / u| ≤ 4 * h / sep :=
    radial_ratio_close hh hsep hsmall hu hslope (hxy a ha).1 (hxy a ha).2
  have hc := projective_code_card S D b (show 0 ≤ 8 * h / sep by positivity) (by
    intro a ha a' ha' hchart
    apply (canonical_scalar_close_of_chart_eq (hden a ha) (hden a' ha') hchart).trans
    calc
      |w a - w a'| = |(w a - v / u) - (w a' - v / u)| := by congr 1; ring
      _ ≤ |w a - v / u| + |w a' - v / u| := abs_sub _ _
      _ ≤ 4 * h / sep + 4 * h / sep := add_le_add (hw a ha) (hw a' ha')
      _ = 8 * h / sep := by ring)
  apply hc.trans
  apply le_of_eq
  rw [← hmesh]
  field_simp
  <;> ring

end Submission.Obl.br3_affine_block_law_closure_rules
