/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCanonicalAngles.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshCanonicalAngles.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SlopePrefixSine
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalFrame
import Submission.Obl.br3_selected_profile_affine_block_laws.AngleChains

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open PhysicalProfile
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

/-- Original-frame coherence also controls the canonical quantized
slope frame. The quantization uses the full matched normal depth. -/
theorem canonical_prefix_angle_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (i : I) {aspect d : ℝ} (hd : 0 ≤ d)
    (hdepth : d ≤ aspect * stageDuration ρ (stages i))
    (ω : M.Ω)
    (hchart : |(M.originalFrame (M.source ω).2).im| ≤ |(M.originalFrame (M.source ω).2).re|)
    (hangle : |(M.originalFrame (M.source ω).2 *
      star ((M.observation i).obs.r ((M.observation i).obs.label ω))).im| ≤ ρ ^ d) :
    |((M.observation i).obs.r ((M.observation i).obs.label ω) *
      star (slopeFrame (scalarDepthRepresentative ρ (aspect * stageDuration ρ (stages i))
        (M.originalSlope ω)))).im| ≤ 48 * ρ ^ d := by
  let r := M.originalFrame (M.source ω).2
  let v := (M.observation i).obs.r ((M.observation i).obs.label ω)
  let Q := slopeFrame (scalarDepthRepresentative ρ (aspect * stageDuration ρ (stages i))
    (M.originalSlope ω))
  have hr : ‖r‖ = 1 := M.originalFrame_unit _
  have hv : ‖v‖ = 1 := ((M.observation i).obs.shape _).2.2.2.2
  have hQ : ‖Q‖ = 1 := slopeFrame_norm _
  have hprefix : |(r * star Q).im| ≤ ρ ^ d := by
    apply (boundedUnitSlope_prefix_sine_le hr hchart hρ hρ1 (hd.trans hdepth)).trans
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hdepth
  have hswap : |(v * star r).im| = |(r * star v).im| := by
    have he : (v * star r).im = -((r * star v).im) := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [he, abs_neg]
  have hh := unit_frame_sine_triangle hQ hv hr
  rw [hswap] at hh
  have hp : 0 ≤ ρ ^ d := (Real.rpow_pos_of_pos hρ d).le
  change |(v * star Q).im| ≤ _
  linarith only [hh, hprefix, hangle, hp]

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
