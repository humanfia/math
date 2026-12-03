/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/GridNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/GridNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RealNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.AngleChains

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_particle_predictable_angle_localization (norm_sub_le_of_gridIndex_eq)
open scoped Classical

noncomputable def anglePrefixRepresentative {m : ℕ} (s : ℝ) (R : Fin m → ℂ)
    (q : AnglePrefixAlphabet s R) : Fin m :=
  Classical.choose (mem_image.mp q.property)

theorem anglePrefixRepresentative_grid {m : ℕ} (s : ℝ) (R : Fin m → ℂ)
    (q : AnglePrefixAlphabet s R) :
    gridIndex (16 * s) (R (anglePrefixRepresentative s R q)) = q.val :=
  (Classical.choose_spec (mem_image.mp q.property)).2

theorem unit_sine_le_norm_sub {v w : ℂ} (hw : ‖w‖ = 1) :
    |(v * star w).im| ≤ ‖v - w‖ := by
  have he : ((v - w) * star w).im = (v * star w).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [← he]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star, hw, mul_one])

theorem anglePrefixRepresentative_sine_le {m : ℕ} {s : ℝ} (hs : 0 < s)
    (R : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1) (j : Fin m) {r : ℂ} (hr : ‖r‖ = 1) :
    |(r * star (R (anglePrefixRepresentative s R (anglePrefixValue s R j)))).im| ≤
      |(r * star (R j)).im| + 32 * s := by
  have he := anglePrefixRepresentative_grid s R (anglePrefixValue s R j)
  have hnorm := norm_sub_le_of_gridIndex_eq (by positivity : 0 < 16 * s) he.symm
  have hsin := unit_sine_le_norm_sub (v := R j)
    (hR (anglePrefixRepresentative s R (anglePrefixValue s R j)))
  have htri := unit_frame_sine_triangle
    (hR (anglePrefixRepresentative s R (anglePrefixValue s R j))) hr (hR j)
  linarith only [htri, hsin, hnorm]

/-- An angular grid suffices as the predictor. Replacing its raw unit
frame by a representative costs only a finer, fixed depth margin. -/
theorem real_normal_prefix_recovery_of_frame_grid
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (M : ℕ → ℕ)
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (label : ∀ n, Ω n → Fin (M n)) (R : ∀ n, Fin (M n) → ℂ)
    (source : ∀ n, Ω n → ℂ)
    (hsource : ∀ n ω, ‖source n ω‖ = 1) (hR : ∀ n j, ‖R n j‖ = 1)
    (hchart : ∀ n ω, 0 < p n ω → |(source n ω).im| ≤ |(source n ω).re|)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) {d e : ℝ} (hd : 0 ≤ d) (hde : d < e)
    (hbad : Tendsto (fun n => ∑ ω,
      if (ρ n) ^ e ≤ |(source n ω * star (R n (label n ω))).im|
      then p n ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n)
      (fun ω => scalarDepthBin (ρ n) d (boundedUnitSlope (source n ω)))
      (fun ω => gridIndex (16 * (ρ n) ^ e) (R n (label n ω))) /
      Real.log (1 / ρ n)) atTop (𝓝 0) := by
  let base := fun n ω => anglePrefixValue ((ρ n) ^ e) (R n) (label n ω)
  let predictor := fun n q => R n (anglePrefixRepresentative ((ρ n) ^ e) (R n) q)
  have hpow : Tendsto (fun n => (ρ n) ^ (e - d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hde).ne'] using
      ((Real.continuous_rpow_const (sub_nonneg.mpr hde.le)).tendsto 0).comp hρlim
  have hsmall : ∀ᶠ n in atTop, 33 * (ρ n) ^ (e - d) < 1 := by
    have hh := (hpow.const_mul 33).eventually (gt_mem_nhds (by norm_num : (33 : ℝ) * 0 < 1))
    simpa only [mul_zero] using hh
  have hbad' : Tendsto (fun n => ∑ ω,
      if (ρ n) ^ d ≤ |(source n ω * star (predictor n (base n ω))).im|
      then p n ω else 0) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun ω _ => by
      split_ifs
      · exact hp n ω
      · exact le_rfl) ?_ hbad
    filter_upwards [hsmall] with n hn
    apply sum_le_sum
    intro ω _
    by_cases hgood : (ρ n) ^ e ≤ |(source n ω * star (R n (label n ω))).im|
    · simp only [hgood, ite_true]
      split_ifs
      · exact le_rfl
      · exact hp n ω
    · have hrep := anglePrefixRepresentative_sine_le (Real.rpow_pos_of_pos (hρ n) e)
        (R n) (hR n) (label n ω) (hsource n ω)
      have hscale : 33 * (ρ n) ^ e < (ρ n) ^ d := by
        have hh := mul_lt_mul_of_pos_left hn (Real.rpow_pos_of_pos (hρ n) d)
        have heq : (ρ n) ^ d * (ρ n) ^ (e - d) = (ρ n) ^ e := by
          rw [← Real.rpow_add (hρ n)]; congr 1; ring
        nlinarith only [hh, heq]
      have hnot : ¬ (ρ n) ^ d ≤ |(source n ω * star (predictor n (base n ω))).im| := by
        have hg := lt_of_not_ge hgood
        change ¬ (ρ n) ^ d ≤ |(source n ω *
          star (R n (anglePrefixRepresentative ((ρ n) ^ e) (R n) (anglePrefixValue ((ρ n) ^ e) (R n) (label n ω))))).im|
        linarith only [hrep, hscale, hg]
      simp only [hnot, hgood, ite_false, le_refl]
  have hh := real_normal_prefix_recovery_of_agreement p hp hp1 base source predictor
    hsource (fun n q => hR n _) hchart ρ (fun _ => d) hρ hρ1 hρlim
    (fun _ => hd) (K := d) (fun _ => le_rfl) hbad'
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ n))
  apply Obs.condEnt_congr
  · intro _ _
    rfl
  · intro ω ω'
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
