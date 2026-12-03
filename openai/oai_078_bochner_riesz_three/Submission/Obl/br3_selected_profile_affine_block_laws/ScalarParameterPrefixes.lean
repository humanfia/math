/-
Adapted from this LOT tree, obligation o134, branch x0483, commit ec936c58e9b0c2fa1f0dcc07dca0a2b2724b1825.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarParameterPrefixes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1f58462985d4b9d2b58c676ecedd552b60e057fd.
Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarParameterPrefixes.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarRepresentatives

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

noncomputable def scalarPrefixBlockParameter (ε d fine sign x : ℝ) : ℝ :=
  sign * (scalarDepthRepresentative ε fine x - scalarDepthRepresentative ε d x) / (4 * ε ^ d)

lemma scalarDepthRepresentative_error_le_rpow {ε d : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (x : ℝ) :
    |scalarDepthRepresentative ε d x - x| ≤ ε ^ d := by
  rw [abs_sub_comm, abs_of_nonneg (scalarDepthRepresentative_error ε d x).1]
  exact (scalarDepthRepresentative_error ε d x).2.le.trans (parameterDepthLevel_mesh_le hε hε1 hd)

/-- The fine-label endpoint gives every shorter normalized parameter
prefix with a uniform rounding error. The sign covers time and normal. -/
lemma scalarPrefixBlockParameter_error {ε d fine sign h a : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hf : d + h ≤ fine) (hsign : |sign| = 1) (x : ℝ) :
    |scalarPrefixBlockParameter ε d fine sign x -
      (sign * x - sign * scalarDepthRepresentative ε d x) / (4 * ε ^ d)| ≤ ε ^ (h * a) := by
  have hha : h * a ≤ h := by nlinarith only [ha.2, hh]
  have hf0 : 0 ≤ fine := (add_nonneg hd hh).trans hf
  have herr := scalarDepthRepresentative_error_le_rpow hε hε1 hf0 x
  have hpow : ε ^ fine ≤ ε ^ d * ε ^ (h * a) := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith only [hf, hha])
  have heq : scalarPrefixBlockParameter ε d fine sign x -
      (sign * x - sign * scalarDepthRepresentative ε d x) / (4 * ε ^ d) =
      sign * (scalarDepthRepresentative ε fine x - x) / (4 * ε ^ d) := by
    unfold scalarPrefixBlockParameter
    ring
  rw [heq, abs_div, abs_mul, hsign, one_mul, abs_of_pos (by positivity : 0 < 4 * ε ^ d)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * ε ^ d)).mpr
  exact herr.trans (hpow.trans (by
    have hp := mul_nonneg (Real.rpow_pos_of_pos hε d).le (Real.rpow_pos_of_pos hε (h * a)).le
    nlinarith only [hp]))

variable {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Rescaling an actual time/normal prefix preserves its conditional
observation, up to a fixed grid recovery cost under any known coarse
parent. No particle or coarse-cell probability is used. -/
theorem scalarParameter_prefix_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (parent : Ω → P) (decode : P → ℤ) (raw : Ω → ℝ)
    {ε d fine sign h a : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hf : d + h ≤ fine) (hsign : |sign| = 1)
    (hdecode : ∀ ω, decode (parent ω) = scalarDepthBin ε d (raw ω)) :
    let parameter := finiteGridTag (fun ω (_ : Fin 1) =>
      (⌊scalarPrefixBlockParameter ε d fine sign (raw ω) / ε ^ (h * a)⌋ : ℤ))
    let physical := finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ε (d + h * a) (sign * raw ω))
    conditional μ (fun ω => (parent ω, parameter ω)) (fun ω => (parent ω, physical ω)) ≤ Real.log 5 ∧
      conditional μ (fun ω => (parent ω, physical ω)) (fun ω => (parent ω, parameter ω)) ≤ Real.log 33 := by
  intro parameter physical
  let s := ((2 : ℝ) ^ parameterDepthLevel ε (d + h * a))⁻¹
  let t := ε ^ (h * a)
  let width := 4 * ε ^ d
  let origin := fun p (_ : Fin 1) => sign * ((decode p : ℝ) / (2 : ℝ) ^ parameterDepthLevel ε d)
  let x := fun ω (_ : Fin 1) => sign * raw ω
  let y := fun ω (_ : Fin 1) => scalarPrefixBlockParameter ε d fine sign (raw ω)
  have herror (ω : Ω) (j : Fin 1) : |y ω j - (x ω j - origin (parent ω) j) / width| ≤ ((1 : ℕ) : ℝ) * t := by
    change |scalarPrefixBlockParameter ε d fine sign (raw ω) -
      (sign * raw ω - sign * ((decode (parent ω) : ℝ) / (2 : ℝ) ^ parameterDepthLevel ε d)) / width| ≤ _
    rw [hdecode ω]
    exact (scalarPrefixBlockParameter_error hε hε1 hd hh ha hf hsign (raw ω)).trans_eq
      (by simp only [Nat.cast_one, one_mul]; rfl)
  have hmesh := dyadic_width_bounds (d := d + h * a) hε hε1
  rw [max_eq_left (add_nonneg hd (mul_nonneg hh ha.1)), Real.rpow_add hε] at hmesh
  have hmeshes : s ≤ width * t ∧ width * t ≤ 8 * s := by
    have hp := mul_nonneg (Real.rpow_pos_of_pos hε d).le (Real.rpow_pos_of_pos hε (h * a)).le
    dsimp only [s, width, t]
    constructor
    · exact hmesh.2.trans (by nlinarith only [hp])
    · nlinarith only [hmesh.1]
  have hr := affineGrid_recovery_entropy μ parent origin x y (fun _ => s) (fun _ => t) (fun _ => width)
    (fun _ => inv_pos.mpr (pow_pos (by norm_num) _)) (fun _ => Real.rpow_pos_of_pos hε _)
    (fun _ => by dsimp only [width]; positivity) 1 8 herror (fun _ => hmeshes.1) (fun _ => hmeshes.2)
  have hfgrid : (fun ω (_ : Fin 1) => (⌊x ω 0 / s⌋ : ℤ)) =
      (fun ω (_ : Fin 1) => scalarDepthBin ε (d + h * a) (sign * raw ω)) := by
    funext ω j
    simp only [x, s, scalarDepthBin, div_inv_eq_mul, mul_comm]
  dsimp only at hr
  rw [hfgrid] at hr
  norm_num only [Nat.cast_ofNat, one_mul] at hr
  simpa only [y, t] using hr

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
