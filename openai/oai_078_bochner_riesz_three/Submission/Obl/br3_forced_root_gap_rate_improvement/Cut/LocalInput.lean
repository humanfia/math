-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalInput.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalInput.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Interface
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

/-!
The affine input transform at a packet localizer is an L2 isometry in two
velocity dimensions. The factor is the velocity scale; the reference phase
has unit modulus. These statements use the actual Haar measure and Lp norm.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped ENNReal

/-- The planar affine coordinate map has the usual inverse-square Jacobian. -/
theorem map_volume_affine {s : ℝ} (hs : 0 < s) (V : E2) :
    Measure.map (fun x : E2 => V + s • x) volume =
      ENNReal.ofReal (s⁻¹ ^ 2) • volume := by
  have heq : (fun x : E2 => V + s • x) = (fun x : E2 => V + x) ∘ (s • ·) := rfl
  have h1 : Measurable (fun x : E2 => V + x) := measurable_const.add measurable_id
  have h2 : Measurable (fun x : E2 => s • x) := measurable_const_smul s
  rw [heq, ← Measure.map_map h1 h2,
    Measure.map_addHaar_smul volume hs.ne', Measure.map_smul _ h1.aemeasurable,
    (measurePreserving_add_left volume V).map_eq]
  have hd : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [hd, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), inv_pow]

/-- Exact L2 scaling of an arbitrary input under planar affine coordinates. -/
theorem eLpNorm_two_comp_affine (f : E2 → ℂ) {s : ℝ} (hs : 0 < s) (V : E2) :
    eLpNorm (fun x : E2 => f (V + s • x)) 2 volume =
      ENNReal.ofReal s⁻¹ * eLpNorm f 2 volume := by
  have he : MeasurableEmbedding (fun x : E2 => V + s • x) :=
    (Homeomorph.addLeft V).toMeasurableEquiv.measurableEmbedding.comp
      (Homeomorph.smul (Units.mk0 s hs.ne')).toMeasurableEquiv.measurableEmbedding
  calc
    _ = eLpNorm f 2 (Measure.map (fun x : E2 => V + s • x) volume) :=
      he.eLpNorm_map_measure.symm
    _ = ENNReal.ofReal (s⁻¹ ^ 2) ^ ((1 : ℝ) / 2) * eLpNorm f 2 volume := by
      rw [map_volume_affine hs V,
        eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
      norm_num
    _ = _ := by
      rw [ENNReal.ofReal_pow (inv_nonneg.mpr hs.le), ← ENNReal.rpow_natCast_mul]
      norm_num

noncomputable def normalizedLocalInput (s : ℝ) (V : E2) (phase : E2 → ℝ)
    (f : E2 → ℂ) (x : E2) : ℂ :=
  (s : ℂ) * Complex.exp (Complex.I * (phase (V + s • x) : ℂ)) * f (V + s • x)

/-- Reference phase modulation leaves precisely the normalization scale in
pointwise absolute value. -/
theorem norm_normalizedLocalInput {s : ℝ} (hs : 0 < s) (V : E2)
    (phase : E2 → ℝ) (f : E2 → ℂ) (x : E2) :
    ‖normalizedLocalInput s V phase f x‖ = s * ‖f (V + s • x)‖ := by
  simp [normalizedLocalInput, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, Complex.norm_exp_I_mul_ofReal]

/-- The normalized affine and modulated input has exactly the original L2 norm. -/
theorem eLpNorm_normalizedLocalInput {f : E2 → ℂ}
    (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) (V : E2)
    {phase : E2 → ℝ} (hphase : Continuous phase) :
    eLpNorm (normalizedLocalInput s V phase f) 2 volume = eLpNorm f 2 volume := by
  have hqp : Measure.QuasiMeasurePreserving (fun x : E2 => V + s • x) volume volume :=
    (measurePreserving_add_left volume V).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hs.ne')
  have hfa : AEStronglyMeasurable (fun x : E2 => f (V + s • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqp
  have hp : Continuous (fun x : E2 => Complex.exp (Complex.I * (phase (V + s • x) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (hphase.comp (continuous_const.add (continuous_id.const_smul s)))))
  have hlocal : AEStronglyMeasurable (normalizedLocalInput s V phase f) volume :=
    ((continuous_const.mul hp).aestronglyMeasurable).mul hfa
  have hn : eLpNorm (normalizedLocalInput s V phase f) 2 volume =
      eLpNorm (s • (fun x : E2 => f (V + s • x))) 2 volume := by
    apply eLpNorm_congr_norm_ae hlocal (hfa.const_smul s)
    exact Filter.Eventually.of_forall (fun x => by
      rw [norm_normalizedLocalInput hs, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs])
  rw [hn, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hs,
    eLpNorm_two_comp_affine f hs V, ← mul_assoc,
    ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

/-- In particular the transformed input is square integrable. -/
theorem memLp_normalizedLocalInput {f : E2 → ℂ}
    (hf : MemLp f 2 volume) {s : ℝ} (hs : 0 < s) (V : E2)
    {phase : E2 → ℝ} (hphase : Continuous phase) :
    MemLp (normalizedLocalInput s V phase f) 2 volume := by
  change eLpNorm (normalizedLocalInput s V phase f) 2 volume < ⊤
  rw [eLpNorm_normalizedLocalInput hf hs V hphase]
  exact hf


/-- A localizer cell of radius `C*s` becomes a fixed radius-`C` input support. -/
theorem normalizedLocalInput_support {s C : ℝ} (hs : 0 < s) (V : E2)
    (phase : E2 → ℝ) (f : E2 → ℂ)
    (hsupp : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ C * s) :
    ∀ x, normalizedLocalInput s V phase f x ≠ 0 → ‖x‖ ≤ C := by
  intro x hx
  have hf : f (V + s • x) ≠ 0 := by
    intro hz
    exact hx (by simp [normalizedLocalInput, hz])
  have h := hsupp (V + s • x) hf
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h
  nlinarith

/-- The affine change of variables for the actual planar Bochner integral. -/
theorem integral_comp_affine (g : E2 → ℂ) {s : ℝ} (hs : 0 < s) (V : E2) :
    (∫ x : E2, g (V + s • x)) = (s⁻¹ ^ 2) • ∫ v : E2, g v := by
  simpa only [inv_pow] using
    Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.integral_comp_affine g V hs

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
