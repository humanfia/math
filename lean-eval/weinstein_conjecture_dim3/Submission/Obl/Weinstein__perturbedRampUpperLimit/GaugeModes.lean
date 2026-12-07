import Submission.Obl.Weinstein__perturbedRampUpperLimit.ModeEnergy
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ModeSum

/-! # Finite-mode Neumann gauges on a time interval -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugeModes

open MeasureTheory Set UniformSpace
open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open scoped Interval ContDiff RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V →ₗ[ℝ] V} (b : Resolution A)

/-- The finite collection of modes and the solutions of their Neumann problems. -/
structure Correction (X : ℝ → V) (a d : ℝ) where
  modes : Finset b.Index
  χ : b.Index → ℝ → ℝ
  z : b.Index → ℝ → ℝ
  smoothχ : ∀ i, ContDiff ℝ ∞ (χ i)
  smoothz : ∀ i, ContDiff ℝ ∞ (z i)
  zero_left : ∀ i, z i a = 0
  zero_right : ∀ i, z i d = 0
  dχ : ∀ i t, HasDerivAt (χ i) (z i t) t
  dz : ∀ i t, HasDerivAt (z i) (b.value i ^ 2 * χ i t - b.value i * ModeSum.coeff b (X t) i) t
  kernel_zero : ∀ i, b.value i = 0 → χ i = 0 ∧ z i = 0
  energy : ∀ i, (∫ t in a..d, (deriv (z i) t)^2 + (b.value i*z i t)^2) ≤
    ∫ t in a..d, (deriv (fun r => ModeSum.coeff b (X r) i) t)^2

theorem exists_correction {X : ℝ → V} (hX : ContDiff ℝ ∞ (fun t => (X t : Completion V)))
    (hAX : Continuous (fun t => (A (X t) : Completion V))) {a d ε : ℝ} (had : a < d) (hε : 0 < ε) :
    ∃ c : Correction b X a d, ∀ t ∈ Icc a d,
      ‖A (X t) - ModeSum.sum b c.modes (ModeSum.coeff b (A (X t)))‖ ≤ ε := by
  classical
  obtain ⟨s,hs⟩ := FiniteModes.exists_projection b.basis (isCompact_Icc.image hAX) hε
  have hf (i : b.Index) : ContDiff ℝ ∞ (fun t => ModeSum.coeff b (X t) i) := by
    have H := (innerSL ℝ (b.vector i : Completion V)).contDiff.comp hX
    change ContDiff ℝ ∞ (fun t => inner ℝ (b.vector i : Completion V) (X t : Completion V)) at H
    simpa only [Completion.inner_coe,ModeSum.coeff] using H
  choose χ z hχ hz ha hd hχ' hz' hz₀ hE using
    fun i : b.Index => Neumann.solve_velocity had (b.value i) (hf i)
  refine ⟨⟨s,χ,z,hχ,hz,ha,hd,hχ',hz',hz₀,hE⟩,fun t ht => ?_⟩
  rw [← Completion.norm_coe,Completion.coe_sub,ModeSum.project_coeff]
  exact hs _ ⟨t,ht,rfl⟩

namespace Correction

variable {b} {X : ℝ → V} {a d : ℝ} (c : Correction b X a d)

def angle (t : ℝ) : V := ModeSum.sum b c.modes (fun i => c.χ i t)
def velocity (t : ℝ) : V := ModeSum.sum b c.modes (fun i => c.z i t)
def acceleration (t : ℝ) : V := ModeSum.sum b c.modes (fun i => deriv (c.z i) t)

/-- The only residual in the finite-dimensional Neumann equation is the
spectral tail of the action on the original spatial field. -/
theorem equation (hA : A.IsSymmetric) (t : ℝ) :
    c.acceleration t - A (A (c.angle t)) = -ModeSum.sum b c.modes (ModeSum.coeff b (A (X t))) := by
  simp_rw [acceleration,angle,ModeSum.action_sum,ModeSum.sum,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib,ModeSum.coeff_action b hA, (c.dz _ _).deriv]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul,← neg_smul]
  congr 1
  ring

/-- Parseval bounds the energy of the differentiated correction by the
time derivative of the input. The constant is independent of the interval
and of the frequency cutoff. -/
theorem energy_le {D : ℝ → V} (had : a ≤ d)
    (hD : Continuous (fun t => (D t : Completion V)))
    (hder : ∀ t, HasDerivAt (fun r => (X r : Completion V)) (D t : Completion V) t) :
    (∫ t in a..d, ‖c.acceleration t‖^2 + ‖A (c.velocity t)‖^2) ≤ ∫ t in a..d, ‖D t‖^2 := by
  have deriv_coeff (i : b.Index) (t : ℝ) :
      deriv (fun r => ModeSum.coeff b (X r) i) t = ModeSum.coeff b (D t) i := by
    have H := (innerSL ℝ (b.vector i : Completion V)).hasFDerivAt.comp_hasDerivAt t (hder t)
    have eq (v : V) : (innerSL ℝ (b.vector i : Completion V)) (v : Completion V) = ModeSum.coeff b v i :=
      Completion.inner_coe ..
    change HasDerivAt (fun r => (innerSL ℝ (b.vector i : Completion V)) (X r : Completion V)) _ t at H
    simp_rw [eq] at H
    exact H.deriv
  have ct (i : b.Index) : Continuous (fun t => ModeSum.coeff b (D t) i) :=
    ((innerSL ℝ (b.vector i : Completion V)).continuous.comp hD).congr (fun t => Completion.inner_coe ..)
  let L (i : b.Index) (t : ℝ) := (deriv (c.z i) t)^2 + (b.value i*c.z i t)^2
  let R (i : b.Index) (t : ℝ) := (ModeSum.coeff b (D t) i)^2
  have hL (i : b.Index) : Continuous (L i) :=
    (((c.smoothz i).continuous_deriv (by simp)).pow 2).add ((continuous_const.mul (c.smoothz i).continuous).pow 2)
  have hR (i : b.Index) : Continuous (R i) := (ct i).pow 2
  have he (i : b.Index) : (∫ t in a..d, L i t) ≤ ∫ t in a..d, R i t := by
    simpa only [L,R,deriv_coeff] using c.energy i
  have eq (t : ℝ) : ‖c.acceleration t‖^2 + ‖A (c.velocity t)‖^2 = ∑ i ∈ c.modes, L i t := by
    rw [velocity,acceleration,ModeSum.action_sum,ModeSum.norm_sq_sum,ModeSum.norm_sq_sum,← Finset.sum_add_distrib]
  simp_rw [eq]
  calc
    _ = ∑ i ∈ c.modes, ∫ t in a..d, L i t :=
      intervalIntegral.integral_finsetSum (fun i _ => (hL i).intervalIntegrable a d)
    _ ≤ ∑ i ∈ c.modes, ∫ t in a..d, R i t := Finset.sum_le_sum (fun i _ => he i)
    _ = ∫ t in a..d, ∑ i ∈ c.modes, R i t :=
      (intervalIntegral.integral_finsetSum (fun i _ => (hR i).intervalIntegrable a d)).symm
    _ ≤ _ := intervalIntegral.integral_mono_on had
      ((continuous_finsetSum _ (fun i _ => hR i)).intervalIntegrable a d)
      (((hD.norm.pow 2).congr (fun _ => by simp only [Pi.pow_apply,Completion.norm_coe])).intervalIntegrable a d)
      (fun t _ => ModeSum.sum_coeff_sq_le b c.modes (D t))

/-- Control of the scalar velocity uses the spectral gap at zero. -/
theorem norm_velocity {G : ℝ} (hG : 0 ≤ G) (hb : ∀ i, |(b.value i)⁻¹| ≤ G) (t : ℝ) :
    ‖c.velocity t‖ ≤ G * ‖A (c.velocity t)‖ := by
  apply ModeSum.inverse_estimate b hG hb
  intro i hi
  rw [(c.kernel_zero i hi).2]
  rfl

/-- The spatial derivative of the angle is bounded by the original connection
and one spectrally integrated time acceleration. -/
theorem norm_action_angle {G : ℝ} (hG : 0 ≤ G) (hb : ∀ i, |(b.value i)⁻¹| ≤ G) (t : ℝ) :
    ‖A (c.angle t)‖ ≤ ‖X t‖ + G * ‖c.acceleration t‖ := by
  let y := ModeSum.coeff b (X t)
  let v (i : b.Index) := if b.value i = 0 then 0 else y i
  let w (i : b.Index) := (b.value i)⁻¹ * deriv (c.z i) t
  have eq : A (c.angle t) = ModeSum.sum b c.modes v + ModeSum.sum b c.modes w := by
    rw [angle,ModeSum.action_sum,ModeSum.sum,ModeSum.sum,ModeSum.sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_smul]
    congr 1
    dsimp only [v,w,y]
    by_cases h : b.value i = 0
    · simp [h]
    · simp only [h,ite_false,(c.dz i t).deriv]
      field_simp
      ring
  have hv : ‖ModeSum.sum b c.modes v‖ ≤ ‖X t‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [ModeSum.norm_sq_sum]
    apply le_trans _ (ModeSum.sum_coeff_sq_le b c.modes (X t))
    apply Finset.sum_le_sum
    intro i _
    dsimp only [v,y]
    split <;> simp [sq_nonneg]
  have hw : ‖ModeSum.sum b c.modes w‖ ≤ G * ‖c.acceleration t‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hG (norm_nonneg _))
    rw [acceleration,ModeSum.norm_sq_sum,mul_pow,ModeSum.norm_sq_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show w i = _ from rfl,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
  exact eq ▸ (norm_add_le ..).trans (add_le_add hv hw)

end Correction
end Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugeModes
