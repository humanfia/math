import Submission.Lib.CliffordReturn
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-! # Coupling all the extra coordinate blocks by a single standard Gaussian sequence -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMean
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open MeasureTheory

open ProbabilityTheory

def sequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

theorem prob_sequence : IsProbabilityMeasure sequenceLaw := by
  delta sequenceLaw
  infer_instance

theorem prob_standard (k : ℕ) : IsProbabilityMeasure (standard k) := by
  delta standard
  infer_instance

theorem take_law (k : ℕ) : MeasurePreserving
    (fun w : ℕ → ℝ => fun i : Fin k => w i.val) sequenceLaw (standard k) := by
  refine ⟨by fun_prop, ?_⟩
  delta sequenceLaw standard
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin k => i.val) Fin.val_injective,
    Measure.infinitePi_eq_pi]

theorem second_moment : ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

theorem coord_square_law (i : ℕ) : IdentDistrib (fun w : ℕ → ℝ => (w i)^2)
    (fun x : ℝ => x^2) sequenceLaw (gaussianReal 0 1) := by
  have h : IdentDistrib (Function.eval i) id sequenceLaw (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply i).aemeasurable, by fun_prop, by
      rw [Measure.map_id]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq⟩
  exact h.comp (u := fun x : ℝ => x^2) (by fun_prop)

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  delta scale
  exact (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def heightSeq (k : ℕ) (w : ℕ → ℝ) :=
  scale k * dot (fun i : Fin k => w i.val) (fun i : Fin k => w i.val)

theorem height_limit : ∀ᵐ w ∂sequenceLaw, Tendsto (fun k => heightSeq k w) atTop (𝓝 1) := by
  let T : ℕ → (ℕ → ℝ) → ℝ := fun i w => (w i)^2
  have hi : Integrable (T 0) sequenceLaw :=
    (coord_square_law 0).symm.integrable_snd (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hind : iIndepFun T sequenceLaw :=
    iIndepFun_infinitePi (X := fun _ : ℕ => fun x : ℝ => x^2) (by fun_prop)
  have h := strong_law_ae_real T hi (fun _ _ hne => hind.indepFun hne)
    (fun i => (coord_square_law i).trans (coord_square_law 0).symm)
  have hmean : ∫ w, T 0 w ∂sequenceLaw = 1 := (coord_square_law 0).integral_eq.trans second_moment
  rw [hmean] at h
  filter_upwards [h] with w hw
  have ht := (tendsto_const_nhds (x := (1 : ℝ)) |>.add scale_limit).mul hw
  rw [add_zero, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  change (1 + scale k) * ((∑ i ∈ Finset.range k, T i w) / k) = heightSeq k w
  have hs : 1 + scale k = scale k * (k : ℝ) := by linarith [scale_mul hk]
  rw [hs, mul_assoc, mul_div_cancel₀ _ hp, ← Fin.sum_univ_eq_sum_range (fun i => T i w) k]
  delta heightSeq
  rw [dot_def]
  simp only [T, sq]


theorem height_measurable (k : ℕ) : Measurable (heightSeq k) := by
  delta heightSeq dot
  fun_prop

theorem ae_positive {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ z ∂standard k, 0 < scale k * dot z z := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let i : Fin k := ⟨0, by omega⟩
  have hn : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by simp [ae_iff]
  have hp : MeasurePreserving (Function.eval i) (standard k) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) i
  filter_upwards [hp.quasiMeasurePreserving.ae hn] with z hz
  exact mul_pos (scale_pos hk) (lt_of_le_of_ne (dot_nonneg z) fun e =>
    hz (congrFun ((dot_eq_zero z).mp e.symm) i))

end Submission.Lib.CliffordMean

