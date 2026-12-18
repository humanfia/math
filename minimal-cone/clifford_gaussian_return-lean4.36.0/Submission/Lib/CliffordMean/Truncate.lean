import Submission.Lib.CliffordMean.Jacobian

/-! # Truncating the Gram density, with error controlled by the moment -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMean
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open MeasureTheory Submission.Lib.CliffordChart

variable {H : Profile} {J : Param} {A : ℕ → Param} {k : ℕ} {C : ℝ≥0∞}

def density (k : ℕ) (J : Param) (v : Y) (z : E (Fin k)) :=
  jac J (scale k) v (scale k * dot z z)

def capped (k : ℕ) (J : Param) (C : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ z, min C (density k J v z) ∂standard k ∂standard 4

theorem measurable_cap (k : ℕ) (J : Param) (C : ℝ≥0∞) :
    Measurable (fun p : Y × E (Fin k) => min C (density k J p.1 p.2)) := by
  have hm : Measurable (fun p : Y × E (Fin k) => (p.1,scale k * dot p.2 p.2)) := by
    delta dot
    fun_prop
  have aux (f : Y → ℝ → ℝ≥0∞) (hf : Measurable (fun p : Y × ℝ => f p.1 p.2)) :
      Measurable (fun p : Y × E (Fin k) => min C (f p.1 (scale k * dot p.2 p.2))) :=
    (measurable_const (a := C)).min (hf.comp hm)
  exact aux (jac J (scale k)) (measurable_jac J (scale k))

theorem cap_inner_measurable (k : ℕ) (J : Param) (C : ℝ≥0∞) (v : Y) :
    Measurable (fun z => min C (density k J v z)) := by
  have aux (f : Y → E (Fin k) → ℝ≥0∞)
      (hf : Measurable (fun p : Y × E (Fin k) => min C (f p.1 p.2))) :
      Measurable (fun z => min C (f v z)) :=
    hf.comp ((measurable_const (a := v)).prodMk measurable_id)
  exact aux (density k J) (measurable_cap k J C)

theorem cap_outer_measurable (k : ℕ) (J : Param) (C : ℝ≥0∞) :
    Measurable (fun v => ∫⁻ z, min C (density k J v z) ∂standard k) := by
  have := prob_standard k
  exact (measurable_cap k J C).lintegral_prod_right'

theorem cap_le (k : ℕ) (J : Param) (C : ℝ≥0∞) : capped k J C ≤ linkMean k J :=
  lintegral_mono fun _ => lintegral_mono fun _ => min_le_right _ _

theorem disk_finite (hj : Parametrizes H J) : diskMean J < ⊤ := by
  have := prob_standard 4
  obtain ⟨C,hC,hb⟩ := jac_global_bound hj 0
  have he : diskMean J ≤ ∫⁻ _ : Y, C ∂standard 4 := lintegral_mono fun v => hb v 1 one_pos
  exact lt_of_le_of_lt he (by simp [lt_top_iff_ne_top, hC])

theorem link_finite (hk : 2 ≤ k) (hj : Parametrizes H J) : linkMean k J < ⊤ := by
  have := prob_standard 4
  have := prob_standard k
  obtain ⟨C,hC,hb⟩ := jac_global_bound hj (scale k)
  have he : linkMean k J ≤ ∫⁻ _ : Y, ∫⁻ _ : E (Fin k), C ∂standard k ∂standard 4 :=
    lintegral_mono fun v => lintegral_mono_ae ((ae_positive hk).mono fun _ hz => hb v _ hz)
  exact lt_of_le_of_lt he (by simp [lt_top_iff_ne_top, hC])

theorem cap_inner_limit (hj : Parametrizes H J) (hc : ParamConvergence A J)
    (hA : ∀ᶠ k in atTop, ∃ P, Parametrizes P (A k)) (hC : C ≠ ⊤)
    (v : Y) (hv : jac J 0 v 1 ≤ C) :
    Tendsto (fun k => ∫⁻ z, min C (density k (A k) v z) ∂standard k)
      atTop (𝓝 (jac J 0 v 1)) := by
  have := prob_sequence
  let F (k : ℕ) (w : ℕ → ℝ) := min C (jac (A k) (scale k) v (heightSeq k w))
  have hlim : ∀ᵐ w ∂sequenceLaw, Tendsto (fun k => F k w) atTop (𝓝 (jac J 0 v 1)) := by
    filter_upwards [height_limit] with w hw
    have h := (tendsto_const_nhds (x := C)).min (jac_limit hj hc hA v hw)
    rw [min_eq_right hv] at h
    exact h
  have hm (k : ℕ) : Measurable (F k) :=
    (cap_inner_measurable k (A k) C v).comp (take_law k).measurable
  have ht := tendsto_lintegral_of_dominated_convergence (μ := sequenceLaw) (F := F)
    (f := fun _ => jac J 0 v 1) (fun _ => C) hm
    (fun _ => Eventually.of_forall fun _ => min_le_left _ _) (by simp [hC]) hlim
  rw [lintegral_const, measure_univ, mul_one] at ht
  exact ht.congr fun k => (take_law k).lintegral_comp (cap_inner_measurable k (A k) C v)

theorem cap_limit (hj : Parametrizes H J) (hc : ParamConvergence A J)
    (hA : ∀ᶠ k in atTop, ∃ P, Parametrizes P (A k)) (hC : C ≠ ⊤)
    (hv : ∀ v, jac J 0 v 1 ≤ C) :
    Tendsto (fun k => capped k (A k) C) atTop (𝓝 (diskMean J)) := by
  have := prob_standard 4
  delta capped diskMean
  apply tendsto_lintegral_of_dominated_convergence (fun _ => C)
    (fun k => cap_outer_measurable k (A k) C)
  · intro k
    have := prob_standard k
    refine Eventually.of_forall fun v => ?_
    exact le_trans (lintegral_mono fun _ => min_le_left C _) (by simp)
  · simp [hC]
  · exact Eventually.of_forall fun v => cap_inner_limit hj hc hA hC v (hv v)


def fraction (v : Y) (z : E (Fin k)) := dot v v / (dot v v + dot z z)

def factor (k : ℕ) (r : ℝ) := (k + 4 : ℝ) * (2 / r)

theorem factor_pos (k : ℕ) {r : ℝ} (hr : 0 < r) : 0 < factor k r := by
  delta factor
  positivity

theorem outside_weight {r : ℝ} (hr : 0 < r) (hk : 2 ≤ k) (hkr : r ≤ (k : ℝ))
    (v : Y) (z : E (Fin k)) (hv : r * (scale k * dot z z) < dot v v) :
    1 ≤ factor k r * fraction v z := by
  have h : 0 < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast show 1 < k by omega)
  have hp : 0 < dot v v :=
    lt_of_le_of_lt (mul_nonneg hr.le (mul_nonneg (scale_pos hk).le (dot_nonneg z))) hv
  have he : r * dot z z < ((k : ℝ) - 1) * dot v v := by
    have ha := mul_lt_mul_of_pos_left hv h
    rwa [show ((k : ℝ) - 1) * (r * (scale k * dot z z)) = r * dot z z by
      calc
        _ = (scale k * ((k : ℝ) - 1)) * (r * dot z z) := by ring
        _ = _ := by rw [scale_mul hk, one_mul]] at ha
  delta factor fraction
  rw [← mul_div_assoc, le_div_iff₀ (add_pos_of_pos_of_nonneg hp (dot_nonneg z)), one_mul]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hkr hp.le]

theorem cap_pointwise {r : ℝ} (hr : 0 < r) (hk : 2 ≤ k) (hkr : r ≤ (k : ℝ))
    (hb : ∀ v : Y, ∀ s : ℝ, 0 < s → dot v v ≤ r*s → jac J (scale k) v s ≤ C)
    (v : Y) (z : E (Fin k)) (hz : 0 < scale k * dot z z) :
    density k J v z ≤ min C (density k J v z) +
      ENNReal.ofReal (factor k r) * (ENNReal.ofReal (fraction v z) * density k J v z) := by
  by_cases hv : dot v v ≤ r * (scale k * dot z z)
  · have h : density k J v z ≤ C := hb _ _ hz hv
    rw [min_eq_right h]
    exact le_self_add
  · have ht : 1 ≤ ENNReal.ofReal (factor k r) * ENNReal.ofReal (fraction v z) := by
      rw [← ENNReal.ofReal_mul (factor_pos k hr).le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (outside_weight hr hk hkr v z (lt_of_not_ge hv))
    rw [← mul_assoc]
    exact le_trans (le_mul_of_one_le_left' ht) le_add_self

theorem cap_error {r : ℝ} (hr : 0 < r) (hk : 2 ≤ k) (hkr : r ≤ (k : ℝ))
    (hb : ∀ v : Y, ∀ s : ℝ, 0 < s → dot v v ≤ r*s → jac J (scale k) v s ≤ C)
    (hm : MomentBound k J) :
    linkMean k J ≤ capped k J C + ENNReal.ofReal (10/r) * linkMean k J := by
  have he : 10/r = factor k r * (5 / ((k : ℝ) + 4)) := by
    delta factor
    field_simp
    ring
  rw [he, ENNReal.ofReal_mul (factor_pos k hr).le, mul_assoc]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right hm _) _)
  delta capped moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (cap_outer_measurable _ _ _) _]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (cap_inner_measurable _ _ _ v) _]
  exact lintegral_mono_ae ((ae_positive hk).mono fun z hz => cap_pointwise hr hk hkr hb v z hz)

end Submission.Lib.CliffordMean

