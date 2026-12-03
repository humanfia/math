import Mathlib

/-!
Continuous Schur estimates for the oscillatory strip operator.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace Submission.Obl.br3_continuous_normal_strip_l2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The quadratic Schur estimate on a finite measure space. -/
theorem integral_schur_quadratic_le (K : α × α → ℝ) (g : α → ℝ) {B C : ℝ}
    (hKm : AEStronglyMeasurable K (μ.prod μ))
    (hK : ∀ p, 0 ≤ K p) (hKb : ∀ p, ‖K p‖ ≤ B)
    (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, K (x, y) ∂μ) ≤ C)
    (hcol : ∀ᵐ y ∂μ, (∫ x, K (x, y) ∂μ) ≤ C) :
    (∫ p, K p * g p.1 * g p.2 ∂μ.prod μ) ≤ C * ∫ x, g x ^ 2 ∂μ := by
  have hb : ∀ᵐ p ∂μ.prod μ, ‖K p‖ ≤ B := Filter.Eventually.of_forall hKb
  have hcross : Integrable (fun p : α × α => K p * g p.1 * g p.2) (μ.prod μ) := by
    simpa only [mul_assoc] using (hg.mul_prod hg).bdd_mul hKm hb
  have hleft : Integrable (fun p : α × α => K p * g p.1 ^ 2) (μ.prod μ) :=
    (hg2.comp_fst μ).bdd_mul hKm hb
  have hright : Integrable (fun p : α × α => K p * g p.2 ^ 2) (μ.prod μ) :=
    (hg2.comp_snd μ).bdd_mul hKm hb
  have hpoint (p : α × α) :
      2 * (K p * g p.1 * g p.2) ≤ K p * g p.1 ^ 2 + K p * g p.2 ^ 2 := by
    nlinarith [mul_nonneg (hK p) (sq_nonneg (g p.1 - g p.2))]
  have h := integral_mono (hcross.const_mul 2) (hleft.add hright) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hleft hright] at h
  have hrows : (∫ p, K p * g p.1 ^ 2 ∂μ.prod μ) ≤ C * ∫ x, g x ^ 2 ∂μ := by
    rw [integral_prod _ hleft]
    simp_rw [integral_mul_const]
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hg2.const_mul C) ?_
    · simpa only [integral_mul_const] using hleft.integral_prod_left
    · filter_upwards [hrow] with x hx
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hcols : (∫ p, K p * g p.2 ^ 2 ∂μ.prod μ) ≤ C * ∫ x, g x ^ 2 ∂μ := by
    rw [integral_prod_symm _ hright]
    simp_rw [integral_mul_const]
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ (hg2.const_mul C) ?_
    · simpa only [integral_mul_const] using hright.integral_prod_right
    · filter_upwards [hcol] with y hy
      exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  linarith

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]

/-- A unit-bounded measurable kernel sends an integrable input to a square
integrable output on every finite output measure. -/
theorem integrable_sq_integral_of_bound (Q : β × α → ℂ)
    (hQ : StronglyMeasurable Q) (hQb : ∀ p, ‖Q p‖ ≤ 1)
    {f : α → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => ‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2) ν := by
  have hm : AEStronglyMeasurable (fun x => ∫ v, Q (x, v) * f v ∂μ) ν :=
    (hQ.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  refine (integrable_const ((∫ v, ‖f v‖ ∂μ) ^ 2)).mono' (hm.norm.pow 2) ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_integral_le_of_norm_le hf.norm
  apply Filter.Eventually.of_forall
  intro v
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hQb (x, v)) (norm_nonneg _)

/-- A bounded measurable integral operator obeys the Schur bound of its Gram
kernel. Both measures may be restrictions to arbitrary measurable patches. -/
theorem integral_norm_sq_le_of_gram_rows (Q : β × α → ℂ)
    (hQ : StronglyMeasurable Q) (hQb : ∀ p, ‖Q p‖ ≤ 1)
    (f : α → ℂ) (hf : MemLp f 2 μ) {C : ℝ}
    (hrow : ∀ᵐ v ∂μ, (∫ w, ‖∫ x, Q (x, v) * conj (Q (x, w)) ∂ν‖ ∂μ) ≤ C) :
    (∫ x, ‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2 ∂ν) ≤ C * ∫ v, ‖f v‖ ^ 2 ∂μ := by
  let K : α × α → ℂ := fun p => ∫ x, Q (x, p.1) * conj (Q (x, p.2)) ∂ν
  let H : (α × α) × β → ℂ := fun p =>
    Q (p.2, p.1.1) * conj (Q (p.2, p.1.2)) * f p.1.1 * conj (f p.1.2)
  have hprodQ : StronglyMeasurable (fun p : (α × α) × β =>
      Q (p.2, p.1.1) * conj (Q (p.2, p.1.2))) :=
    (hQ.comp_measurable (measurable_snd.prodMk measurable_fst.fst)).mul
      (hQ.comp_measurable (measurable_snd.prodMk measurable_fst.snd)).star
  have hKm : StronglyMeasurable K := hprodQ.integral_prod_right'
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hf2 : Integrable (fun v => ‖f v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hHm : AEStronglyMeasurable H ((μ.prod μ).prod ν) :=
    (hprodQ.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst.comp_fst).mul
      hf.aestronglyMeasurable.star.comp_snd.comp_fst
  have hHb (p : (α × α) × β) : ‖H p‖ ≤ ‖f p.1.1‖ * ‖f p.1.2‖ := by
    dsimp only [H]
    simp only [norm_mul, RCLike.norm_conj]
    have h1 := hQb (p.2, p.1.1)
    have h2 := hQb (p.2, p.1.2)
    calc
      _ ≤ 1 * 1 * ‖f p.1.1‖ * ‖f p.1.2‖ := by gcongr
      _ = _ := by ring
  have hHi : Integrable H ((μ.prod μ).prod ν) :=
    ((hfi.norm.mul_prod hfi.norm).comp_fst ν).mono' hHm
      (Filter.Eventually.of_forall hHb)
  have hKb (p : α × α) : ‖K p‖ ≤ ν.real Set.univ := by
    apply (norm_integral_le_of_norm_le_const (C := (1 : ℝ)) ?_).trans_eq
      (one_mul _)
    apply Filter.Eventually.of_forall
    intro x
    simpa only [norm_mul, RCLike.norm_conj, one_mul] using
      mul_le_mul (hQb (x, p.1)) (hQb (x, p.2)) (norm_nonneg _) zero_le_one
  have hKi : Integrable (fun p : α × α => ‖K p‖ * ‖f p.1‖ * ‖f p.2‖) (μ.prod μ) := by
    simpa only [mul_assoc] using (hfi.norm.mul_prod hfi.norm).bdd_mul
      hKm.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        simpa only [norm_norm] using hKb p)
  have hconj (v w : α) : K (w, v) = conj (K (v, w)) := by
    simp only [K, ← integral_conj, map_mul, starRingEnd_self_apply]
    congr 1
    funext x
    ring
  have hcol : ∀ᵐ w ∂μ, (∫ v, ‖K (v, w)‖ ∂μ) ≤ C := by
    filter_upwards [hrow] with w hw
    simpa only [hconj w, RCLike.norm_conj] using hw
  have hschur := integral_schur_quadratic_le (μ := μ) (fun p => ‖K p‖)
    (fun v => ‖f v‖) hKm.norm.aestronglyMeasurable (fun p => norm_nonneg _)
    (fun p => by simpa only [norm_norm] using hKb p) hfi.norm hf2 hrow hcol
  have hexpand (x : β) :
      ((‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2 : ℝ) : ℂ) = ∫ p, H (p, x) ∂μ.prod μ := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    rw [← integral_conj, ← integral_prod_mul]
    congr 1
    funext p
    simp only [H, map_mul]
    ring
  have hidentity :
      (((∫ x, ‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2 ∂ν) : ℝ) : ℂ) =
        ∫ p, K p * f p.1 * conj (f p.2) ∂μ.prod μ := by
    calc
      _ = ∫ x, ((‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2 : ℝ) : ℂ) ∂ν :=
        integral_ofReal.symm
      _ = ∫ x, ∫ p, H (p, x) ∂μ.prod μ ∂ν := by simp_rw [hexpand]
      _ = ∫ p, ∫ x, H (p, x) ∂ν ∂μ.prod μ := integral_integral_swap hHi.swap
      _ = _ := by simp only [H, integral_mul_const, K]
  calc
    (∫ x, ‖∫ v, Q (x, v) * f v ∂μ‖ ^ 2 ∂ν) =
        ‖∫ p, K p * f p.1 * conj (f p.2) ∂μ.prod μ‖ := by
      rw [← hidentity, Complex.norm_real, Real.norm_of_nonneg
        (integral_nonneg fun x => sq_nonneg _)]
    _ ≤ ∫ p, ‖K p‖ * ‖f p.1‖ * ‖f p.2‖ ∂μ.prod μ := by
      apply norm_integral_le_of_norm_le hKi
      apply Filter.Eventually.of_forall
      intro p
      simp only [norm_mul, RCLike.norm_conj, le_refl]
    _ ≤ C * ∫ v, ‖f v‖ ^ 2 ∂μ := hschur

end Submission.Obl.br3_continuous_normal_strip_l2
