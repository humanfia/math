import Mathlib

namespace Submission.Obl.br3_endpoint_packet_moment_of_positive_transport

open scoped BigOperators

/-- A finite subfamily can be passed to a hypothesis quantified over `Fin n`. -/
theorem finset_sum_le_of_fin_subfamilies
    {n : ℕ} (mass : Fin n → ℝ) (cap : Finset (Fin n)) {bound : ℝ}
    (h : ∀ k : ℕ, ∀ e : Fin k → Fin n,
      Function.Injective e → (∀ j, e j ∈ cap) → (∑ j, mass (e j)) ≤ bound) :
    (∑ i ∈ cap, mass i) ≤ bound := by
  classical
  let e : Fin (Fintype.card {i // i ∈ cap}) ≃ {i // i ∈ cap} :=
    (Fintype.equivFin {i // i ∈ cap}).symm
  have hi : Function.Injective (fun j => (e j).val) :=
    Subtype.val_injective.comp e.injective
  have hb := h _ (fun j => (e j).val) hi (fun j => (e j).property)
  have hs : (∑ j, mass (e j).val) = ∑ i ∈ cap, mass i := by
    exact (e.sum_comp (fun i => mass i.val)).trans (Finset.sum_coe_sort cap mass)
  rwa [hs] at hb

/-- The root total and velocity-cap certificates imply the multiplicative
log-sum envelope. The exponent has a nonpositive aspect correction. -/
theorem root_product_envelope
    {lam B s gamma H b a total capped : ℝ}
    (hlam : 1 ≤ lam) (hlam0 : 0 < lam) (hB : 1 ≤ B) (hs : 0 < s)
    (hgamma : 0 ≤ gamma) (hba : b ≤ a)
    (htotal0 : 0 ≤ total) (hcap0 : 0 ≤ capped)
    (htotal : total ≤ B * s)
    (hcap : capped ≤ B * lam ^ (-(a + b)))
    (hH : lam ^ H = B ^ 2 * s) :
    total ^ 2 * capped * lam ^ ((1 + gamma) * b + (1 - gamma) * a) ≤
      lam ^ (2 * H) := by
  have hB0 : 0 ≤ B := by linarith
  have hpow : lam ^ (-(a + b)) *
      lam ^ ((1 + gamma) * b + (1 - gamma) * a) ≤ 1 := by
    rw [← Real.rpow_add hlam0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hlam
    have hc := mul_nonneg hgamma (sub_nonneg.mpr hba)
    nlinarith
  have hscale : 0 ≤ B ^ 3 * s ^ 2 := mul_nonneg (pow_nonneg hB0 _) (sq_nonneg _)
  calc
    _ ≤ (B * s) ^ 2 * (B * lam ^ (-(a + b))) *
        lam ^ ((1 + gamma) * b + (1 - gamma) * a) := by
      gcongr
    _ = (B ^ 3 * s ^ 2) *
        (lam ^ (-(a + b)) * lam ^ ((1 + gamma) * b + (1 - gamma) * a)) := by
      ring
    _ ≤ B ^ 3 * s ^ 2 := by nlinarith
    _ ≤ (B ^ 2 * s) ^ 2 := by
      have hh := mul_nonneg hscale (sub_nonneg.mpr hB)
      nlinarith
    _ = (lam ^ H) ^ 2 := by rw [hH]
    _ = lam ^ (2 * H) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
      congr 1
      ring

/-- The chosen root level absorbs both the cap constant and the norm option. -/
theorem root_level_power
    {lam B s : ℝ} (hlam : 1 < lam) (hB : 0 < B) (hs : 0 < s) :
    lam ^ (Real.log s / Real.log lam + 2 * Real.log B / Real.log lam) =
      B ^ 2 * s := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < lam)]
  have he : Real.log lam *
      (Real.log s / Real.log lam + 2 * Real.log B / Real.log lam) =
        Real.log (B ^ 2 * s) := by
    rw [Real.log_mul (pow_pos hB _).ne' hs.ne', Real.log_pow]
    field_simp [(Real.log_pos hlam).ne']
    ring
  rw [he, Real.exp_log (mul_pos (pow_pos hB _) hs)]

end Submission.Obl.br3_endpoint_packet_moment_of_positive_transport
