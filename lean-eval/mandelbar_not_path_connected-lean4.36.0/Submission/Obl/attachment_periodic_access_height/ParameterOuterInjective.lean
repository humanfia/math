import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParameterInfinity

/-!
# Injectivity of the parameter coordinate near infinity

The Böttcher coordinate has zero constant term at infinity. Thus critical
orbits with the same parameter coordinate have difference tending to zero.
For parameters of norm at least eight, the reciprocal-coordinate estimates
keep the sums of corresponding iterates large. The difference recurrence
then forces the parameters to agree.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma hasDerivAt_rkappa_zero (c : ℂ) : HasDerivAt (rkappa c) 0 0 := by
  have hd : DifferentiableAt ℂ (rkappa c) 0 :=
    ((rbott_rkappa c).diff 0 (zero_mem_rdom c)).differentiableAt
      ((isOpen_rdom c).mem_nhds (zero_mem_rdom c))
  have he : (fun u => rkappa c (-u)) =ᶠ[𝓝 0] rkappa c := by
    filter_upwards [(isOpen_rdom c).mem_nhds (zero_mem_rdom c)] with u hu
    exact rkappa_neg hu
  have hder := he.deriv_eq
  rw [deriv_comp_neg, neg_zero] at hder
  have hz : deriv (rkappa c) 0 = 0 := by linear_combination - (1 / 2 : ℂ) * hder
  simpa only [hz] using hd.hasDerivAt

lemma bott_eq_mul_inv_rkappa (c w : ℂ) : bott c w = w * (rkappa c w⁻¹)⁻¹ := by
  simp only [bott, rpsi, mul_inv_rev, inv_inv, mul_comm]

/-- The constant term of the normalized Böttcher coordinate is zero. -/
theorem tendsto_bott_sub (c : ℂ) :
    Tendsto (fun w => bott c w - w) (cocompact ℂ) (𝓝 0) := by
  have hk0 : rkappa c 0 = 1 := (rbott_rkappa c).at_zero
  have hi : HasDerivAt (fun u => (rkappa c u)⁻¹) 0 0 := by
    convert! (hasDerivAt_rkappa_zero c).inv (by rw [hk0]; exact one_ne_zero) using 1 <;> simp
  have ht : Tendsto (fun u : ℂ => ‖u‖⁻¹ * ‖(rkappa c u)⁻¹ - 1‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [sub_zero, hk0, inv_one, smul_zero] using
      (hasDerivAt_iff_tendsto.mp hi)
  have hinv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (ht.comp hinv).congr
  intro w
  dsimp only [Function.comp_def]
  rw [norm_inv, inv_inv, bott_eq_mul_inv_rkappa,
    show w * (rkappa c w⁻¹)⁻¹ - w = w * ((rkappa c w⁻¹)⁻¹ - 1) by ring,
    norm_mul]

/-- Equality of external critical coordinates implies asymptotically equal
critical orbits, in absolute distance. -/
theorem tendsto_orbit_sub_of_ppar_eq {c d : ℂ} (hc : c ∉ Mandelbar)
    (hd : d ∉ Mandelbar) (he : ppar c = ppar d) :
    Tendsto (fun n : ℕ => (Tantibar c)^[n] c - (Tantibar d)^[n] d)
      atTop (𝓝 0) := by
  have hbc := (tendsto_bott_sub c).comp (tendsto_cocompact_iterate (param_mem_bdom hc))
  have hbd := (tendsto_bott_sub d).comp (tendsto_cocompact_iterate (param_mem_bdom hd))
  have hh := hbd.sub hbc
  rw [sub_zero] at hh
  apply hh.congr
  intro n
  dsimp only [Function.comp_def]
  have he' : bott c ((Tantibar c)^[n] c) = bott d ((Tantibar d)^[n] d) := by
    rw [bott_iterate (param_mem_bdom hc), bott_iterate (param_mem_bdom hd)]
    exact congrArg ((fun z : ℂ => conj z ^ 2)^[n]) he
  rw [he']
  ring

lemma not_mem_mandelbar_of_large {c : ℂ} (hc : 8 ≤ ‖c‖) : c ∉ Mandelbar := by
  intro hm
  have := mandelbar_subset_closedBall hm
  rw [mem_closedBall_zero_iff] at this
  linarith

lemma norm_param_le_iterate_of_large {c : ℂ} (hc : 8 ≤ ‖c‖) (n : ℕ) :
    ‖c‖ ≤ ‖(Tantibar c)^[n] c‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hg := norm_sq_sub_norm_le_norm_tantibar c ((Tantibar c)^[n] c)
    nlinarith

lemma bott_mul_rkappa {c w : ℂ} (hw : w ∈ bdom c) :
    bott c w * rkappa c w⁻¹ = w := by
  have hk := (rbott_rkappa c).ne_zero _ (inv_mem_rdom_of_mem_bdom hw)
  rw [bott_eq_mul_inv_rkappa, mul_assoc, inv_mul_cancel₀ hk, mul_one]

/-- Same external coordinates force a large sum, preventing cancellation in
the difference recurrence. -/
lemma two_le_norm_orbit_add_of_large {c d : ℂ} (hc : 8 ≤ ‖c‖) (hd : 8 ≤ ‖d‖)
    (he : ppar c = ppar d) (n : ℕ) :
    2 ≤ ‖(Tantibar c)^[n] c + (Tantibar d)^[n] d‖ := by
  set v := (Tantibar c)^[n] c
  set w := (Tantibar d)^[n] d
  set B := bott c v
  have hvc : ‖c‖ ≤ ‖v‖ := norm_param_le_iterate_of_large hc n
  have hwd : ‖d‖ ≤ ‖w‖ := norm_param_le_iterate_of_large hd n
  have hcv : v ∈ bdom c := iterate_mem_bdom
    (param_mem_bdom (not_mem_mandelbar_of_large hc)) n
  have hdw : w ∈ bdom d := iterate_mem_bdom
    (param_mem_bdom (not_mem_mandelbar_of_large hd)) n
  have heB : bott d w = B := by
    dsimp only [B, v, w]
    rw [bott_iterate (param_mem_bdom (not_mem_mandelbar_of_large hc)),
      bott_iterate (param_mem_bdom (not_mem_mandelbar_of_large hd))]
    exact congrArg ((fun z : ℂ => conj z ^ 2)^[n]) he.symm
  have hbv : v = B * rkappa c v⁻¹ := (bott_mul_rkappa hcv).symm
  have hbw : w = B * rkappa d w⁻¹ := by rw [← heB]; exact (bott_mul_rkappa hdw).symm
  have hkc : ‖rkappa c v⁻¹ - 1‖ ≤ 1 / 4 := by
    apply (norm_rkappa_sub_one_of_large hc ?_).trans
    · rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < ‖c‖) (by norm_num)]
      linarith
    · rw [norm_inv]
      exact inv_anti₀ (by linarith) hvc
  have hkd : ‖rkappa d w⁻¹ - 1‖ ≤ 1 / 4 := by
    apply (norm_rkappa_sub_one_of_large hd ?_).trans
    · rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < ‖d‖) (by norm_num)]
      linarith
    · rw [norm_inv]
      exact inv_anti₀ (by linarith) hwd
  have hkc' : ‖rkappa c v⁻¹‖ ≤ 5 / 4 := by
    have ht := norm_add_le (rkappa c v⁻¹ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at ht
    linarith
  have hB : 4 ≤ ‖B‖ := by
    have hnm : ‖v‖ ≤ ‖B‖ * (5 / 4) := by
      rw [hbv, norm_mul]
      exact mul_le_mul_of_nonneg_left hkc' (norm_nonneg _)
    linarith
  have hsum : 3 / 2 ≤ ‖rkappa c v⁻¹ + rkappa d w⁻¹‖ := by
    have ht := norm_add_le (rkappa c v⁻¹ - 1) (rkappa d w⁻¹ - 1)
    have heq : (rkappa c v⁻¹ - 1) + (rkappa d w⁻¹ - 1) =
        (rkappa c v⁻¹ + rkappa d w⁻¹) - 2 := by ring
    rw [heq] at ht
    have hl := norm_sub_norm_le (2 : ℂ) (rkappa c v⁻¹ + rkappa d w⁻¹)
    rw [Complex.norm_two, norm_sub_rev] at hl
    linarith
  change 2 ≤ ‖v + w‖
  rw [hbv, hbw, ← mul_add, norm_mul]
  nlinarith

/-- Exterior injectivity is already true on the region `‖c‖ ≥ 8`. -/
theorem injOn_ppar_outer : Set.InjOn ppar {c : ℂ | 8 ≤ ‖c‖} := by
  intro c hc d hd he
  have hsum := two_le_norm_orbit_add_of_large hc hd he
  have hbound : ∀ n : ℕ, ‖c - d‖ ≤ ‖(Tantibar c)^[n] c - (Tantibar d)^[n] d‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      set v := (Tantibar c)^[n] c
      set w := (Tantibar d)^[n] d
      have heq : Tantibar c v - Tantibar d w = conj (v - w) * conj (v + w) + (c - d) := by
        simp only [Tantibar, map_sub, map_add]
        ring
      have hlow := norm_sub_norm_le (conj (v - w) * conj (v + w)) (-(c - d))
      rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_conj, Complex.norm_conj] at hlow
      rw [heq]
      have hs : 2 ≤ ‖v + w‖ := hsum n
      have hv : 0 ≤ ‖v - w‖ := norm_nonneg _
      nlinarith
  have ht := (tendsto_orbit_sub_of_ppar_eq (not_mem_mandelbar_of_large hc)
    (not_mem_mandelbar_of_large hd) he).norm
  rw [norm_zero] at ht
  have hz := ge_of_tendsto ht (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

end Submission.Obl.attachment_periodic_access_height
