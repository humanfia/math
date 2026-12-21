import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.Readiness
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.ScalarBounds

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Data.ListFrame

variable {α : Type} [MeasurableSpace α] {cfg : Data α} {k : ℕ} {r v m ε η : ℝ}
    (f : ListFrame cfg k r v m ε)

/-- A pooled submeasure with a terminal list completes Scalar readiness.
All fixed frames, coefficients, priors and original domination are retained. -/
theorem ready_of_submeasure (h : Valid cfg) (hr : 0 < r) (hεη : ε ≤ η)
    (law : Measure (α × ℝ)) (hle : law ≤ f.law)
    (hcaps : ScalarBounds cfg k r v m η f.coeff law)
    (hmass : ENNReal.ofReal (cfg.N k ^ (-η)) ≤ law univ)
    (terminal : Finset ((Fin 2 → ℤ) × ℤ))
    (hcard : (terminal.card : ℝ) * (cfg.N k ^ (-m)) ^ 2 ≤
      cfg.N k ^ η * cfg.N k ^ (cfg.d * v))
    (hterminal : ∀ᵐ p ∂law,
      (scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)),
        ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋) ∈ terminal) :
    Nonempty (ReadyFrame cfg k r v m (cfg.d * r + 1) cfg.S (m / 2) (max 1 (m / 10)) η) := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hεη
  have hdr : 0 ≤ cfg.d * r := mul_nonneg h.dimension_nonneg hr.le
  have hdom : law ≤ ENNReal.ofReal (cfg.N k ^ η) • f.prior.prod volume := by
    apply hle.trans
    apply f.law_domination.trans
    intro E
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
  have htime : law (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 :=
    le_antisymm ((hle _).trans_eq f.time_support) bot_le
  have hfactor : (cfg.N k ^ (cfg.d * r))⁻¹ *
      (cfg.N k ^ (-(r + v))) ^ (-cfg.d) = cfg.N k ^ (cfg.d * v) := by
    rw [← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le, ← Real.rpow_add hN]
    congr 1
    ring
  have hgood := ae_mono hle f.good_ae
  have hheight : cfg.N k ^ (m / 10) ≤ cfg.N k ^ max 1 (m / 10) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)
  refine ⟨{
    parent := f.parent
    t₀ := f.t₀
    q := f.q
    z₀ := f.z₀
    zv := f.zv
    background := f.background
    prior := f.prior
    law := law
    coeff := f.coeff
    good := f.good
    good_measurable := f.good_measurable
    good_subset := f.good_subset
    good_ae := hgood
    admissible := ?_
    mass_lower := hmass
    q_pos := f.q_pos
    q_eq := f.q_eq
    time_eq := f.time_eq
    background_degree := f.background_degree
    background_bound := f.background_bound.trans hheight
    frame_bound := f.frame_bound.trans hheight
    scalarY_eq := f.scalarY_eq
    scalarX_eq := f.scalarX_eq
    original_domination := ?_
  }⟩
  · refine ⟨f.coeff_measurable, f.prior_probability, hdom, htime,
      (fun l i => (f.coeff_bound l i).trans hpow),
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith),
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith), hcaps.pure,
      ⟨terminal, ?_, ?_⟩, hcaps.angular⟩
    · rw [mul_assoc, hfactor]
      exact hcard
    · simpa only [neg_add, sub_eq_add_neg] using hterminal
  · have hf : Measurable (fun p : α × ℝ => (p.1, f.t₀ + f.q * p.2)) := by fun_prop
    have hmap := Measure.map_mono hle hf
    intro E
    have horig := f.original_domination E
    simp only [Measure.smul_apply, smul_eq_mul] at horig ⊢
    exact (mul_le_mul' le_rfl (hmap E)).trans horig

end Data.ListFrame

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
