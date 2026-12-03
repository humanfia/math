-- Adapted from this LOT tree, obligation o139, session x0595, commit ea897b30e003c36a7a6fa6e34734a161f5c6ef75
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/CanonicalRowFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PolynomialMassFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace Cut

/-- The literal canonical coefficient identity converts a selected mass
bin floor to a physical earlier-row floor. The fixed normalization costs
one additional precision power, uniformly before all rows and laws. -/
theorem exists_canonical_row_floor_precision (C : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε Eoriginal m A ξ : ℝ, 0 < ε → ε < ε₀ →
      ∀ co z : ℂ, ε ^ A * Eoriginal ≤ m → ε ^ ξ * m ≤ ‖co‖ ^ 2 → co = (C : ℂ) * z →
      ε ^ (A + ξ + 1) * Eoriginal ≤ ‖z‖ ^ 2 := by
  refine ⟨1 / (C ^ 2 + 1), by positivity, ?_⟩
  intro ε Eoriginal m A ξ he hsmall co z hfloor hco hcanonical
  have hnorm : ‖co‖ ^ 2 = C ^ 2 * ‖z‖ ^ 2 := by
    rw [hcanonical, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcoeff : ε ^ (A + ξ) * Eoriginal ≤ C ^ 2 * ‖z‖ ^ 2 := by
    calc
      _ = ε ^ ξ * (ε ^ A * Eoriginal) := by rw [← mul_assoc, ← Real.rpow_add he]; congr 1; ring
      _ ≤ ε ^ ξ * m := mul_le_mul_of_nonneg_left hfloor (Real.rpow_pos_of_pos he _).le
      _ ≤ ‖co‖ ^ 2 := hco
      _ = _ := hnorm
  have hCε : C ^ 2 * ε ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < C ^ 2 + 1)).mp hsmall
    nlinarith only [hh, he, sq_nonneg C]
  have hstep : ε ^ (A + ξ + 1) = ε * ε ^ (A + ξ) := by
    rw [Real.rpow_add he, Real.rpow_one]
    ring
  calc
    _ = ε * (ε ^ (A + ξ) * Eoriginal) := by
      rw [hstep]
      ring
    _ ≤ ε * (C ^ 2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left hcoeff he.le
    _ = (C ^ 2 * ε) * ‖z‖ ^ 2 := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCε (sq_nonneg _)

end Cut

namespace PacketSystem

/-- Every occupied canonical earlier row has a fixed polynomial floor
relative to the ORIGINAL root energy. The selected mass-bin floor is
derived from actual current winner/Bessel/count data. -/
theorem exists_selected_canonical_row_floor_precision
    (B : ClassBounds) (hB : B.Valid) (Cmass Q Ccanonical : ℝ) (degree : ℕ)
    (hmass : 0 ≤ Cmass) (hQ : 0 ≤ Q) (P : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      ∀ (Eoriginal Moriginal m ξ : ℝ) (q : ℕ) (F : Finset (Fin S.n)) (O : Fin S.m),
      0 ≤ m → (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ m) →
      S.ε ^ P * Eoriginal ≤ Moriginal →
      Moriginal ≤ Cmass * (q : ℝ) ^ 2 * ‖S.pairing O (S.superpos F S.co)‖ ^ 2 →
      (q : ℝ) ≤ Q * ((S.n : ℝ) + 1) ^ degree →
      ∀ (i : Fin S.n) (z : ℂ), S.ε ^ ξ * m ≤ ‖S.co i‖ ^ 2 →
        S.co i = (Ccanonical : ℂ) * z →
        S.ε ^ (P + (4 * (degree : ℝ) + 2) * B.Hhi + ξ + 2) * Eoriginal ≤ ‖z‖ ^ 2 := by
  obtain ⟨εM, hεM, hbin⟩ := exists_selected_polynomial_mass_floor_precision B hB Cmass Q degree hmass hQ P
  obtain ⟨εC, hεC, hcanonical⟩ := Cut.exists_canonical_row_floor_precision Ccanonical
  refine ⟨min εM εC, lt_min hεM hεC, ?_⟩
  intro S hS hsmall Eoriginal Moriginal m ξ q F O hm hco hfloor hM hq i z hcoef hcanonicalEq
  have hselected := hbin S hS (hsmall.trans_le (min_le_left _ _))
    Eoriginal Moriginal m q F O hm hco hfloor hM hq
  have hh := hcanonical S.ε Eoriginal m
    (P + (4 * (degree : ℝ) + 2) * B.Hhi + 1) ξ hS.1
    (hsmall.trans_le (min_le_right _ _)) (S.co i) z hselected hcoef hcanonicalEq
  convert hh using 1 <;> ring

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
