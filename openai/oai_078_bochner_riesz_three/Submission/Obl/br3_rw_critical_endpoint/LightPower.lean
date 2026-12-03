import Submission.Obl.br3_rw_critical_endpoint.LightIteration

namespace Submission.Obl.br3_rw_critical_endpoint

open Submission.Lib.BR3HighLow

/-- Complementary point and light-line population powers give a linear high
error after paying the current deficit at the original scale. -/
theorem light_power_high_envelope {δ R C H Q s γ : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hQ : 0 ≤ Q) (hγ : 0 ≤ γ) (P L : Finset Plane)
    (hLQ : (L.card : ℝ) ≤ Q) :
    Real.sqrt (((C * R ^ (2 - s) * (P.card : ℝ)) *
      (H * Q * R ^ (1 + s - γ))) * (P.card : ℝ) * L.card / R) ≤
      Real.sqrt (C * H) * (P.card : ℝ) * Q * δ ^ (-γ / 2) * R := by
  have hR : 0 < R := hδ.trans_le hδR
  have harg : ((C * R ^ (2 - s) * (P.card : ℝ)) *
      (H * Q * R ^ (1 + s - γ))) * (P.card : ℝ) * L.card / R ≤
      (C * H) * (P.card : ℝ) ^ 2 * Q ^ 2 * (R ^ (1 - γ / 2)) ^ 2 := by
    calc
      _ ≤ ((C * R ^ (2 - s) * (P.card : ℝ)) *
          (H * Q * R ^ (1 + s - γ))) * (P.card : ℝ) * Q / R :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLQ (by positivity)) hR.le
      _ = _ := by
        rw [← Real.rpow_mul_natCast hR.le]
        have hpow : R ^ (2 - s) * R ^ (1 + s - γ) / R =
            R ^ ((1 - γ / 2) * (2 : ℕ)) := by
          rw [← Real.rpow_add hR]
          rw [show (2 - s) + (1 + s - γ) = (2 - γ) + 1 by ring,
            Real.rpow_add hR, Real.rpow_one, mul_div_cancel_right₀ _ hR.ne']
          congr 1
          push_cast
          ring
        calc
          _ = ((C * H) * (P.card : ℝ) ^ 2 * Q ^ 2) *
              (R ^ (2 - s) * R ^ (1 + s - γ) / R) := by ring
          _ = _ := by rw [hpow]
  have hsqrt : Real.sqrt (((C * R ^ (2 - s) * (P.card : ℝ)) *
      (H * Q * R ^ (1 + s - γ))) * (P.card : ℝ) * L.card / R) ≤
      Real.sqrt (C * H) * (P.card : ℝ) * Q * R ^ (1 - γ / 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ _ := harg
      _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC hH)]
  have hpow : R ^ (1 - γ / 2) ≤ δ ^ (-γ / 2) * R := by
    calc
      _ = R ^ (-γ / 2) * R := by
        rw [show 1 - γ / 2 = -γ / 2 + 1 by ring, Real.rpow_add hR, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ hδR (by linarith : -γ / 2 ≤ 0)) hR.le
  convert hsqrt.trans (mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ Real.sqrt (C * H) * (P.card : ℝ) * Q by positivity)) using 1 <;> ring

/-- Quantitative light incidence estimate used by the exponent bootstrap. -/
theorem light_power_incidence_bound {A δ K ε C H Q s γ : ℝ}
    (h : HighLow A) (hA : 1 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 ≤ K) (hε : 0 ≤ ε) (hC : 1 ≤ C) (hH : 1 ≤ H) (hγ : 0 ≤ γ)
    (P L : Finset Plane) (hPn : P.Nonempty) (hLn : L.Nonempty)
    (hLQ : (L.card : ℝ) ≤ Q)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hLbox : ∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hP : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 → ∀ x ∈ P,
      ((P.filter (fun y => dist y x ≤ K ^ j * δ)).card : ℝ) ≤
        C * (K ^ j * δ) ^ (2 - s) * P.card)
    (hL : ∀ j : ℕ, K * (K ^ j * δ) ≤ 1 → ∀ l ∈ L,
      ((L.filter (fun l' => dist l' l ≤ K ^ j * δ)).card : ℝ) ≤
        H * Q * (K ^ j * δ) ^ (1 + s - γ))
    (hcontract : A / K * K ^ (1 - ε) ≤ 1 / 2) :
    incidenceCount δ P L ≤
      2 * A * K ^ 2 * Real.sqrt (C * H) * δ ^ (1 - γ / 2 - ε) *
        (P.card : ℝ) * Q := by
  classical
  have hQ : 0 ≤ Q := (Nat.cast_nonneg _).trans hLQ
  have hK0 : 0 < K := by linarith
  let a := A * K ^ 2 * Real.sqrt (C * H) * (P.card : ℝ) * Q * δ ^ (-γ / 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hDP (j : ℕ) (hKR : K * (K ^ j * δ) ≤ 1) :
      1 ≤ C * (K ^ j * δ) ^ (2 - s) * (P.card : ℝ) := by
    obtain ⟨x, hx⟩ := hPn
    have hR : 0 ≤ K ^ j * δ := by positivity
    have hx' : x ∈ P.filter (fun y => dist y x ≤ K ^ j * δ) :=
      Finset.mem_filter.mpr ⟨hx, by simpa only [dist_self] using hR⟩
    exact (show (1 : ℝ) ≤ (P.filter (fun y => dist y x ≤ K ^ j * δ)).card from
      by exact_mod_cast Finset.card_pos.mpr ⟨x, hx'⟩).trans (hP j hKR x hx)
  have hDL (j : ℕ) (hKR : K * (K ^ j * δ) ≤ 1) :
      1 ≤ H * Q * (K ^ j * δ) ^ (1 + s - γ) := by
    obtain ⟨l, hl⟩ := hLn
    have hR : 0 ≤ K ^ j * δ := by positivity
    have hl' : l ∈ L.filter (fun l' => dist l' l ≤ K ^ j * δ) :=
      Finset.mem_filter.mpr ⟨hl, by simpa only [dist_self] using hR⟩
    exact (show (1 : ℝ) ≤ (L.filter (fun l' => dist l' l ≤ K ^ j * δ)).card from
      by exact_mod_cast Finset.card_pos.mpr ⟨l, hl'⟩).trans (hL j hKR l hl)
  have hroot1 : 1 ≤ Real.sqrt (C * H) := by
    have hh := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hC hH)
    simpa only [Real.sqrt_one] using hh
  have hpow1 : 1 ≤ δ ^ (-γ / 2) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -γ / 2 ≤ 0)
  have hcoef : K ≤ A * K ^ 2 := by
    exact (show K ≤ K ^ 2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) hA)
  have hterminal : K * ((P.card : ℝ) * L.card) ≤ 2 * a := by
    calc
      _ ≤ K * ((P.card : ℝ) * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLQ (Nat.cast_nonneg _)) hK0.le
      _ ≤ (A * K ^ 2) * ((P.card : ℝ) * Q) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ (A * K ^ 2) * Real.sqrt (C * H) * ((P.card : ℝ) * Q) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hroot1) (by positivity)
      _ ≤ (A * K ^ 2) * Real.sqrt (C * H) * ((P.card : ℝ) * Q) * δ ^ (-γ / 2) :=
        le_mul_of_one_le_right (by positivity) hpow1
      _ = a := by dsimp [a]; ring
      _ ≤ 2 * a := by linarith
  have hi := light_incidence_iteration h (by linarith) hδ hδ1 hK hε ha
    (show 0 ≤ 2 * a by positivity) P L
    (fun R => C * R ^ (2 - s) * P.card) (fun R => H * Q * R ^ (1 + s - γ))
    hPbox hLbox (fun j hj => ⟨hDP j hj, hDL j hj⟩) hP hL (by
      intro j hKR
      have hδR : δ ≤ K ^ j * δ := le_mul_of_one_le_left hδ.le
        (one_le_pow₀ (by linarith : 1 ≤ K))
      have hh := light_power_high_envelope (C := C) (H := H) (Q := Q) (s := s) (γ := γ)
        hδ hδR (by linarith) (by linarith)
        hQ hγ P L hLQ
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A * K ^ 2)).trans
        (le_of_eq (by dsimp [a]; ring))) le_rfl hterminal hcontract
  calc
    _ ≤ _ := hi
    _ = _ := by
      dsimp [a]
      have hpow : δ ^ (-γ / 2) * δ ^ (1 - ε) = δ ^ (1 - γ / 2 - ε) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      calc
        _ = (2 * A * K ^ 2 * Real.sqrt (C * H) * (P.card : ℝ) * Q) *
            (δ ^ (-γ / 2) * δ ^ (1 - ε)) := by ring
        _ = _ := by rw [hpow]; ring

end Submission.Obl.br3_rw_critical_endpoint
