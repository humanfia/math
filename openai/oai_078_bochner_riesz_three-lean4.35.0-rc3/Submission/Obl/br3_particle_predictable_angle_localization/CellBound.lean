/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/CellBound.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.CellGeometry

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization (rescale gridIndex logTransport_normalize)

set_option maxHeartbeats 800000

/-- Apply a bound at the residual aspect in one positive-mass row cell.
The conditioning entropy cancels exactly with the cap-level correction. -/
theorem localize_cell_bound {γ ρ a d B : ℝ}
    (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hda : d ≤ a)
    (hB : ∀ F' : FiniteCapData γ ρ (a - d), F'.excess ≤ B)
    (F : FiniteCapData γ ρ a) (θ : Fin F.n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hcoh : ∀ i j, 0 < F.p i j → |(F.r j * star (θ i)).im| ≤ 16 * ρ ^ d)
    (x : RowCell)
    (hmass : 0 < ∑ i, ∑ j, if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.p i j else 0) :
    (∑ i, ∑ j, if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.p i j else 0) *
        Real.log (1 / ρ) * ((1 - γ) * a - F.h - B) ≤
      logTransport (fun i j => if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.p i j else 0)
        (fun i => if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.μ i else 0)
        (fun j => ∑ i, if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.p i j else 0) F.c +
      (∑ i, ∑ j, if rowCell (ρ ^ d) θ F.V F.A₀ i = x then F.p i j else 0) *
        (8 * Real.log 16) := by
  classical
  let P := fun i => rowCell (ρ ^ d) θ F.V F.A₀ i = x
  let p₀ := fun i j => if P i then F.p i j else 0
  let μ₀ := fun i => if P i then F.μ i else 0
  let ν₀ := fun j => ∑ i, p₀ i j
  let lam := ∑ i, ∑ j, p₀ i j
  have hlam : 0 < lam := hmass
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  let Q := angleFrame (ρ ^ d) θ x.1
  let v₀ := cellOrigin (ρ ^ d) Q x.2.1
  let a₀ := cellOrigin (ρ ^ d) Q x.2.2
  have hQ : ‖Q‖ = 1 := angleFrame_norm _ θ hθ _
  let V' := fun i => if P i then rescale 128 0 (stretch (ρ ^ d) Q v₀ (F.V i)) else 0
  let A₀' := fun i => if P i then rescale 128 0 (stretch (ρ ^ d) Q a₀ (F.A₀ i)) else 0
  let r' := fun j => stretchedFrame (ρ ^ d) (F.r j * star Q)
  let z' := fun j => rescale 128 0 (stretch (ρ ^ d) Q v₀ (F.z j))
  let w' := fun j => rescale 128 0 (stretch (ρ ^ d) Q (a₀ + F.c j • v₀) (F.w j))
  let h' := F.h - (1 - γ) * d + Real.log (16 / lam) / Real.log (1 / ρ) +
    7 * Real.log 16 / Real.log (1 / ρ)
  have hp₀ : ∀ i j, 0 ≤ p₀ i j := fun i j => ite_nonneg (F.nonneg i j) le_rfl
  have hμ : ∀ i, 0 ≤ F.μ i := by
    intro i
    rw [F.row]
    exact sum_nonneg fun j _ => F.nonneg i j
  have hrow : ∀ i, μ₀ i = ∑ j, p₀ i j := by
    intro i
    by_cases hi : P i <;> simp [p₀, μ₀, hi, F.row]
  have hμ₀ : ∀ i, 0 ≤ μ₀ i := fun i => ite_nonneg (hμ i) le_rfl
  have hμnorm : ∀ i, 0 ≤ μ₀ i / lam := fun i => div_nonneg (hμ₀ i) hlam.le
  have hdom : ∀ i, μ₀ i / lam ≤ F.μ i / lam := by
    intro i
    apply div_le_div_of_nonneg_right _ hlam.le
    dsimp only [μ₀]
    split_ifs
    · exact le_rfl
    · exact hμ i
  have hcap₁ := capMassBound_stretch hρ hρ1 hγ hd hlam hQ v₀ a₀ hμ hdom F.cap
  have hcap₂ := capMassBound_div_128 hρ hρ1 hμnorm hcap₁
  have hcap₃ : CapMassBound ρ γ (1 + (a - d)) (fun i => μ₀ i / lam) V' A₀' h' := by
    have hcap₄ := capMassBound_of_eq_on_support hcap₂
      (V' := V') (A₀' := A₀')
      (fun i hi => by
        have hPi : P i := by by_contra hn; simp [μ₀, hn] at hi
        simp only [V', if_pos hPi])
      (fun i hi => by
        have hPi : P i := by by_contra hn; simp [μ₀, hn] at hi
        simp only [A₀', if_pos hPi])
    convert hcap₄ using 1 <;> ring
  have hnorm : ∀ i, ‖V' i‖ ≤ 2 ∧ ‖A₀' i‖ ≤ 2 := by
    intro i
    by_cases hi : P i
    · simpa only [V', A₀', if_pos hi] using cell_normalized_norm hs θ F.V F.A₀ hθ x i hi
    · simp [V', A₀', hi]
  have htime : ∀ j, F.c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r' j‖ = 1 := by
    intro j
    refine ⟨(F.time j).1, stretchedFrame_norm hs hs1 ?_⟩
    simp only [norm_mul, norm_star, hQ, (F.time j).2, mul_one]
  have hcompat : ∀ i j, 0 < p₀ i j / lam →
      |((V' i - z' j) * r' j).re| ≤ 1 ∧
      |((V' i - z' j) * r' j).im| ≤ ρ ^ (a - d) ∧
      |((A₀' i + F.c j • V' i - w' j) * r' j).re| ≤ ρ ∧
      |((A₀' i + F.c j • V' i - w' j) * r' j).im| ≤ ρ ^ (a - d + 1) := by
    intro i j hij
    have hpij : 0 < p₀ i j := (div_pos_iff_of_pos_right hlam).mp hij
    have hPi : P i := by by_contra hn; simp [p₀, hn] at hpij
    have hFij : 0 < F.p i j := by simpa only [p₀, if_pos hPi] using hpij
    have hx : gridIndex (16 * ρ ^ d) (θ i) = x.1 := congrArg Prod.fst hPi
    have hangle := angleFrame_sine (F.time j).2 (hcoh i j hFij) (angleFrame_close hs θ i)
    rw [hx] at hangle
    obtain ⟨h1, h2, h3, h4⟩ := F.compat i j hFij
    have hh := normalized_stretch_transport (v₀ := v₀) (a₀ := a₀)
      hρ hρ1.le hd hda hQ (F.time j).2 hangle ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [V', A₀', if_pos hPi, z', w', r']
    exact ⟨hh.1.1, hh.1.2, hh.2.1, hh.2.2⟩
  let G : FiniteCapData γ ρ (a - d) :=
    { n := F.n
      m := F.m
      p := fun i j => p₀ i j / lam
      μ := fun i => μ₀ i / lam
      ν := fun j => ν₀ j / lam
      V := V'
      A₀ := A₀'
      c := F.c
      r := r'
      z := z'
      w := w'
      h := h'
      nonneg := fun i j => div_nonneg (hp₀ i j) hlam.le
      prob := by simp only [← sum_div]; exact div_self hlam.ne'
      row := fun i => by rw [← sum_div, ← hrow]
      col := fun j => by rw [← sum_div]
      norm := hnorm
      time := htime
      sep := F.sep
      compat := hcompat
      cap := hcap₃ }
  have hlocal := hB G
  have hinfo := logTransport_normalize p₀ μ₀ ν₀ F.c hp₀ hrow (fun _ => rfl) hlam rfl
  change lam * logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
    (fun j => ν₀ j / lam) F.c = logTransport p₀ μ₀ ν₀ F.c + lam * Real.log lam at hinfo
  change (1 - γ) * (a - d) -
    logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
      (fun j => ν₀ j / lam) F.c / Real.log (1 / ρ) - h' ≤ B at hlocal
  dsimp only [h'] at hlocal
  rw [Real.log_div (by norm_num : (16 : ℝ) ≠ 0) hlam.ne'] at hlocal
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hlocal) (mul_nonneg hlam.le hell.le)
  have hcalc : lam * Real.log (1 / ρ) *
      ((1 - γ) * (a - d) -
        logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
          (fun j => ν₀ j / lam) F.c / Real.log (1 / ρ) -
        (F.h - (1 - γ) * d + (Real.log 16 - Real.log lam) / Real.log (1 / ρ) +
          7 * Real.log 16 / Real.log (1 / ρ)) - B) =
      lam * Real.log (1 / ρ) * ((1 - γ) * a - F.h - B) -
        lam * logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
          (fun j => ν₀ j / lam) F.c + lam * Real.log lam - lam * (8 * Real.log 16) := by
    field_simp [hell.ne']
    <;> ring
  rw [hcalc, hinfo] at hh
  change lam * Real.log (1 / ρ) * ((1 - γ) * a - F.h - B) ≤
    logTransport p₀ μ₀ ν₀ F.c + lam * (8 * Real.log 16)
  linarith only [hh]

end Submission.Obl.br3_particle_predictable_angle_localization
