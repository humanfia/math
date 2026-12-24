import Submission.Obl.Root.NParam
import Submission.Obl.Root.Keys

/-!
# The second angle equality gives `Q₂(ρ) = 0`
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

lemma Q2_zero (τ K L : ℂ) (r ρ : ℝ) (z : ℂ) (α β γ α' β' γ' : ℝ)
    (hτ : τ.im ≠ 0) (hr : 0 < r) (hγ : 0 < γ) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ')
    (hsum' : α' + β' + γ' = 1)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ)
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ)
    (hKz : K = 1 - (r : ℂ) * conj z)
    (hLz : L = τ * (1 - (ρ : ℂ) * z))
    (hz : z.re ^ 2 + z.im ^ 2 = 1)
    (hKang : InsideAngleC L 1 0 K)
    (h2 : angle3 L 1 K = angle3 L (τ / 2) τ) :
    2 * (τ.re * z.im + τ.im * z.re) * ρ ^ 2
      - (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * ρ
      + ((τ.re * z.im + τ.im * z.re) - z.im) = 0 := by
  obtain ⟨s, t, hs, ht, hKang'⟩ := hKang
  have hKm1im : (K - 1).im = γ * τ.im := K_sub_one_im hKrep
  have hKne1 : K ≠ 1 := K_ne_one hτ hγ hKrep
  have hLne1 : L ≠ 1 := L_ne_one hτ hβ' hγ' hLrep
  have hLnehalf : L - τ / 2 ≠ 0 := by
    intro h
    have h2L : 2 * L = τ := by linear_combination 2 * h
    have him2 : 2 * L.im = τ.im := by
      have := congrArg Complex.im h2L
      simpa [Complex.mul_re, Complex.mul_im] using this
    have hre2 : 2 * L.re = τ.re := by
      have := congrArg Complex.re h2L
      simpa [Complex.mul_re, Complex.mul_im] using this
    rw [L_im hLrep] at him2
    rw [L_re hLrep] at hre2
    have hcoef : β' / 2 + γ' = 1 / 2 := by
      have hb : (β' + 2 * γ' - 1) * τ.im = 0 := by linarith
      have h0 : β' + 2 * γ' - 1 = 0 := (mul_eq_zero.mp hb).resolve_right hτ
      linarith
    rw [hcoef] at hre2
    linarith
  have hτhalfne : (τ / 2 : ℂ) ≠ 0 := by
    intro h
    have : τ = 0 := by linear_combination 2 * h
    exact tau_ne_zero hτ this
  -- ## The angle equality in vector form
  have h2' : InnerProductGeometry.angle (L - 1) (K - 1)
      = InnerProductGeometry.angle (L - τ / 2) (τ / 2) := by
    have h := h2
    simp only [angle3] at h
    have hτ2 : τ - τ / 2 = τ / 2 := by ring
    rw [hτ2] at h
    exact h
  -- ## Imaginary parts of the two cross terms
  have hKang'' : (s : ℂ) * (L - 1) = (K - 1) + (t : ℂ) := by
    have h := hKang'
    simp only [Complex.real_smul] at h
    rw [h]
    ring
  have hp2im : ((L - 1) * conj (K - 1)).im = -(t * γ * τ.im) / s := by
    have key : (s : ℂ) * ((L - 1) * conj (K - 1)) = ((K - 1) + (t : ℂ)) * conj (K - 1) := by
      rw [← mul_assoc, hKang'']
    have him := congrArg Complex.im key
    rw [Complex.im_ofReal_mul] at him
    have hrhs : (((K - 1) + (t : ℂ)) * conj (K - 1)).im = -t * (K - 1).im := by
      have h1 : ((K - 1) + (t : ℂ)) * conj (K - 1)
          = (K - 1) * conj (K - 1) + (t : ℂ) * conj (K - 1) := by ring
      rw [h1, Complex.add_im, Complex.mul_conj, Complex.ofReal_im, zero_add,
        Complex.im_ofReal_mul, Complex.conj_im]
      ring
    rw [hrhs, hKm1im] at him
    have hsne : (s : ℝ) ≠ 0 := hs.ne'
    field_simp
    linarith
  have hq2im : ((L - τ / 2) * conj (τ / 2)).im = -(α' / 2) * τ.im := by
    have hconj : conj (τ / 2) = conj τ / 2 := by
      have h2 : τ / 2 = τ * (1 / 2 : ℂ) := by ring
      rw [h2, map_mul]
      have hc2 : conj ((1/2 : ℂ)) = (1/2 : ℂ) := by
        rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.conj_ofReal (1/2)
      rw [hc2]
      ring
    have key : (2 : ℂ) * ((L - τ / 2) * conj (τ / 2)) = (L - τ / 2) * conj τ := by
      rw [show (2 : ℂ) * ((L - τ / 2) * conj (τ / 2))
          = (L - τ / 2) * ((2 : ℂ) * conj (τ / 2)) by ring, hconj]
      ring
    have him := congrArg Complex.im key
    rw [im_two_mul] at him
    have hrhs : ((L - τ / 2) * conj τ).im = -α' * τ.im := by
      rw [L_rep hLrep]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hrhs] at him
    linarith
  -- ## Same sign
  have hsign2 : (0 < ((L - 1) * conj (K - 1)).im ∧
        0 < ((L - τ / 2) * conj (τ / 2)).im) ∨
      (((L - 1) * conj (K - 1)).im < 0 ∧ ((L - τ / 2) * conj (τ / 2)).im < 0) := by
    have hsγ : 0 < (t * γ) / s := div_pos (mul_pos ht hγ) hs
    have hα2 : 0 < α' / 2 := by linarith
    have hp2' : ((L - 1) * conj (K - 1)).im = -((t * γ) / s) * τ.im := by
      rw [hp2im]; ring
    have hq2' : ((L - τ / 2) * conj (τ / 2)).im = -(α' / 2) * τ.im := hq2im
    rcases lt_or_gt_of_ne (Ne.symm hτ) with hti | hti
    · right
      rw [hp2', hq2']
      constructor
      · have : 0 < (t * γ) / s * τ.im := mul_pos hsγ hti
        linarith
      · have : 0 < α' / 2 * τ.im := mul_pos hα2 hti
        linarith
    · left
      rw [hp2', hq2']
      constructor
      · have : (t * γ) / s * τ.im < 0 := mul_neg_of_pos_of_neg hsγ hti
        linarith
      · have : α' / 2 * τ.im < 0 := mul_neg_of_pos_of_neg hα2 hti
        linarith
  obtain ⟨m2, hm2pos, hm2⟩ := exists_pos_real_mul_of_angle_eq_same_side
    (a := L - 1) (b := K - 1) (c := L - τ / 2) (d := τ / 2)
    (sub_ne_zero.mpr hLne1) (sub_ne_zero.mpr hKne1) hLnehalf hτhalfne h2' hsign2
  -- ## Realness of `(K-1)(L-τ/2)conj((L-1)(τ/2))`
  have hm2c : conj (L - 1) * (K - 1) = (m2 : ℂ) * (conj (L - τ / 2) * (τ / 2)) := by
    have h := congrArg (starRingEnd ℂ) hm2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at h
    exact h
  have hE1eq : (K - 1) * (L - τ / 2) * conj ((L - 1) * (τ / 2))
      = ((m2 * Complex.normSq (L - τ / 2) * Complex.normSq (τ / 2) : ℝ) : ℂ) := by
    have h1 : (K - 1) * conj (L - 1) = (m2 : ℂ) * (conj (L - τ / 2) * (τ / 2)) := by
      rw [← hm2c]; ring
    rw [map_mul]
    calc (K - 1) * (L - τ / 2) * (conj (L - 1) * conj (τ / 2))
        = ((K - 1) * conj (L - 1)) * ((L - τ / 2) * conj (τ / 2)) := by ring
      _ = ((m2 : ℂ) * (conj (L - τ / 2) * (τ / 2))) * ((L - τ / 2) * conj (τ / 2)) := by
            rw [h1]
      _ = (m2 : ℂ) * ((L - τ / 2) * conj (L - τ / 2)) * ((τ / 2) * conj (τ / 2)) := by ring
      _ = (m2 : ℂ) * ((Complex.normSq (L - τ / 2) : ℝ) : ℂ)
            * ((Complex.normSq (τ / 2) : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.mul_conj]
      _ = ((m2 * Complex.normSq (L - τ / 2) * Complex.normSq (τ / 2) : ℝ) : ℂ) := by
            push_cast; ring
  have hE1 : ((K - 1) * (L - τ / 2) * conj ((L - 1) * (τ / 2))).im = 0 := by
    rw [hE1eq, Complex.ofReal_im]
  have hfac1 : (K - 1) * (2 * L - τ) * conj ((L - 1) * τ)
      = 4 * ((K - 1) * (L - τ / 2) * conj ((L - 1) * (τ / 2))) := by
    have h1 : 2 * L - τ = 2 * (L - τ / 2) := by ring
    have h2 : conj ((L - 1) * τ) = 2 * conj ((L - 1) * (τ / 2)) := by
      have e : (L - 1) * τ = 2 * ((L - 1) * (τ / 2)) := by ring
      have hc2 : conj (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.conj_ofReal 2
      rw [e, map_mul, hc2]
    rw [h1, h2]; ring
  have hE1' : ((K - 1) * (2 * L - τ) * conj ((L - 1) * τ)).im = 0 := by
    rw [hfac1, im_four_mul, hE1]
    ring
  have hkey1 : ((K - 1) * (2 * L - τ) * conj ((L - 1) * τ)).im
      = r * (τ.re ^ 2 + τ.im ^ 2) *
          (2 * (τ.re * z.im + τ.im * z.re) * ρ ^ 2
            - (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * ρ
            + ((τ.re * z.im + τ.im * z.re) - z.im)) := by
    rw [hKz, hLz]
    exact key_one τ z r ρ hz
  have hrS : r * (τ.re ^ 2 + τ.im ^ 2) ≠ 0 := by
    apply mul_ne_zero hr.ne'
    have h := Complex.normSq_pos.mpr (tau_ne_zero hτ)
    rw [Complex.normSq_apply] at h
    nlinarith
  rw [hE1'] at hkey1
  exact (mul_eq_zero.mp hkey1.symm).resolve_left hrS

end Submission.Obl.Root
