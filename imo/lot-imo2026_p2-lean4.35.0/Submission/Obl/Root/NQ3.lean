import Submission.Obl.Root.NQ2

/-!
# The third angle equality gives `Q₃(r) = 0`
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

lemma Q3_zero (τ K L : ℂ) (r ρ : ℝ) (z : ℂ) (α β γ α' β' γ' : ℝ)
    (hτ : τ.im ≠ 0) (hρ : 0 < ρ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ')
    (hsum : α + β + γ = 1) (hsum' : α' + β' + γ' = 1)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ)
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ)
    (hKz : K = 1 - (r : ℂ) * conj z)
    (hLz : L = τ * (1 - (ρ : ℂ) * z))
    (hz : z.re ^ 2 + z.im ^ 2 = 1)
    (hLang : InsideAngleC 0 τ K L)
    (h3 : angle3 L τ K = angle3 1 (1/2) K) :
    -2 * (τ.re * z.im + τ.im * z.re) * r ^ 2
      + (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * r
      + ((τ.re ^ 2 + τ.im ^ 2) * z.im - (τ.re * z.im + τ.im * z.re)) = 0 := by
  obtain ⟨s', t', hs', ht', hLang'⟩ := hLang
  have hKneτ : K ≠ τ := K_ne_tau hτ hα hβ hsum hKrep
  have hLneτ : L ≠ τ := L_ne_tau hτ hα' hβ' hsum' hLrep
  have hKhalfne : K - 1/2 ≠ 0 := K_ne_half hτ hγ hKrep
  -- ## The third angle equality in vector form
  have h3' : InnerProductGeometry.angle (L - τ) (K - τ)
      = InnerProductGeometry.angle ((1/2 : ℂ)) (K - 1/2) := by
    have h := h3
    simp only [angle3] at h
    have h1 : (1 : ℂ) - 1/2 = 1/2 := by ring
    rw [h1] at h
    exact h
  -- ## The inside-angle witness
  have hLang'' : (t' : ℂ) * (K - τ) = (L - τ) + (s' : ℂ) * τ := by
    have h := hLang'
    simp only [Complex.real_smul] at h
    rw [show (0 : ℂ) - τ = -τ by ring] at h
    rw [h]
    ring
  -- ## Imaginary parts of the two cross terms
  have hτK : (τ * conj (K - τ)).im = (α + β / 2) * τ.im := by
    have hKsub : K - τ = ((α + β / 2 : ℝ) : ℂ) + ((γ - 1 : ℝ) : ℂ) * τ := by
      rw [K_rep hKrep]; push_cast; ring
    have hc : conj (K - τ)
        = ((α + β / 2 : ℝ) : ℂ) + ((γ - 1 : ℝ) : ℂ) * conj τ := by
      rw [hKsub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have e : τ * (((α + β / 2 : ℝ) : ℂ) + ((γ - 1 : ℝ) : ℂ) * conj τ)
        = ((α + β / 2 : ℝ) : ℂ) * τ + ((γ - 1 : ℝ) : ℂ) * (τ * conj τ) := by ring
    rw [hc, e, Complex.add_im]
    have h1 : (((α + β / 2 : ℝ) : ℂ) * τ).im = (α + β / 2) * τ.im := by
      simp [Complex.mul_im]
    have h2 : (((γ - 1 : ℝ) : ℂ) * (τ * conj τ)).im = 0 := by
      rw [Complex.mul_conj]
      simp
    rw [h1, h2]
    ring
  have hp3im : ((L - τ) * conj (K - τ)).im = -(s' * (α + β / 2)) * τ.im := by
    have key : ((t' : ℂ) * (K - τ)) * conj (K - τ)
        = ((L - τ) + (s' : ℂ) * τ) * conj (K - τ) := by rw [hLang'']
    have him := congrArg Complex.im key
    have hLHS : (((t' : ℂ) * (K - τ)) * conj (K - τ)).im = 0 := by
      rw [show ((t' : ℂ) * (K - τ)) * conj (K - τ)
            = (t' : ℂ) * ((K - τ) * conj (K - τ)) by ring,
        Complex.mul_conj, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero]
    rw [hLHS] at him
    have hsplit : (((L - τ) + (s' : ℂ) * τ) * conj (K - τ)).im
        = ((L - τ) * conj (K - τ)).im + s' * (τ * conj (K - τ)).im := by
      have h1 : ((L - τ) + (s' : ℂ) * τ) * conj (K - τ)
          = (L - τ) * conj (K - τ) + (s' : ℂ) * (τ * conj (K - τ)) := by ring
      rw [h1, Complex.add_im, Complex.im_ofReal_mul]
    rw [hsplit, hτK] at him
    linarith
  have hq3im : (((1/2 : ℂ)) * conj (K - 1/2)).im = -(1/2) * γ * τ.im := by
    have hc : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; ring
    have hKhalf : K - 1/2 = (K - 1) + ((1/2 : ℝ) : ℂ) := by push_cast; ring
    have hmul : (((1/2 : ℝ) : ℂ)) * (conj (K - 1) + ((1/2 : ℝ) : ℂ))
        = ((1/2 : ℝ) : ℂ) * conj (K - 1) + ((1/4 : ℝ) : ℂ) := by push_cast; ring
    rw [hKhalf, map_add, Complex.conj_ofReal, hc, hmul]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, add_zero, Complex.mul_im,
      Complex.ofReal_re, zero_mul, sub_zero, Complex.conj_im, K_sub_one_im hKrep]
    ring
  -- ## Same sign
  have hsign3 : (0 < ((L - τ) * conj (K - τ)).im ∧
        0 < (((1/2 : ℂ)) * conj (K - 1/2)).im) ∨
      (((L - τ) * conj (K - τ)).im < 0 ∧ (((1/2 : ℂ)) * conj (K - 1/2)).im < 0) := by
    have hs'α : 0 < s' * (α + β / 2) := mul_pos hs' (by linarith)
    have hγ2 : 0 < (1/2) * γ := mul_pos (by norm_num) hγ
    have hp3' : ((L - τ) * conj (K - τ)).im = -(s' * (α + β / 2)) * τ.im := hp3im
    rcases lt_or_gt_of_ne (Ne.symm hτ) with hti | hti
    · right
      rw [hp3', hq3im]
      constructor
      · have : 0 < s' * (α + β / 2) * τ.im := mul_pos hs'α hti
        linarith
      · have : 0 < (1/2) * γ * τ.im := mul_pos hγ2 hti
        linarith
    · left
      rw [hp3', hq3im]
      constructor
      · have : s' * (α + β / 2) * τ.im < 0 := mul_neg_of_pos_of_neg hs'α hti
        linarith
      · have : (1/2) * γ * τ.im < 0 := mul_neg_of_pos_of_neg hγ2 hti
        linarith
  obtain ⟨m3, hm3pos, hm3⟩ := exists_pos_real_mul_of_angle_eq_same_side
    (a := L - τ) (b := K - τ) (c := (1/2 : ℂ)) (d := K - 1/2)
    (sub_ne_zero.mpr hLneτ) (sub_ne_zero.mpr hKneτ) (by norm_num) hKhalfne h3' hsign3
  -- ## Realness of `(K-τ)conj((L-τ)(2K-1))`
  have hc2half : conj ((1/2 : ℂ)) = (1/2 : ℂ) := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.conj_ofReal (1/2)
  have hm3c : conj (L - τ) * (K - τ) = (m3 : ℂ) * (((1/2 : ℂ)) * (K - 1/2)) := by
    have h := congrArg (starRingEnd ℂ) hm3
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at h
    rw [hc2half] at h
    exact h
  have hE2eq : (K - τ) * conj ((L - τ) * (2 * K - 1))
      = ((m3 * Complex.normSq (K - 1/2) : ℝ) : ℂ) := by
    have h1 : (K - τ) * conj (L - τ) = (m3 : ℂ) * (((1/2 : ℂ)) * (K - 1/2)) := by
      rw [← hm3c]; ring
    have hconj2 : conj (2 * K - 1) = 2 * conj (K - 1/2) := by
      have e : (2 : ℂ) * K - 1 = 2 * (K - 1/2) := by ring
      rw [e, map_mul]
      have hc2 : conj (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.conj_ofReal 2
      rw [hc2]
    rw [map_mul, hconj2]
    calc (K - τ) * (conj (L - τ) * (2 * conj (K - 1/2)))
        = ((K - τ) * conj (L - τ)) * (2 * conj (K - 1/2)) := by ring
      _ = ((m3 : ℂ) * (((1/2 : ℂ)) * (K - 1/2))) * (2 * conj (K - 1/2)) := by rw [h1]
      _ = (m3 : ℂ) * ((K - 1/2) * conj (K - 1/2)) := by ring
      _ = (m3 : ℂ) * ((Complex.normSq (K - 1/2) : ℝ) : ℂ) := by rw [Complex.mul_conj]
      _ = ((m3 * Complex.normSq (K - 1/2) : ℝ) : ℂ) := by push_cast; ring
  have hE2 : ((K - τ) * conj ((L - τ) * (2 * K - 1))).im = 0 := by
    rw [hE2eq, Complex.ofReal_im]
  have hkey2 : ((K - τ) * conj ((L - τ) * (2 * K - 1))).im
      = -ρ * (-2 * (τ.re * z.im + τ.im * z.re) * r ^ 2
          + (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * r
          + ((τ.re ^ 2 + τ.im ^ 2) * z.im - (τ.re * z.im + τ.im * z.re))) := by
    rw [hKz, hLz]
    exact key_two τ z r ρ hz
  have hQ3 : -2 * (τ.re * z.im + τ.im * z.re) * r ^ 2
      + (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * r
      + ((τ.re ^ 2 + τ.im ^ 2) * z.im - (τ.re * z.im + τ.im * z.re)) = 0 := by
    have h := hkey2
    rw [hE2] at h
    have h2 : -ρ * (-2 * (τ.re * z.im + τ.im * z.re) * r ^ 2
        + (2 * τ.re * z.re * z.im + τ.im * (z.re ^ 2 - z.im ^ 2) + 2 * τ.im) * r
        + ((τ.re ^ 2 + τ.im ^ 2) * z.im - (τ.re * z.im + τ.im * z.re))) = 0 := h.symm
    exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hρ.ne')
  exact hQ3

end Submission.Obl.Root
