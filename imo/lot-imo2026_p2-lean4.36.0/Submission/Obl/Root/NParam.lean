import Submission.Obl.Root.NSetup
import Submission.Obl.Root.Args

/-!
# The parameterisation `K = 1 - r z̄`, `L = τ(1 - ρ z)`

From the first angle equality `∠ K 1 0 = ∠ 0 τ L` and the barycentric data we obtain
`r > 0`, `|z| = 1`, `ρ > 0` with `K = 1 - r z̄` and `L = τ(1 - ρ z)`, and `τ.re z.im + τ.im z.re ≠ 0`.
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

set_option maxHeartbeats 1600000

lemma param (τ K L : ℂ) (hτ : τ.im ≠ 0)
    (α β γ α' β' γ' : ℝ) (hγ : 0 < γ) (hα' : 0 < α') (hβ' : 0 < β')
    (hsum' : α' + β' + γ' = 1)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ)
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ)
    (h1 : angle3 K 1 0 = angle3 0 τ L) :
    ∃ (r ρ : ℝ) (z : ℂ), 0 < r ∧ 0 < ρ ∧ z.re ^ 2 + z.im ^ 2 = 1 ∧
      K = 1 - (r : ℂ) * conj z ∧ L = τ * (1 - (ρ : ℂ) * z) ∧
      τ.re * z.im + τ.im * z.re ≠ 0 := by
  have hτne : τ ≠ 0 := tau_ne_zero hτ
  have hKne1 : K ≠ 1 := K_ne_one hτ hγ hKrep
  have hLneτ : L ≠ τ := L_ne_tau hτ hα' hβ' hsum' hLrep
  -- ## The parameterisation `K = 1 - r z̄`
  set r : ℝ := ‖K - 1‖ with hrdef
  have hr : 0 < r := by
    rw [hrdef]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hKne1)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set z : ℂ := -(conj (K - 1)) / (r : ℂ) with hzdef
  have hznorm : ‖z‖ = 1 := by
    have hz1 : ‖z‖ = ‖conj (K - 1)‖ / ‖(r : ℂ)‖ := by
      rw [hzdef, norm_div, norm_neg]
    rw [hz1, Complex.norm_conj]
    have h2 : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [h2, hrdef]
    exact div_self hr.ne'
  have hz_ne : z ≠ 0 := by
    intro h
    have := hznorm
    rw [h] at this
    simp at this
  have hzz : z * conj z = 1 := by
    have h := Complex.mul_conj z
    rw [h, Complex.normSq_eq_norm_sq, hznorm]
    norm_num
  have hzunit : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg Complex.re hzz
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at h
    nlinarith
  have hrz : (r : ℂ) * z = -conj (K - 1) := by
    rw [hzdef]
    field_simp
  have hrz2 : (r : ℂ) * conj z = -(K - 1) := by
    have h := congrArg (starRingEnd ℂ) hrz
    rw [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal] at h
    exact h
  have hKz : K = 1 - (r : ℂ) * conj z := by
    rw [hrz2]; ring
  have hcz : conj (K - 1) = -(r : ℂ) * z := by
    have h := congrArg (starRingEnd ℂ) hrz2
    rw [map_mul, map_neg, Complex.conj_conj, Complex.conj_ofReal] at h
    linear_combination h
  have hKim_z : K.im = r * z.im := by
    rw [hKz]; simp [Complex.mul_im]
  have hSpos : 0 < τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.normSq_pos.mpr hτne
    rw [Complex.normSq_apply] at h
    nlinarith
  have hrzim : r * z.im = γ * τ.im := by
    rw [← hKim_z, K_im hKrep]
  -- ## Step 1: the directed form of the first angle equality
  have haeq : τ * conj K - τ = -(r : ℂ) * τ * z := by
    have e : τ * conj K - τ = τ * conj (K - 1) := by
      rw [map_sub, map_one]; ring
    rw [e, hcz]; ring
  have hane : τ * conj K - τ ≠ 0 := by
    rw [haeq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hrne) hτne) hz_ne
  have hbne : (-τ : ℂ) ≠ 0 := neg_ne_zero.mpr hτne
  have hang1 : InnerProductGeometry.angle (τ * conj K - τ) (-τ)
      = InnerProductGeometry.angle (L - τ) (-τ) := by
    have h1' : InnerProductGeometry.angle (K - 1) (-1)
        = InnerProductGeometry.angle (-τ) (L - τ) := by
      simpa [angle3] using h1
    have harg1 : τ * conj K - τ = τ * conj (K - 1) := by
      rw [map_sub, map_one]; ring
    have harg2 : (-τ : ℂ) = τ * (-1 : ℂ) := by ring
    have hstep : InnerProductGeometry.angle (τ * conj K - τ) (-τ)
        = InnerProductGeometry.angle (conj (K - 1)) (conj (-1 : ℂ)) := by
      rw [harg1, harg2]
      have h := Complex.angle_mul_left hτne (conj (K - 1)) (conj (-1 : ℂ))
      simpa using h
    calc InnerProductGeometry.angle (τ * conj K - τ) (-τ)
        = InnerProductGeometry.angle (conj (K - 1)) (conj (-1 : ℂ)) := hstep
      _ = InnerProductGeometry.angle (K - 1) (-1) := angle_conj_conj _ _
      _ = InnerProductGeometry.angle (-τ) (L - τ) := h1'
      _ = InnerProductGeometry.angle (L - τ) (-τ) := InnerProductGeometry.angle_comm _ _
  have haim : ((τ * conj K - τ) * conj (-τ)).im = r * (τ.re ^ 2 + τ.im ^ 2) * z.im := by
    rw [haeq]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hcim : ((L - τ) * conj (-τ)).im = α' * τ.im := by
    rw [L_rep hLrep]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hsign1 : (0 < ((τ * conj K - τ) * conj (-τ)).im ∧
        0 < ((L - τ) * conj (-τ)).im) ∨
      (((τ * conj K - τ) * conj (-τ)).im < 0 ∧ ((L - τ) * conj (-τ)).im < 0) := by
    have hzi : z.im = γ * τ.im / r := by
      have h := hrzim
      field_simp
      linarith
    have hrr : r ≠ 0 := hr.ne'
    have hrw : r * (τ.re ^ 2 + τ.im ^ 2) * (γ * τ.im / r)
        = (τ.re ^ 2 + τ.im ^ 2) * γ * τ.im := by
      field_simp
    rcases lt_or_gt_of_ne (Ne.symm hτ) with hti | hti
    · left
      rw [haim, hcim, hzi, hrw]
      constructor
      · have hpos : 0 < (τ.re ^ 2 + τ.im ^ 2) * γ * τ.im :=
          mul_pos (mul_pos hSpos hγ) hti
        linarith
      · have hpos : 0 < α' * τ.im := mul_pos hα' hti
        linarith
    · right
      rw [haim, hcim, hzi, hrw]
      constructor
      · have hneg : (τ.re ^ 2 + τ.im ^ 2) * γ * τ.im < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hSpos hγ) hti
        linarith
      · have hneg : α' * τ.im < 0 := mul_neg_of_pos_of_neg hα' hti
        linarith
  obtain ⟨m, hmpos, hm⟩ := exists_pos_real_mul_of_angle_eq_same_side
    (a := τ * conj K - τ) (b := -τ) (c := L - τ) (d := -τ)
    hane hbne (sub_ne_zero.mpr hLneτ) hbne hang1 hsign1
  have hmc : τ * conj K - τ = (m : ℂ) * (L - τ) := by
    have hxne : conj (-τ) ≠ 0 := by simp [hτne]
    have h' : (τ * conj K - τ) * conj (-τ) = ((m : ℂ) * (L - τ)) * conj (-τ) := by
      rw [hm]; ring
    exact mul_right_cancel₀ hxne h'
  set ρ : ℝ := r / m with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]; exact div_pos hr hmpos
  have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hLzτ : L - τ = -(ρ : ℂ) * τ * z := by
    have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
    have h2 : (r : ℂ) / (m : ℂ) = ((ρ : ℝ) : ℂ) := by
      rw [hρdef]; push_cast; ring
    have key : (m : ℂ) * (L - τ) = -(r : ℂ) * τ * z := by
      rw [← hmc, haeq]
    have h3 : L - τ = (-(r : ℂ) * τ * z) / (m : ℂ) := by
      rw [← key]; field_simp
    rw [h3, show (-(r : ℂ) * τ * z) / (m : ℂ) = -((r : ℂ) / (m : ℂ)) * τ * z by ring, h2]
  have hLz : L = τ * (1 - (ρ : ℂ) * z) := by
    linear_combination hLzτ
  -- ## `A₁ ≠ 0`
  have hA1 : τ.re * z.im + τ.im * z.re ≠ 0 := by
    have h1 : (L - τ).im = -ρ * (τ.re * z.im + τ.im * z.re) := by
      rw [hLzτ]; simp [Complex.mul_im]; ring
    have h2 : (L - τ).im = -(α' + β' / 2) * τ.im := L_sub_tau_im hLrep hsum'
    have h3 : ρ * (τ.re * z.im + τ.im * z.re) = (α' + β' / 2) * τ.im := by linarith
    intro hzero
    rw [hzero, mul_zero] at h3
    exact (mul_ne_zero (by linarith) hτ) h3.symm
  exact ⟨r, ρ, z, hr, hρ, hzunit, hKz, hLz, hA1⟩

end Submission.Obl.Root
