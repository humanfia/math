import Mathlib
import ChallengeDeps
import Submission.Obl.Root.Setup
import Submission.Obl.Root.Transfer

/-!
# Normalised configuration: barycentric representation and non-degeneracy

Basic facts about a configuration `1, 1/2, τ, K, L` with `K` strictly inside the triangle
`(1, 1/2, τ)` and `L` strictly inside `(1, τ/2, τ)`, where `τ.im ≠ 0`.
-/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate

/-- The angle `∠ a b c` in `ℂ`, as an unoriented angle. -/
noncomputable def angle3 (a b c : ℂ) : ℝ := InnerProductGeometry.angle (a - b) (c - b)

section Setup

variable {τ K L : ℂ} {α β γ α' β' γ' : ℝ}

/-- Barycentric form of `K` in the normalised coordinates. -/
lemma K_rep (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) :
    K = ((α + β / 2 : ℝ) : ℂ) + (γ : ℂ) * τ := by
  rw [hKrep]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Barycentric form of `L` in the normalised coordinates. -/
lemma L_rep (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) :
    L = ((α' : ℝ) : ℂ) + (((β' / 2 + γ') : ℝ) : ℂ) * τ := by
  rw [hLrep]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The imaginary part of `K`. -/
lemma K_im (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) :
    K.im = γ * τ.im := by
  rw [K_rep hKrep]
  simp [Complex.mul_im]

/-- The real part of `K`. -/
lemma K_re (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) :
    K.re = (α + β / 2) + γ * τ.re := by
  rw [K_rep hKrep]
  simp [Complex.mul_re]

/-- The imaginary part of `L`. -/
lemma L_im (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) :
    L.im = (β' / 2 + γ') * τ.im := by
  rw [L_rep hLrep]
  simp [Complex.mul_im]

/-- The real part of `L`. -/
lemma L_re (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) :
    L.re = α' + (β' / 2 + γ') * τ.re := by
  rw [L_rep hLrep]
  simp [Complex.mul_re]

/-- The imaginary part of `K - 1`. -/
lemma K_sub_one_im (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) :
    (K - 1).im = γ * τ.im := by
  rw [Complex.sub_im, K_im hKrep, Complex.one_im]; ring

/-- The imaginary part of `L - 1`. -/
lemma L_sub_one_im (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) :
    (L - 1).im = (β' / 2 + γ') * τ.im := by
  rw [Complex.sub_im, L_im hLrep, Complex.one_im]; ring

/-- The imaginary part of `L - τ`. -/
lemma L_sub_tau_im (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ)
    (hsum' : α' + β' + γ' = 1) :
    (L - τ).im = -(α' + β' / 2) * τ.im := by
  rw [Complex.sub_im, L_im hLrep]
  have hcoef : β' / 2 + γ' - 1 = -(α' + β' / 2) := by linarith
  linear_combination (τ.im) * hcoef

/-- The imaginary part of `K - τ`. -/
lemma K_sub_tau_im (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ)
    (hsum : α + β + γ = 1) :
    (K - τ).im = -(α + β) * τ.im := by
  rw [Complex.sub_im, K_im hKrep]
  have hcoef : γ - 1 = -(α + β) := by linarith
  linear_combination (τ.im) * hcoef

end Setup

section Nondegeneracy

variable {τ K L : ℂ} {α β γ α' β' γ' : ℝ}

lemma tau_ne_zero (hτ : τ.im ≠ 0) : τ ≠ 0 := by
  intro h; rw [h] at hτ; simp at hτ

/-- `τ` is not zero, from the barycentric data for `K`. -/
lemma K_ne_one (hτ : τ.im ≠ 0) (hγ : 0 < γ)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) : K ≠ 1 := by
  intro h
  have him : K.im = 0 := by rw [h]; simp
  rw [K_im hKrep] at him
  exact (mul_ne_zero hγ.ne' hτ) him

/-- `L ≠ 1`. -/
lemma L_ne_one (hτ : τ.im ≠ 0) (hβ' : 0 < β') (hγ' : 0 < γ')
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) : L ≠ 1 := by
  intro h
  have him : (L - 1).im = 0 := by rw [h]; simp
  rw [L_sub_one_im hLrep] at him
  exact (mul_ne_zero (by linarith) hτ) him

/-- `L ≠ τ`. -/
lemma L_ne_tau (hτ : τ.im ≠ 0) (hα' : 0 < α') (hβ' : 0 < β')
    (hsum' : α' + β' + γ' = 1)
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) : L ≠ τ := by
  intro h
  have him : (L - τ).im = 0 := by rw [h]; simp
  rw [L_sub_tau_im hLrep hsum'] at him
  have hcoef : -(α' + β' / 2) ≠ 0 := by nlinarith
  exact (mul_ne_zero hcoef hτ) him

/-- `K ≠ τ`. -/
lemma K_ne_tau (hτ : τ.im ≠ 0) (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β + γ = 1)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) : K ≠ τ := by
  intro h
  have him : (K - τ).im = 0 := by rw [h]; simp
  rw [K_sub_tau_im hKrep hsum] at him
  have hcoef : -(α + β) ≠ 0 := by nlinarith
  exact (mul_ne_zero hcoef hτ) him

/-- `K ≠ 1/2`. -/
lemma K_ne_half (hτ : τ.im ≠ 0) (hγ : 0 < γ)
    (hKrep : K = α • (1:ℂ) + β • (1/2:ℂ) + γ • τ) : K - 1/2 ≠ 0 := by
  intro h
  have him : (K - 1/2).im = 0 := by rw [h]; simp
  have hval : (K - 1/2).im = γ * τ.im := by
    have e : K - 1/2 = (K - 1) + ((1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.add_im, K_sub_one_im hKrep]
    simp
  rw [hval] at him
  exact (mul_ne_zero hγ.ne' hτ) him

/-- `L ≠ τ/2`. -/
lemma L_ne_half (hτ : τ.im ≠ 0) (hα' : 0 < α') (hβ' : 0 < β') (hγ' : 0 < γ')
    (hsum' : α' + β' + γ' = 1)
    (hLrep : L = α' • (1:ℂ) + β' • (τ/2) + γ' • τ) : L - τ/2 ≠ 0 := by
  intro h
  have h2 : 2 * L = τ := by linear_combination 2 * h
  have him : (2 * L).im = τ.im := by rw [h2]
  have hre : (2 * L).re = τ.re := by rw [h2]
  have him2 : 2 * L.im = τ.im := by simpa [Complex.mul_re, Complex.mul_im] using him
  have hre2 : 2 * L.re = τ.re := by simpa [Complex.mul_re, Complex.mul_im] using hre
  rw [L_im hLrep] at him2
  rw [L_re hLrep] at hre2
  have hcoef : β' / 2 + γ' = 1/2 := by
    have hb : (β' + 2 * γ' - 1) * τ.im = 0 := by linarith
    have h0 : β' + 2 * γ' - 1 = 0 := (mul_eq_zero.mp hb).resolve_right hτ
    linarith
  rw [hcoef] at hre2
  linarith

end Nondegeneracy

end Submission.Obl.Root
