import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

/-- The combined information and conditional-time expression in the frozen estimate. -/
noncomputable def logTransport {α β X : Type*} [Fintype α] [Fintype β] [DecidableEq X]
    (p : α → β → ℝ) (μ : α → ℝ) (ν : β → ℝ) (c : β → X) : ℝ :=
  ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
    2 * Real.log (fiberMass (p i) c (c j) / μ i))

/-- Normalizing a subprobability table changes its information by the logarithm of its mass. -/
theorem logTransport_normalize {α β X : Type*} [Fintype α] [Fintype β] [DecidableEq X]
    (p : α → β → ℝ) (μ : α → ℝ) (ν : β → ℝ) (c : β → X)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hcol : ∀ j, ν j = ∑ i, p i j) {lam : ℝ} (hlam : 0 < lam)
    (hmass : (∑ i, ∑ j, p i j) = lam) :
    lam * logTransport (fun i j => p i j / lam) (fun i => μ i / lam)
      (fun j => ν j / lam) c = logTransport p μ ν c + lam * Real.log lam := by
  classical
  have hterm (i : α) (j : β) :
      lam * ((p i j / lam) * (Real.log ((p i j / lam) / ((μ i / lam) * (ν j / lam))) +
        2 * Real.log (fiberMass (fun k => p i k / lam) c (c j) / (μ i / lam)))) =
      p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log (fiberMass (p i) c (c j) / μ i)) + p i j * Real.log lam := by
    by_cases hij : p i j = 0
    · simp [hij]
    have hpij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hij)
    have hμ : 0 < μ i := by
      rw [hrow]
      exact hpij.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j))
    have hν : 0 < ν j := by
      rw [hcol]
      exact hpij.trans_le (single_le_sum (fun k _ => hp k j) (mem_univ i))
    have hf : fiberMass (fun k => p i k / lam) c (c j) = fiberMass (p i) c (c j) / lam := by
      simp only [fiberMass, sum_div, ite_div, zero_div]
    have hratio : (p i j / lam) / ((μ i / lam) * (ν j / lam)) =
        p i j / (μ i * ν j) * lam := by field_simp
    have htime : (fiberMass (p i) c (c j) / lam) / (μ i / lam) =
        fiberMass (p i) c (c j) / μ i := by field_simp
    rw [hf, hratio, htime, Real.log_mul (div_ne_zero hij (mul_ne_zero hμ.ne' hν.ne')) hlam.ne']
    field_simp
    <;> ring
  unfold logTransport
  rw [mul_sum]
  simp_rw [mul_sum, hterm]
  simp only [sum_add_distrib, ← sum_mul, hmass]

/-- A finite menu bounds the entropy of a deterministic label even if many
zero-mass indices carry labels outside that menu. -/
theorem conditional_label_entropy_le_menu {α X : Type*} [Fintype α] [DecidableEq X]
    (p : α → ℝ) (d : α → X) (hp : ∀ i, 0 ≤ p i) (S : Finset X)
    (hS : S.Nonempty) (hsupport : ∀ i, 0 < p i → d i ∈ S) :
    -(∑ i, p i * Real.log (fiberMass p d (d i) / ∑ k, p k)) ≤
      (∑ i, p i) * Real.log (S.card : ℝ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let d' : α → X := fun i => if 0 < p i then d i else x₀
  have himage : univ.image d' ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    dsimp [d']
    split_ifs with hi
    · exact hsupport i hi
    · exact hx₀
  have hterm (i : α) : p i * Real.log (fiberMass p d' (d' i) / ∑ k, p k) =
      p i * Real.log (fiberMass p d (d i) / ∑ k, p k) := by
    by_cases hi : p i = 0
    · simp [hi]
    have hip : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
    have hf : fiberMass p d' (d' i) = fiberMass p d (d i) := by
      unfold fiberMass
      apply sum_congr rfl
      intro k _
      by_cases hk : p k = 0
      · simp [hk]
      · have hkp : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hk)
        simp [d', hip, hkp]
    rw [hf]
  have hb := conditional_label_entropy_le p d' hp
  simp_rw [hterm] at hb
  by_cases hα : IsEmpty α
  · have := hα
    simpa using hb
  have : Nonempty α := not_isEmpty_iff.mp hα
  have hcard : (0 : ℝ) < ((univ.image d').card : ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image d'))
  have hlog := Real.log_le_log hcard (Nat.cast_le.mpr (card_le_card himage))
  exact hb.trans (mul_le_mul_of_nonneg_left hlog (sum_nonneg (fun i _ => hp i)))

end Submission.Obl.br3_fixed_shape_cap_standardization
