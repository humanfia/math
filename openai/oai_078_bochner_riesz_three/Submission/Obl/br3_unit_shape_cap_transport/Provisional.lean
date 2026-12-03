import Submission.Obl.br3_unit_shape_cap_transport.CapEntropy

namespace Submission.Obl.br3_unit_shape_cap_transport

open Finset Classical
open Submission.Lib.BR3Transport

/-- The normalized frozen cap hypothesis gives the preliminary rate two.
This bound is uniform in the aspect and in both alphabet sizes. -/
theorem normalized_provisional_bound {n m : ℕ} {e γ a h : ℝ}
    {p : Fin n → Fin m → ℝ} {μ : Fin n → ℝ} {ν : Fin m → ℝ}
    {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (he : 0 < e) (he1 : e < 1) (ha : 0 ≤ a)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (hframe : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → e ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      |((V i - z j) * r j).re| ≤ 1 ∧
      |((V i - z j) * r j).im| ≤ e ^ a ∧
      |((A i + c j • V i - w j) * r j).re| ≤ e ∧
      |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a + 1))
    (hcap : ∀ B F : ℝ, ∀ R Z W : ℂ,
      0 ≤ B → B ≤ F → F ≤ 1 + a → ‖R‖ = 1 →
      ∑ i ∈ univ.filter (fun i =>
        |((V i - Z) * R).re| ≤ e ^ B ∧
        |((V i - Z) * R).im| ≤ e ^ F ∧
        |((A i - W) * R).re| ≤ e ^ B ∧
        |((A i - W) * R).im| ≤ e ^ F), μ i ≤
          e ^ ((1 + γ) * B + (1 - γ) * F - h)) :
    (1 - γ) * a -
      (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) /
          Real.log (1 / e) ≤
      h + 2 + (Real.log 4 + 2 * Real.log 2) / Real.log (1 / e) := by
  have hmuprob : ∑ i, μ i = 1 := by simp_rw [hrow]; exact hprob
  have hnuprob : ∑ j, ν j = 1 := by simp_rw [hcol]; rw [sum_comm]; exact hprob
  have hroot : RootBound e γ (1 + a) μ V A h :=
    rootBound_of_cap_bounds he he1 hmuprob (by
      intro B F R Z W hB hBF hF hR
      simpa only [InRectangle, and_assoc, apertureWeight] using hcap B F R Z W hB hBF hF hR)
  have hb := provisional_transport_bound (b := fun _ => 0) (a := fun _ => a)
    (t := 1) (L := 1 + a) he he1 (by norm_num) hp hprob hrow hcol
    (fun j => ⟨le_rfl, ha, by linarith, (hframe j).1, (hframe j).2⟩)
    (by simpa only [Real.rpow_one] using hsep)
    (by simpa only [InRectangle, Real.rpow_zero, zero_add, Real.rpow_one, and_assoc] using hcompat)
    hroot
  simpa only [mul_zero, zero_add, ← sum_mul, hnuprob, one_mul, mul_one] using hb

end Submission.Obl.br3_unit_shape_cap_transport
