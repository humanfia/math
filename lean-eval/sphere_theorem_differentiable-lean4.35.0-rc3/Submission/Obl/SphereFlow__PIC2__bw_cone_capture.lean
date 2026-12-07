import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_cone_capture.Capture
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_cone_capture`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__bw_cone_capture`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__bw_cone_capture/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC2.bw_cone_capture : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (deform : ℝ → ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cone : ℝ → ℝ → ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => ∀ μ B : ℝ, 0 < μ → ∃ ε : ℝ, 0 < ε ∧ ∀ α β p : ℝ, 0 ≤ α → α ≤ ε → 0 ≤ β → β ≤ ε → 0 ≤ p → p ≤ ε → ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), pic (R - μ • round) → (∀ v : Fin n → ℝ, μ * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric R i j * v i * v j) → scal R ≤ B → R ∈ cone α β p) (fun α β p => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform α β S})) (fun α β R i j k l => R i j k l + β * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (α - β) * scal R / (n : ℝ)) * round i j k l)) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn
  have h := Submission.Obl.SphereFlow__PIC2__bw_cone_capture.capture n hn
  simp only [Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.PIC,
    Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.IsFrame,
    Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.test,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Algebraic,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.dot_apply,
    Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds.qf] at h
  unfold Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.deformation
    Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.kn
    Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.kulkarni
    Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse.ric
    Submission.Obl.SphereFlow__PIC2__shifted_cone_step.scal
    Submission.Obl.SphereFlow__PIC2__shifted_cone_step.round at h
  exact h
