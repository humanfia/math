import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_cone_stability.Uniform
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

/-!
Uniform stability of the Böhm–Wilking cone family.

Scalar-bounded PIC2 tensors form a compact set. Pulling one extra round tensor
back through the deformation gives strict PIC2 and Ricci pinching inequalities.
Continuity and compactness make these inequalities uniform for a small shift of
the parameter. The helper modules separate compactness, deformation identities,
and the uniform-neighborhood argument.
-/

theorem Submission.SphereFlow.PIC2.bw_cone_stability : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (stability : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop) => (fun (deform : ℝ → ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (cone : ℝ → ℝ → ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => ∀ a b p : ℝ → ℝ, Continuous a → Continuous b → Continuous p → (∀ s : ℝ, 0 < s → 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ p s ∧ p s < 1) → stability (fun s => cone (a s) (b s) (p s))) (fun α β p => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform α β S})) (fun α β R i j k l => R i j k l + β * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (α - β) * scal R / (n : ℝ)) * round i j k l)) (fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ R, R + round ∈ C s → scal R ≤ N → R + (2 : ℝ) • round ∈ C (s + η))) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn
  have h := Submission.Obl.SphereFlow__PIC2__bw_cone_stability.stability hn
  simp only [Submission.Obl.SphereFlow__PIC2__bw_cone_stability.Cone,
    Submission.Obl.SphereFlow__PIC2__bw_cone_stability.Pinch,
    Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.PIC,
    Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.IsFrame,
    Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.test,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Algebraic,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.dot_apply,
    Set.mem_ofPred_eq] at h
  exact h
