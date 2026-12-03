import Mathlib
import ChallengeDeps
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Capture
set_option linter.unusedVariables false

/-!
# `Submission.br3_regular_rounded_affine_bit_capture`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_regular_rounded_affine_bit_capture`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_regular_rounded_affine_bit_capture/`
belong to this obligation.
-/

theorem Submission.br3_regular_rounded_affine_bit_capture : ∀ β η e : ℝ, 0 < β → 0 < η → η ≤ 1 → 0 < e → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ, ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ l₀ : ℕ, 0 < l₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ τ → ∀ l : ℕ, l₀ ≤ l → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ, B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) → (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) → ∀ W : Finset ℕ, W ⊆ Finset.range (m*l) → (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) → ∀ (p : ℕ) (μ : ℝ), η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p+1) ≤ |μ| → |μ| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^p → ∀ (T : Finset ℤ) (s : ℤ) (J : Finset ℕ), J ⊆ Finset.range l → (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) → ∀ t : ℤ, (2 : ℝ)^(-σ*(m*l))*B.card ≤ ((B.filter (fun y => ⌊μ*y/δ⌋+t ∈ T)).card : ℝ) → ((((W.image (fun k => k+p)) ∩ Finset.range (m*l)) \ (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1))))).card : ℝ) ≤ e*(m*l) := by
  intro β η e hβ hη hη1 he
  obtain ⟨u, hu⟩ := Submission.Obl.br3_regular_rounded_affine_bit_capture.exists_mesh_exponent η
  exact Submission.Obl.br3_regular_rounded_affine_bit_capture.assemble_capture
    (Submission.Obl.br3_regular_rounded_affine_bit_capture.windowEntropyBudget_holds hη hu)
    β e hβ he
