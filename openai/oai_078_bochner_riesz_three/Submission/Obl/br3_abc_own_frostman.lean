import Submission.Obl.br3_abc_own_frostman.Uniformize
import Submission.Obl.br3_abc_own_frostman.Reduction

/-- Robust ABC follows from common-product regularization and the regular
multiscale analytic input, using the proved rich-row reduction. -/
theorem Submission.br3_abc_own_frostman : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) → (B.card : ℝ) ≤ δ ^ (-b-h) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((B.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) → ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B → δ ^ e * A.card * B.card ≤ (H.card : ℝ) → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + c*p.2)/δ⌋)).card : ℝ) := by
  intro a b g hb hba ha habg hg
  exact Submission.Obl.br3_abc_own_frostman.general_abc_of_regular hb.le
    (by linarith) (by linarith)
    (Submission.Obl.br3_abc_own_frostman.regularization_upgrade
      a b g hb hba ha habg hg)
