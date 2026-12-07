import Mathlib
import ChallengeDeps
import Submission.Obl.br3_eps_global_normalization.Sampling.Sparse
set_option linter.unusedVariables false

/-!
# Global normalization of a finite Frostman system

The sampler selects the global fiber union once, controls every fiber and
rectangle trace, and trims to a common positive fiber size. A second sample
normalizes the points. The finite endpoint reduction replaces arbitrary ball
constraints by polynomially many rectangle constraints.

The sampling proof is adapted from this tree's o005, session x0114,
`x0114-sampling_lib` at commit 537c091. Accepted grid and small-power lemmas
are imported from o030. The final wrapper puts the outputs in the frozen
order and cancels the factor `ρ ^ (-β)` in the union estimate.
-/

theorem Submission.br3_eps_global_normalization : ∀ s d κ β : ℝ, 0 < s → s ≤ 2 → 0 < d → d ≤ 2 → 0 < κ → 0 < β → ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card)) → ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (V : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), Q.Nonempty ∧ Q ⊆ P ∧ 0 < n ∧ (Q.card : ℝ) ≤ ρ ^ (-d-κ) ∧ (n : ℝ) ≤ ρ ^ (-s-κ) ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-κ) * r ^ d * Q.card) ∧ (∀ x ∈ Q, V x ⊆ T x ∧ (V x).card = n ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((V x).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-κ) * r ^ s * (V x).card)) ∧ ρ ^ β * ((Q.biUnion V).card : ℝ) * m ≤ ((P.biUnion T).card : ℝ) * n := by
  intro s d κ β hs hs2 hd hd2 hκ hβ
  obtain ⟨η, D, hη, hD, hsample⟩ :=
    Submission.Obl.br3_eps_global_normalization.Sampling.sparse_normalization
      s d κ β hs hs2 hd hd2 hκ hβ
  refine ⟨η, D, hη, hD, ?_⟩
  intro ρ hρ hρD P hP hPb hPs hPn m T hm hT
  obtain ⟨Q, V, n, hQP, hQ, hn, hV, hQsize, hnsize, hQnc, hVnc, hratio⟩ :=
    hsample ρ hρ hρD P hP hPb hPs hPn m T hm hT
  refine ⟨Q, n, V, hQ, hQP, hn, hQsize, hnsize, hQnc, ?_, ?_⟩
  · intro x hx
    exact ⟨(hV x hx).1, (hV x hx).2, hVnc x hx⟩
  · have hscaled := mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hρ.le β)
    simpa only [← mul_assoc, ← Real.rpow_add hρ, add_neg_cancel,
      Real.rpow_zero, one_mul] using hscaled
