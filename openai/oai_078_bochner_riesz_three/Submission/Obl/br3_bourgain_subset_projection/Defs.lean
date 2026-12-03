import Mathlib

/-!
# Definitions for the planar reduction of o020

`proj θ x = x 1 - θ * x 0` is the slope projection of the frozen statement.
`UWCEStatement` is the balanced Cartesian projection theorem proved in LOT tree
`wang_zahl_kakeya_dimH` (obligation o223, `SP.uniform_weak_coordinate_expansion`), with its
definitions unfolded and its relation given as a finite set of pairs.  The planar reduction
(`Reduction.lean`) proves o020's frozen statement from it.
-/

namespace Submission.Obl.br3_bourgain_subset_projection

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The slope projection of the frozen statement. -/
def proj (θ : ℝ) (x : E2) : ℝ := x 1 - θ * x 0

/-- The balanced Cartesian projection theorem (o223's
`SP.uniform_weak_coordinate_expansion`), in Mathlib vocabulary. -/
def UWCEStatement : Prop :=
  ∀ ε bA β : ℝ, 0 < ε → 0 < bA → 0 < β → ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ σ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → bA ≤ σ → β ≤ τ → 0 ≤ α → α ≤ 1 - ε →
      1 ≤ C → C ≤ δ ^ (-η) →
      ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
        (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
        (∀ x r : ℝ, δ ≤ r →
          ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ σ * A.card) →
        (∀ x r : ℝ, δ ≤ r →
          ((B.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ σ * B.card) →
        (∀ x r : ℝ, δ ≤ r →
          ((S.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ τ * S.card) →
        (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
        (A.card : ℝ) ≤ δ ^ (-α - η) → (B.card : ℝ) ≤ δ ^ (-α - η) →
        δ ^ (η - α) ≤ (A.card : ℝ) → δ ^ (η - α) ≤ (B.card : ℝ) →
        ∃ t ∈ S, ∀ G : Finset (ℝ × ℝ), G ⊆ A ×ˢ B →
          δ ^ η * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ) →
          ∀ (m : ℕ) (c : Fin m → ℝ), (∀ p ∈ G, ∃ j, dist (p.1 + t * p.2) (c j) ≤ δ) →
            δ ^ (-η) * (A.card : ℝ) ≤ (m : ℝ)

lemma dist_eq_sqrt (x y : E2) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma dist_le_abs_add_abs (x y : E2) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [dist_eq_sqrt]
  have h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ (|x 0 - y 0| + |x 1 - y 1|) ^ 2 := by
    nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), sq_abs (x 0 - y 0),
      sq_abs (x 1 - y 1)]
  calc Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
      ≤ Real.sqrt ((|x 0 - y 0| + |x 1 - y 1|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |x 0 - y 0| + |x 1 - y 1| := Real.sqrt_sq (by positivity)

lemma proj_sub (θ : ℝ) (x y : E2) : proj θ x - proj θ y = (x 1 - y 1) - θ * (x 0 - y 0) := by
  simp only [proj]; ring

end Submission.Obl.br3_bourgain_subset_projection
