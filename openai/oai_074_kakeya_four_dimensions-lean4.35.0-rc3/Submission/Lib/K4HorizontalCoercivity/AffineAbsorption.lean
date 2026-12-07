import Submission.Lib.K4HorizontalCoercivity.LocalHorizontal

/-!
Adapted from: here:o107

Absorption of an arbitrarily large affine approximation error.
Only finiteness of the error is needed, not a fixed power bound on it.
-/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open scoped ContDiff

/-- Close the affine approximation argument when the jet error has a small
multiple of the current Taylor remainder. No quantitative upper bound on that
remainder is assumed. -/
theorem horizontal_affine_absorption
    (U : Set HorizontalBase) (hU : IsOpen U) (hc : Convex ℝ U)
    (f : HorizontalBase → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (x : HorizontalBase) (hx : x ∈ U)
    (K A Δ ρ R : ℝ) (hK : 1 ≤ K) (hA : 0 ≤ A) (hΔ : 0 ≤ Δ)
    (hρ : 0 ≤ ρ) (_hR : 0 ≤ R)
    (hcoords : ∀ q ∈ U, |q 0| ≤ K ∧ |q 1| ≤ K)
    (hradius : ∀ y ∈ U, ‖y - x‖ ≤ R)
    (hfinite : BddAbove ((fun y => |f y - f x - fderiv ℝ f x (y - x)|) '' U))
    (hjets : ∀ M : ℝ, 0 ≤ M →
      (∀ y ∈ U, |f y - f x - fderiv ℝ f x (y - x)| ≤ M) →
      ∀ q ∈ U, HorizontalJetBounds f q (A * (Δ + M * ρ)))
    (hsmall : (72 * K ^ 2 * A * R ^ 2) * ρ ≤ 1 / 2) :
    ∀ y ∈ U, |f y - f x - fderiv ℝ f x (y - x)| ≤
      2 * (72 * K ^ 2 * A * R ^ 2) * Δ := by
  let e : HorizontalBase → ℝ := fun y => |f y - f x - fderiv ℝ f x (y - x)|
  let M : ℝ := sSup (e '' U)
  let Q : ℝ := 72 * K ^ 2 * A * R ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hx0 : e x = 0 := by simp [e]
  have hne : (e '' U).Nonempty := ⟨e x, Set.mem_image_of_mem e hx⟩
  have hM : 0 ≤ M := by
    change 0 ≤ sSup (e '' U)
    rw [← hx0]
    exact le_csSup hfinite (Set.mem_image_of_mem e hx)
  have hfit : ∀ y ∈ U, e y ≤ M := by
    intro y hy
    exact le_csSup hfinite (Set.mem_image_of_mem e hy)
  have hE : 0 ≤ A * (Δ + M * ρ) := by positivity
  have hpoint (y : HorizontalBase) (hy : y ∈ U) :
      e y ≤ Q * Δ + (Q * ρ) * M := by
    have ht := horizontal_affine_approximation U hU hc f hf K (A * (Δ + M * ρ))
      hK hE hcoords (hjets M hM hfit) x y hx hy
    have hs : ‖y - x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hradius y hy) 2
    calc
      e y ≤ 72 * K ^ 2 * (A * (Δ + M * ρ)) * ‖y - x‖ ^ 2 := ht
      _ ≤ 72 * K ^ 2 * (A * (Δ + M * ρ)) * R ^ 2 := by gcongr
      _ = Q * Δ + (Q * ρ) * M := by dsimp [Q]; ring
  have hself : M ≤ Q * Δ + (Q * ρ) * M := by
    apply csSup_le hne
    rintro _ ⟨y, hy, rfl⟩
    exact hpoint y hy
  have hhalf : (Q * ρ) * M ≤ (1 / 2) * M :=
    mul_le_mul_of_nonneg_right hsmall hM
  have hfinal : M ≤ 2 * Q * Δ := by linarith
  intro y hy
  exact (hfit y hy).trans hfinal

end

end Submission.Lib.K4HorizontalCoercivity
