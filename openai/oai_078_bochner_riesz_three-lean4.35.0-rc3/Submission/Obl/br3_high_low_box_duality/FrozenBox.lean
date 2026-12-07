import Submission.Obl.br3_high_low_box_duality.BoxDuality

namespace Submission.Obl.br3_high_low_box_duality

theorem frozen_box_duality :
    ∀ χ : ℝ → ℝ, Continuous χ → (∀ t : ℝ, 0 ≤ χ t) →
    (∀ t : ℝ, |t| ≤ 2 → χ t = 1) → (∀ t : ℝ, 3 ≤ |t| → χ t = 0) →
    ∀ ρ K : ℝ, 0 < ρ → 4 ≤ K → K * ρ ≤ 1 →
    ∀ P L : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
    (∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
    ∀ H : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ,
    (∀ (l : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ),
      H l y = (Set.Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ : ℝ => (1 : ℝ))
        (y.2 - l 0 * y.1 - l 1) - (2 * ρ / (K * ρ - ρ / 2)) *
        (Set.Icc (-(K * ρ - ρ / 2)) (K * ρ - ρ / 2)).indicator (fun _ : ℝ => (1 : ℝ))
          (y.2 - l 0 * y.1 - l 1)) →
    (max ((P.sum (fun x => ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).card : ℝ))) -
      (4 / K) * (P.sum (fun x => ((L.filter (fun l =>
        |x 1 - l 0 * x 0 - l 1| ≤ K * ρ)).card : ℝ)))) 0) ^ 2 ≤
    (4 / ρ ^ 2) * (P.card : ℝ) *
      (∫ y : ℝ × ℝ, χ y.1 * (L.sum (fun l => H l y)) ^ 2) := by
  intro χ hχ hχnonneg hχone hχzero ρ K hρ hK hKρ P L hPb hP hL H hH
  have hHeq : H = tube (2 * ρ) (K * ρ - ρ / 2) := by
    funext l y
    exact hH l y
  rw [hHeq]
  exact box_duality χ hχ hχnonneg hχone hχzero hρ hK hKρ P L hPb hP hL

end Submission.Obl.br3_high_low_box_duality
