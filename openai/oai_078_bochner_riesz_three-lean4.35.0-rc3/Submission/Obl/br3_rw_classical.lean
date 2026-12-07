import Mathlib
import ChallengeDeps
import Submission.Lib.BR3Incidence

open Submission.Lib.BR3Incidence

theorem Submission.br3_rw_classical : ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ s → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-d + α) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro s d α hs hs1 hd hds hα
  have hχ : sharpExponent s d = d := by
    unfold sharpExponent
    rw [min_eq_left (by linarith : d ≤ (d + s) / 2), min_eq_right (hds.trans hs1)]
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := estimate_of_d_le_s hs1 hds hα
  refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
  intro ρ hρ hρ₀' P hP hPb hPs hPn M T hT
  have hcfg : Configuration ρ η s d M P T := {
    nonempty := hP
    point_bound := hPb
    point_sep := hPs
    point_nc := hPn
    card_lower := fun x hx => (hT x hx).1
    card_upper := fun x hx => (hT x hx).2.1
    line_bound := fun x hx => (hT x hx).2.2.1
    line_sep := fun x hx => (hT x hx).2.2.2.1
    line_nc := fun x hx => (hT x hx).2.2.2.2.1
    incident := fun x hx => (hT x hx).2.2.2.2.2 }
  simpa only [hχ] using h ρ hρ hρ₀' P M T hcfg
