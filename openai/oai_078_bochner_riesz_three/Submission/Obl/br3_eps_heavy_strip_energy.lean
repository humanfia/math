import Mathlib
import ChallengeDeps
import Submission.Obl.br3_eps_heavy_strip_energy.Main
set_option linter.unusedVariables false

/-!
# `Submission.br3_eps_heavy_strip_energy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_eps_heavy_strip_energy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_eps_heavy_strip_energy/`
belong to this obligation.
-/

theorem Submission.br3_eps_heavy_strip_energy : ∀ s d : ℝ, 0 < s → s < d → d < 1 → ∃ h D c : ℝ, 0 < h ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-h) * r ^ d * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-h) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → (∃ n₀ n₁ b : ℝ, n₀ ^ 2 + n₁ ^ 2 = 1 ∧ ρ ^ ((d-s)/100) * P.card ≤ ((P.filter (fun x => |n₀*x 0+n₁*x 1-b| ≤ ρ ^ (1/2 : ℝ))).card : ℝ)) → c * ρ ^ (-s-(d-s)/8) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro s d hs hsd hd1
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
    Submission.Obl.br3_eps_heavy_strip_energy.estimate hs hsd hd1
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P hP hbox hsep hnc m T hm hT hstrip
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcfg : Submission.Lib.BR3Incidence.Configuration ρ η s d (m : ℝ) P T := {
    nonempty := hP
    point_bound := hbox
    point_sep := hsep
    point_nc := hnc
    card_lower := fun x hx => by rw [(hT x hx).1]
    card_upper := fun x hx => by rw [(hT x hx).1]; linarith
    line_bound := fun x hx => (hT x hx).2.1
    line_sep := fun x hx => (hT x hx).2.2.1
    line_nc := fun x hx => (hT x hx).2.2.2.1
    incident := fun x hx => (hT x hx).2.2.2.2
  }
  exact hbound ρ hρ hρD P m T hcfg hm' hstrip
