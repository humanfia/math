import Mathlib
import ChallengeDeps
import Submission.Obl.br3_weighted_projection_of_ren_wang.Separation
import Submission.Obl.br3_weighted_projection_of_ren_wang.UniformGraph
set_option linter.unusedVariables false

/-!
# `Submission.br3_weighted_projection_of_ren_wang`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_weighted_projection_of_ren_wang`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_weighted_projection_of_ren_wang/`
belong to this obligation.
-/

theorem Submission.br3_weighted_projection_of_ren_wang : (∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ)) → ∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ) := by
  classical
  intro hRW d s α hd hd2 hs hs1 hα
  obtain ⟨ε, ρ₂, hε, hρ₂, huniform⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.uniform_graph_projection hRW d s α hd hd2 hs hs1 hα
  obtain ⟨η, ρ₃, hη, hρ₃, hregularize⟩ :=
    Submission.Obl.br3_weighted_projection_of_ren_wang.weighted_graph_separation d s ε hd hd2 hs hs1 hε
  refine ⟨η, min ρ₂ ρ₃, hη, lt_min hρ₂ hρ₃, ?_⟩
  intro ρ hρ hρsmall X μ B ν a G M hX hμ hB hν hpoint hslopes hmass hcover
  obtain ⟨P, C, hPX, hCB, hP, hC, hPsep, hCsep, hPnc, hCnc, hedges⟩ :=
    hregularize ρ hρ (hρsmall.trans_le (min_le_right _ _)) X μ B ν a G
      hX hμ hB hν hpoint hslopes hmass
  apply huniform ρ hρ (hρsmall.trans_le (min_le_left _ _)) P C a G M hP hC
    (fun x hx => (hX x (hPX hx)).2) (fun b hb => (hB b (hCB hb)).2)
    hPsep hCsep hPnc hCnc hedges
  intro b hb
  obtain ⟨S, hSM, hS⟩ := hcover b (hCB hb)
  exact ⟨S, hSM, fun x hx hxb => hS x (hPX hx) hxb⟩
