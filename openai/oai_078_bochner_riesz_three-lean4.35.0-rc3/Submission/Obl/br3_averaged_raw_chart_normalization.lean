import Mathlib
import ChallengeDeps
import Submission.Obl.br3_averaged_raw_chart_normalization.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.br3_averaged_raw_chart_normalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_averaged_raw_chart_normalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_averaged_raw_chart_normalization/`
belong to this obligation.
-/

open Submission.Obl.br3_averaged_raw_chart_normalization in
theorem Submission.br3_averaged_raw_chart_normalization : match EuclideanSpace ℝ (Fin 2) with | E => match (fun a b g h r : ℝ => ∃ (Y P : Finset (E)) (μ : E → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (E)) (u : ℝ) (i : ℤ), |u| ≤ 1 ∧ Y ⊆ P ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧ (∑ x ∈ Y, μ x) = 1 ∧ (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-h)) ∧ (∀ k ∈ K, 0 ≤ ω k ∧ |v k| ≤ 1 ∧ |v k-u| ≤ r ∧ (∀ x ∈ Q k, |x 0| ≤ 1 ∧ |x 1| ≤ 1)) ∧ (∑ k ∈ K, ω k) = 1 ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-h) * R ^ b) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-h) * R ^ g) ∧ (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-h)) ∧ (r ^ h ≤ ∑ k ∈ K, ω k * ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)) with | A => match (fun a b g h r : ℝ => ∃ (Y P : Finset (E)) (μ : E → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (E)) (u : ℝ) (i : ℤ), u ∈ Set.Icc (0 : ℝ) 1 ∧ Y ⊆ P ∧ (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧ (∑ x ∈ Y, μ x) = 1 ∧ (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 ≤ ω k ∧ v k ∈ Set.Icc (0 : ℝ) 1 ∧ v k ∈ Set.Icc (u-r) u ∧ (∀ x ∈ Q k, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)) ∧ (∑ k ∈ K, ω k) = 1 ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-5*h) * R ^ b) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) ∧ (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 < ω k → r ^ h ≤ ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)) with | M => ∀ h : ℝ, 0 < h → ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧ ∀ a b g t : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → 0 ≤ g → g ≤ 1 → 0 < t → t < D → t < 1 → A a b g θ t → M a b g h (t/16) := by
  classical
  dsimp only
  intro h hh
  obtain ⟨θ, D, hθ, hD, hscale⟩ := choose_scale_bounds h hh
  refine ⟨θ, D, hθ, hD, ?_⟩
  intro a b g t hb hba ha hg hg1 ht htD ht1 hraw
  obtain ⟨Y, P, μ, K, v, ω, Q, u, i, hu, hYP, hP, hY, hμsum, hPcap,
    hK, hωsum, hμF, hωF, hQcap, havg⟩ := hraw
  let A : RawData a b g θ t :=
    ⟨Y, P, μ, K, v, ω, Q, u, i, hu, hYP, hP, hY, hμsum, hPcap,
      hK, hωsum, hμF, hωF, hQcap, havg⟩
  exact normalize_at_scale A ht ht1 hθ hb (hba.trans ha) hg hg1
    (hscale a t (hb.trans hba) ha ht htD ht1)
