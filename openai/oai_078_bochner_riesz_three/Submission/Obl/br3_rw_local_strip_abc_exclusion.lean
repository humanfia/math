import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Construction
import Submission.Obl.br3_rw_local_strip_abc_exclusion.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_local_strip_abc_exclusion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_local_strip_abc_exclusion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_local_strip_abc_exclusion/`
belong to this obligation.
-/

open Submission.Obl.br3_rw_local_strip_abc_exclusion in
theorem Submission.br3_rw_local_strip_abc_exclusion : (fun M : ℝ → ℝ → ℝ → ℝ → ℝ → Prop => (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)) → ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ h D : ℝ, 0 < h ∧ 0 < D ∧ ∀ r : ℝ, 0 < r → r < D → r < 1 → ¬ M a b g h r) (fun a b g h r : ℝ => ∃ (Y P : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (u : ℝ) (i : ℤ), u ∈ Set.Icc (0 : ℝ) 1 ∧ Y ⊆ P ∧ (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧ (∑ x ∈ Y, μ x) = 1 ∧ (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 ≤ ω k ∧ v k ∈ Set.Icc (0 : ℝ) 1 ∧ v k ∈ Set.Icc (u-r) u ∧ (∀ x ∈ Q k, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)) ∧ (∑ k ∈ K, ω k) = 1 ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-5*h) * R ^ b) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) ∧ (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 < ω k → r ^ h ≤ ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)) := by
  intro hW a b g hb hba ha hg hg1
  obtain ⟨h, D, hh, hD, hnot⟩ :=
    not_localABCInstance hW hb hba ha hg hg1 (c := 100) (by norm_num)
  refine ⟨h, D, hh, hD, ?_⟩
  intro r hr hrD hr1 hmodel
  exact hnot r hr hrD (construct_instance hb.le (hba.trans ha.le)
    (by linarith) hg1 hh hr hr1 hmodel)
