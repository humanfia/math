/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/Interface.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_rw_original_marginal_robust_completion.Interfaces

/-!
Readable forms of the frozen predicates. The incidence and lower-population
definitions follow the same-tree o151/x0549 Interface.lean; the accepted o152
chart and marginal predicates are imported rather than duplicated.
-/

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev UpperPopulation (ρ η d : ℝ) (P : Finset Plane) : Prop :=
  Submission.Lib.BR3Incidence.Nonconcentrated ρ d (ρ ^ (-η)) P

def LowerPopulation (ρ η d : ℝ) (P : Finset Plane) : Prop := by
  classical
  exact ∀ x ∈ P, ∀ R : ℝ, ρ ≤ R → R ≤ 1 →
    ρ ^ η * R ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ R)).card : ℝ)

def IncidenceData (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧
  (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
  UpperPopulation ρ η d P ∧ 0 < m ∧
  ∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    UpperPopulation ρ η s (T x) ∧
    ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ

def IncidenceBound (s d t : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
  ∀ ρ : ℝ, 0 < ρ → ρ < D →
  ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    IncidenceData ρ η s d P m T →
    c * ρ ^ (-t + α) * m ≤ ((P.biUnion T).card : ℝ)

abbrev Chart := Submission.Obl.br3_rw_original_marginal_robust_completion.Chart
abbrev Marginals := Submission.Obl.br3_rw_original_marginal_robust_completion.NC

def NearExtremizers (s d t : ℝ) : Prop := by
  classical
  exact ∀ ξ η D : ℝ, 0 < ξ → 0 < η → 0 < D →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧
    ∃ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      IncidenceData ρ η s d P m T ∧ LowerPopulation ρ η d P ∧
      (∀ x ∈ P, LowerPopulation ρ η s (T x)) ∧
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + ξ)) * m ∧
      (((P.biUnion T).image (fun l => ⌊l 0 / ρ⌋)).card : ℝ) ≤ ρ ^ (-s - ξ)

def HasChart (s d t γ h θ D₀ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < D₀ ∧ r < 1 ∧
    ∃ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
      (F : ℕ → Finset Plane),
      Chart t (d - t - γ / 10) (s - γ / 10) h θ r X μ B w ω F ∧
      Marginals s d θ r X μ B w ω

def Statement : Prop :=
  ∀ s d γ : ℝ, 0 < s → s < 1 → d < 2 - s → 0 < γ →
    γ < (d - s) / 2 → γ ≤ s / 2 →
    IncidenceBound s d ((d + s) / 2 - γ) →
    NearExtremizers s d ((d + s) / 2 - γ) →
    ∀ h θ D₀ : ℝ, 0 < h → 0 < θ → 0 < D₀ →
      HasChart s d ((d + s) / 2 - γ) γ h θ D₀

end Submission.Obl.br3_rw_folded_pencil_angle_preparation
