/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/Frozen.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Elementary

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The literal quantified estimate appearing in the frozen statement. -/
def RawEstimate (s d b α : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    ∀ P : Finset Plane, P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ρ ^ (-η) * r ^ d * P.card) →
    ∀ (m : ℕ) (T : Plane → Finset Plane), 0 < m →
      (∀ x ∈ P, (T x).card = m ∧
        (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
        (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
            ρ ^ (-η) * r ^ s * (T x).card) ∧
        (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

def RawIncidenceBound (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → RawEstimate s d b α

theorem Configuration.frozen_fibers {ρ η s d : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T) :
    ∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) := by
  intro x hx
  exact ⟨h.card_eq x hx, h.line_bound x hx, h.line_sep x hx,
    h.line_nc x hx, h.incident x hx⟩

theorem rawEstimate_iff {s d b α : ℝ} :
    RawEstimate s d b α ↔ Estimate s d b α := by
  classical
  constructor
  · rintro ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρsmall P m T hm hcfg
    exact h ρ hρ hρsmall P hcfg.nonempty hcfg.point_bound hcfg.point_sep
      hcfg.point_nc m T hm hcfg.frozen_fibers
  · rintro ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρsmall P hne hb hs hn m T hm hT
    exact h ρ hρ hρsmall P m T hm (Configuration.of_frozen hne hb hs hn hT)

theorem rawIncidenceBound_iff {s d b : ℝ} :
    RawIncidenceBound s d b ↔ IncidenceBound s d b := by
  simp only [RawIncidenceBound, IncidenceBound, rawEstimate_iff]

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
