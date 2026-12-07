import Submission.Lib.RankedDilation

/-! Rank graphs and progression tests for the real sections of a full phase law. -/

namespace Submission.Lib.FullRankSections

open MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
noncomputable section

/-- Positive real sites of a colour at a fixed phase. -/
def sites (P : Law) (h : Measure Phase) (c : Bool) (p : Phase) : Set ℝ :=
  {x | 0 < x ∧ 0 < weight P h c (x, p)}

/-- The measured colour entries lie on the graph of this rank over the full base. -/
def OnGraph (P : Law) (c : Bool) (R : ℝ × Phase → ℝ) : Prop :=
  ∀ᵐ u ∂(P : Measure Entry), u.2.1 = c → u.2.2 = R u.1

/-- Progressions with independent input sites avoid a strictly intermediate rank. -/
def IndependentRule (m : Model) (c : Bool) (R : ℝ × Phase → ℝ) : Prop :=
  let μ := (expMeasure 1).prod m.haar
  ∀ᵐ z ∂μ.prod μ,
    let w := reflect z.1 z.2
    z.1.1 ∈ sites m.law m.haar c z.1.2 → z.2.1 ∈ sites m.law m.haar c z.2.2 →
      w.1 ∈ sites m.law m.haar c w.2 → R z.2 ∉ uIoo (R z.1) (R w)

/-- Countable supported rank levels and consistency of the two adjacent ties. -/
def RealTests (S : Set ℝ) (r : ℝ → ℝ) : Prop :=
  (∃ A : Set ℝ, A.Countable ∧ ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S → r x ∈ A) ∧
    ∀ᵐ z ∂(volume : Measure ℝ).prod volume, z.1 ∈ S → z.2 ∈ S → 2*z.2-z.1 ∈ S →
      (r z.1 = r z.2 ↔ r z.2 = r (2*z.2-z.1))

end
end Submission.Lib.FullRankSections
