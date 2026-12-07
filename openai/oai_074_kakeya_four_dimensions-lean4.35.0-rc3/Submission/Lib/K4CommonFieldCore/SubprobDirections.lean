/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/SubprobDirections.lean. -/
import Submission.Lib.K4CommonFieldCore.TwoDirections

namespace Submission.Lib.K4CommonFieldCore

open Finset
open Submission.Lib.K4ScalarActualSwitching
open scoped Classical

/-- The finite active palette need only have total weight at most one.
Its weights stay the original ones; the unused mass is carried by an
incompatible dummy direction and cannot appear in the selected pair. -/
theorem two_direction_witnesses_subprob {Q V : Type*} [Fintype Q] [Fintype V]
    (p : Q → ℝ) (π : V → ℝ) (R : Q → V → Prop) (sep : V → V → Prop)
    (hp : ∀ q, 0 ≤ p q) (hp1 : ∑ q, p q = 1)
    (hπ : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v ≤ 1)
    {a B : ℝ} (ha : 0 ≤ a) (hB0 : 0 ≤ B) (hB : B < a ^ 2)
    (hdensity : a ≤ gridMean p (fun q => gridMean π (fun v => if R q v then 1 else 0)))
    (hnear : ∀ v, gridMean π (fun u => if sep v u then 0 else 1) ≤ B) :
    ∃ v₁ v₂, sep v₁ v₂ ∧ a ^ 2 - B ≤
      gridMean p (fun q => if R q v₁ ∧ R q v₂ then 1 else 0) := by
  classical
  let π' : Option V → ℝ := fun v => v.elim (1 - ∑ u, π u) π
  let R' : Q → Option V → Prop := fun q v => v.elim False (R q)
  let sep' : Option V → Option V → Prop := fun v u =>
    match v, u with
    | some v, some u => sep v u
    | _, _ => True
  have hπ' : ∀ v, 0 ≤ π' v := by
    intro v
    cases v with
    | none => exact sub_nonneg.mpr hπ1
    | some v => exact hπ v
  have hπ'1 : ∑ v, π' v = 1 := by
    simp only [Fintype.sum_option, π', Option.elim_none, Option.elim_some]
    ring
  have hdensity' : a ≤ gridMean p (fun q => gridMean π' (fun v => if R' q v then 1 else 0)) := by
    convert hdensity using 1
    simp only [gridMean, Fintype.sum_option, π', R', Option.elim_none, Option.elim_some]
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    simp
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : R q v <;> simp [h]
  have hnear' : ∀ v, gridMean π' (fun u => if sep' v u then 0 else 1) ≤ B := by
    intro v
    cases v with
    | none => simpa [gridMean, sep'] using hB0
    | some v => simpa [gridMean, Fintype.sum_option, π', sep'] using hnear v
  obtain ⟨v, u, hsep, hcommon⟩ := two_direction_witnesses p π' R' sep'
    hp hp1 hπ' hπ'1 ha hB hdensity' hnear'
  cases v with
  | none =>
    have hz : a^2-B ≤ 0 := by simpa [gridMean, R'] using hcommon
    linarith
  | some v =>
    cases u with
    | none =>
      have hz : a^2-B ≤ 0 := by simpa [gridMean, R'] using hcommon
      linarith
    | some u => exact ⟨v, u, hsep, hcommon⟩

end Submission.Lib.K4CommonFieldCore
