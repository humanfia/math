-- Adapted from here:o065, session x0242, commit 9b1e812,
-- Submission/Obl/br3_isotropic_regular_time_testing/Restriction.lean.
import Submission.Lib.BR3RateModel
import Submission.Obl.br3_fixed_shape_cap_standardization.Information
import Submission.Obl.br3_variable_shape_cap_standardization.VariableShape

namespace Submission.Obl.br3_regular_time_mesh_transfer

open Finset Submission.Lib.BR3RateModel

noncomputable section

/-- Normalize any positive subtable. The cap level records exactly the
logarithm of its mass, and the original geometric coordinates are retained. -/
def restrictData {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    (q : Fin F.n → Fin F.m → ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hq : ∀ i j, 0 ≤ q i j) (hqF : ∀ i j, q i j ≤ F.p i j)
    (hmass : 0 < ∑ i, ∑ j, q i j) : FiniteCapData γ ρ a where
  n := F.n
  m := F.m
  p := fun i j => q i j / (∑ k, ∑ l, q k l)
  μ := fun i => (∑ j, q i j) / (∑ k, ∑ l, q k l)
  ν := fun j => (∑ i, q i j) / (∑ k, ∑ l, q k l)
  V := F.V
  A₀ := F.A₀
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  h := F.h + Real.log (1 / (∑ k, ∑ l, q k l)) / Real.log (1 / ρ)
  nonneg := fun i j => div_nonneg (hq i j) hmass.le
  prob := by simp only [← sum_div, div_self hmass.ne']
  row := by intro i; rw [sum_div]
  col := by intro j; rw [sum_div]
  norm := F.norm
  time := F.time
  sep := F.sep
  compat := by
    intro i j hij
    have hqij : 0 < q i j := (div_pos_iff_of_pos_right hmass).mp hij
    exact F.compat i j (hqij.trans_le (hqF i j))
  cap := by
    intro B A R Z W hB hBA hA hR
    have hqrow : ∀ i, (∑ j, q i j) ≤ F.μ i := by
      intro i
      rw [F.row]
      exact sum_le_sum (fun j _ => hqF i j)
    calc
      (∑ i ∈ univ.filter (fun i =>
        |((F.V i - Z) * R).re| ≤ ρ ^ B ∧ |((F.V i - Z) * R).im| ≤ ρ ^ A ∧
        |((F.A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((F.A₀ i - W) * R).im| ≤ ρ ^ A),
        (∑ j, q i j) / (∑ k, ∑ l, q k l)) ≤
          (∑ i ∈ univ.filter (fun i =>
            |((F.V i - Z) * R).re| ≤ ρ ^ B ∧ |((F.V i - Z) * R).im| ≤ ρ ^ A ∧
            |((F.A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((F.A₀ i - W) * R).im| ≤ ρ ^ A),
            F.μ i) / (∑ k, ∑ l, q k l) := by
        rw [sum_div]
        exact sum_le_sum (fun i _ => div_le_div_of_nonneg_right (hqrow i) hmass.le)
      _ ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - F.h) / (∑ k, ∑ l, q k l) :=
        div_le_div_of_nonneg_right (F.cap B A R Z W hB hBA hA hR) hmass.le
      _ = ρ ^ ((1 + γ) * B + (1 - γ) * A -
          (F.h + Real.log (1 / (∑ k, ∑ l, q k l)) / Real.log (1 / ρ))) := by
        rw [← Submission.Obl.br3_variable_shape_cap_standardization.rpow_level_shift hρ hρ1 hmass]
        congr 1
        ring

/-- Normalization and the cap-level correction cancel in the weighted excess. -/
lemma restrictData_weighted_excess {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    (q : Fin F.n → Fin F.m → ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hq : ∀ i j, 0 ≤ q i j) (hqF : ∀ i j, q i j ≤ F.p i j)
    (hmass : 0 < ∑ i, ∑ j, q i j) :
    (∑ i, ∑ j, q i j) * (restrictData F q hρ hρ1 hq hqF hmass).excess =
      (∑ i, ∑ j, q i j) * ((1 - γ) * a - F.h) -
        logTransport q (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) F.c / Real.log (1 / ρ) := by
  have hn := Submission.Obl.br3_fixed_shape_cap_standardization.logTransport_normalize
    q (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) F.c hq
    (fun _ => rfl) (fun _ => rfl) hmass rfl
  change (∑ i, ∑ j, q i j) * logTransport
    (fun i j => q i j / (∑ k, ∑ l, q k l))
    (fun i => (∑ j, q i j) / (∑ k, ∑ l, q k l))
    (fun j => (∑ i, q i j) / (∑ k, ∑ l, q k l)) F.c =
      logTransport q (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) F.c +
        (∑ i, ∑ j, q i j) * Real.log (∑ i, ∑ j, q i j) at hn
  have hlog : Real.log (1 / (∑ i, ∑ j, q i j)) = -Real.log (∑ i, ∑ j, q i j) := by
    rw [one_div, Real.log_inv]
  dsimp only [FiniteCapData.excess, restrictData]
  rw [hlog]
  linear_combination -(1 / Real.log (1 / ρ)) * hn

end
end Submission.Obl.br3_regular_time_mesh_transfer
