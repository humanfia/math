import Submission.GeneratingSeries
import Submission.MidEdge

open Filter Topology

namespace Submission.ConnectiveSeries

open Submission.Helpers Submission.MidEdge Submission.GeneratingSeries
open LeanEval.Combinatorics.HoneycombConnectiveConstant


theorem walkCount_cast_nonneg (n : ℕ) : 0 ≤ (walkCount n : ℝ) := by
  positivity


theorem summable_vertexSeries_of_lt_connectiveConstant_inv {x : ℝ}
    (x_nonneg : 0 ≤ x) (x_lt : x < connectiveConstant⁻¹) :
    Summable (vertexSeriesTerm x) := by
  have generic := summable_seriesTerm_of_lt_inv walkCount_cast_nonneg
    connectiveConstant_pos x_nonneg x_lt tendsto_walkCount_rpow_connectiveConstant
  change Summable (Submission.GeneratingSeries.seriesTerm (fun n ↦ (walkCount n : ℝ)) x)
  exact generic


theorem not_summable_vertexSeries_of_connectiveConstant_inv_lt {x : ℝ}
    (x_lt : connectiveConstant⁻¹ < x) :
    ¬Summable (vertexSeriesTerm x) := by
  have generic := not_summable_seriesTerm_of_inv_lt walkCount_cast_nonneg
    connectiveConstant_pos x_lt tendsto_walkCount_rpow_connectiveConstant
  change ¬Summable (Submission.GeneratingSeries.seriesTerm (fun n ↦ (walkCount n : ℝ)) x)
  exact generic


theorem connectiveConstant_eq_criticalFugacity_inv
    (criticalNotSummable : ¬Summable (vertexSeriesTerm criticalFugacity))
    (subcriticalSummable :
      ∀ x : ℝ, 0 ≤ x → x < criticalFugacity → Summable (vertexSeriesTerm x)) :
    connectiveConstant = criticalFugacity⁻¹ := by
  apply le_antisymm
  · by_contra not_le
    have criticalInvLt : criticalFugacity⁻¹ < connectiveConstant := lt_of_not_ge not_le
    have productGt : 1 < connectiveConstant * criticalFugacity := by
      have := (inv_lt_iff_one_lt_mul₀' criticalFugacity_pos).mp criticalInvLt
      simpa [mul_comm] using this
    have connectiveInvLtCritical : connectiveConstant⁻¹ < criticalFugacity :=
      (inv_lt_iff_one_lt_mul₀' connectiveConstant_pos).mpr productGt
    obtain ⟨x, connectiveInvLtX, xLtCritical⟩ := exists_between connectiveInvLtCritical
    have x_nonneg : 0 ≤ x :=
      (inv_pos.mpr connectiveConstant_pos).le.trans connectiveInvLtX.le
    exact (not_summable_vertexSeries_of_connectiveConstant_inv_lt connectiveInvLtX)
      (subcriticalSummable x x_nonneg xLtCritical)
  · by_contra not_le
    have connectiveLtCriticalInv : connectiveConstant < criticalFugacity⁻¹ := lt_of_not_ge not_le
    have productLt : connectiveConstant * criticalFugacity < 1 := by
      have := (lt_inv_mul_iff₀ criticalFugacity_pos :
        connectiveConstant < criticalFugacity⁻¹ * 1 ↔
          criticalFugacity * connectiveConstant < 1)
      have result := this.mp (by simpa using connectiveLtCriticalInv)
      simpa [mul_comm] using result
    have criticalLtConnectiveInv : criticalFugacity < connectiveConstant⁻¹ := by
      have := (lt_inv_mul_iff₀ connectiveConstant_pos :
        criticalFugacity < connectiveConstant⁻¹ * 1 ↔
          connectiveConstant * criticalFugacity < 1)
      simpa using this.mpr productLt
    exact criticalNotSummable
      (summable_vertexSeries_of_lt_connectiveConstant_inv criticalFugacity_pos.le
        criticalLtConnectiveInv)


theorem honeycomb_limit_of_series_bounds
    (criticalNotSummable : ¬Summable (vertexSeriesTerm criticalFugacity))
    (subcriticalSummable :
      ∀ x : ℝ, 0 ≤ x → x < criticalFugacity → Summable (vertexSeriesTerm x)) :
    Tendsto
      (fun n ↦ (walkCount n : ℝ) ^ (1 / n : ℝ))
      atTop
      (nhds (Real.sqrt (2 + Real.sqrt 2))) := by
  have constant_eq :=
    connectiveConstant_eq_criticalFugacity_inv criticalNotSummable subcriticalSummable
  have limit := tendsto_walkCount_rpow_connectiveConstant
  rw [constant_eq, criticalFugacity_inv] at limit
  exact limit

end Submission.ConnectiveSeries
