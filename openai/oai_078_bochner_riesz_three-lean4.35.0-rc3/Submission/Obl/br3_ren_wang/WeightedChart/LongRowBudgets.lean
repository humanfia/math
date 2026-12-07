-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/LongRowBudgets.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.LineCaps
import Submission.Obl.br3_ren_wang.WeightedChart.PencilPopulations

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open SupercriticalChart.Chart
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

/-- Ceiling a REAL row threshold does not increase the discarded mass.
Every removed integer row is STRICTLY smaller than that real threshold.
This remains useful when the reference population is one. -/
theorem longRows_ceiling_loss
    (N a₀ k : ℕ) (P : Finset Plane) (W : Plane → Finset Plane)
    (x : Plane) {A : ℝ} (hA : 0 ≤ A) :
    ((W x).card : ℝ) - (longRows N a₀ k P W ⌈A⌉₊ x).card ≤
      A * ((W x).image (tubeKey N a₀ k P x)).card := by
  have hsplit := card_filter_add_card_filter_not (s := W x)
    (fun l => ⌈A⌉₊ ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)
  have hrem : ((W x).card : ℝ) - (longRows N a₀ k P W ⌈A⌉₊ x).card =
      ((W x).filter (fun l => ¬⌈A⌉₊ ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)).card := by
    unfold longRows
    rw [← hsplit]
    push_cast
    ring
  rw [hrem]
  have heq : (W x).filter (fun l => ¬⌈A⌉₊ ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x) =
      (W x).filter (fun l =>
        (((W x).filter (fun v => tubeKey N a₀ k P x v = tubeKey N a₀ k P x l)).card : ℝ) < A) := by
    ext l
    simp only [mem_filter, rowIn, not_le, Nat.lt_ceil]
  rw [heq]
  exact SupercriticalChart.P157.CanonicalPencils.light_labels_mass_le (W x) (tubeKey N a₀ k P x) hA

/-- Original exact pencil counts supply a positive NATURAL row floor
at every prescribed relative power, while paying only the REAL power
in the global incidence loss. No lower atom-count hypothesis is needed. -/
theorem longRows_power_retention
    (N a₀ k : ℕ) (P : Finset Plane) (T W : Plane → Finset Plane)
    (hW : ∀ x ∈ P, W x ⊆ T x) (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    {ρ θ : ℝ} (hθ : 0 < θ)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) (hρ : ρ ≤ twidth N a₀ k)
    {μk F m : ℕ} (hμk : 0 < μk) (hprod : F * μk = m)
    (hreg : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card = μk)
    (hF : ∀ x ∈ P, ((T x).image (blockGrid N k)).card = F) :
    ∃ μmin : ℕ, 0 < μmin ∧ θ * μk ≤ (μmin : ℝ) ∧
      (∑ x ∈ P, ((W x).card : ℝ)) - 7 * θ * m * P.card ≤
        ∑ x ∈ P, ((longRows N a₀ k P W μmin x).card : ℝ) := by
  let A : ℝ := θ * μk
  have hA : 0 < A := mul_pos hθ (Nat.cast_pos.mpr hμk)
  refine ⟨⌈A⌉₊, Nat.ceil_pos.mpr hA, Nat.le_ceil A, ?_⟩
  have hper : ∀ x ∈ P, ((W x).card : ℝ) - 7 * θ * m ≤
      (longRows N a₀ k P W ⌈A⌉₊ x).card := by
    intro x hx
    have h₁ := longRows_ceiling_loss N a₀ k P W x hA.le
    have h₂ := tubes_of_point_le (N := N) (a₀ := a₀) (k := k) hW hPbox hinc hρ hreg hx
    rw [hF x hx] at h₂
    have hprodR : (F : ℝ) * μk = m := by exact_mod_cast hprod
    have hmul := mul_le_mul_of_nonneg_left h₂ hA.le
    dsimp only [A] at h₁ hmul ⊢
    have heq : θ * (μk : ℝ) * (7 * F) = 7 * θ * m := by
      calc
        _ = 7 * θ * ((F : ℝ) * μk) := by ring
        _ = _ := by rw [hprodR]
    rw [heq] at hmul
    linarith only [h₁, hmul]
  have hsum := sum_le_sum hper
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  linarith only [hsum]

end Submission.Obl.br3_ren_wang.WeightedChart
