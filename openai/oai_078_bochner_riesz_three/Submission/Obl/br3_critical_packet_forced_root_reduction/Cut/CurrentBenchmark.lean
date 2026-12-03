import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentRelative
import Submission.Obl.br3_critical_packet_forced_root_reduction.UniformGrowth
import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.OffBoundary

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q}

/-- The actual retained-class benchmark in repayment is below the
whole-class benchmark of physical composition, with no site-count loss. -/
theorem benchmark_le_Kstar (w : F.CurrentWinnerData x R prep)
    {γ ξ K err : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r 0,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r 0 × Fin q) → Fin nm × Fin ng)
    (hS : S.InClass B) (hbase : (w.composition M tag K).IsBase γ B' (S.t - r) 0 err) :
    entropy (tableMeasure x.probability) (F.jointWinnerTag x w.win) / S.ℓ +
      (∑ j, w.currentProb j * (Real.log (w.retained j).card +
        (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1))) / S.ℓ +
      (1 / 2 : ℝ) * ∑ j, w.currentProb j * (((tag j).2 : ℝ) * ξ) ≤
        (w.composition M tag K).Kstar 0 := by
  classical
  let A := w.composition M tag K
  let f := fun j : GeometricIndex S r 0 × Fin q =>
    Real.log (w.retained j).card + (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
      (1 / 2 : ℝ) * (((tag j).2 : ℝ) * ξ) * S.ℓ
  have hell := PacketSystem.ℓ_pos_of_inClass hS
  have hf := w.composition_value_formula M tag K f 1 (fun a _ => by
    unfold f CompositionData.d1 CompositionData.Aall CompositionData.A
    dsimp only [composition, ExtendedLaw.toTest]
    field_simp [hell.ne']
    <;> ring)
  have hsum : (∑ j, w.currentProb j * f j) =
      (∑ j, w.currentProb j * (Real.log (w.retained j).card +
        (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1))) +
      (S.ℓ / 2) * ∑ j, w.currentProb j * (((tag j).2 : ℝ) * ξ) := by
    calc
      _ = ∑ j, (w.currentProb j * (Real.log (w.retained j).card +
          (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1)) +
          (S.ℓ / 2) * (w.currentProb j * (((tag j).2 : ℝ) * ξ))) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnonneg : 0 ≤ ∑ a, A.p a * A.d1 a := by
    apply Finset.sum_nonneg
    intro a _
    rcases (hbase.1 a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul]
    · exact mul_nonneg ha.le (sub_nonneg.mpr (A.A_le_Aall hell hbase a ha))
  rw [hsum, add_div] at hf
  have hcancel : (S.ℓ / 2 * ∑ j, w.currentProb j * (((tag j).2 : ℝ) * ξ)) / S.ℓ =
      (1 / 2 : ℝ) * ∑ j, w.currentProb j * (((tag j).2 : ℝ) * ξ) := by
    calc
      _ = (S.ℓ / S.ℓ) * ((1 / 2 : ℝ) * ∑ j, w.currentProb j * (((tag j).2 : ℝ) * ξ)) := by ring
      _ = _ := by rw [div_self hell.ne', one_mul]
  rw [hcancel] at hf
  change 0 ≤ ∑ a, (w.composition M tag K).p a * (w.composition M tag K).d1 a at hnonneg
  linarith only [hf, hnonneg]

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
