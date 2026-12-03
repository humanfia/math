/-
Adapted from: here:o033
-/

import Submission.Lib.BR3PacketAssembly.ResampledInformation

/-!
Incoming credit survives the literal faithful resampling. All credit and
prediction costs are measured under the original assembled endpoint law;
no fiberwise incoming-credit hypothesis is introduced.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

variable {Ω XType DType G CType FType JType PType WType : Type*}
  [Fintype Ω] [Fintype XType] [Fintype DType] [Fintype G] [Fintype CType]
  [Fintype FType] [Fintype JType] [Fintype PType] [Fintype WType]
  [MeasurableSpace Ω] [MeasurableSpace XType] [MeasurableSpace DType]
  [MeasurableSpace G] [MeasurableSpace CType] [MeasurableSpace FType]
  [MeasurableSpace JType] [MeasurableSpace PType] [MeasurableSpace WType]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass XType]
  [MeasurableSingletonClass DType] [MeasurableSingletonClass G]
  [MeasurableSingletonClass CType] [MeasurableSingletonClass FType]
  [MeasurableSingletonClass JType] [MeasurableSingletonClass PType]
  [MeasurableSingletonClass WType]

/-- The exact incoming conditional entropy comparison used with the faithful
classical bound. Deterministic labels need only agree on the positive support. -/
theorem resampling_incoming_conditional_entropy
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (X : Ω → XType) (D : Ω → DType) (Y : Ω → G) (C : Ω → CType)
    (F : Ω → FType) (J : Ω → JType) (P₀ : Ω → PType) (W₀ : Ω → WType)
    (cD : DType → CType) (cG : G → CType) (cFJ : FType × JType → CType)
    (f : XType × CType × JType → FType)
    (hCD : ∀ ω, 0 < p ω → C ω = cD (D ω))
    (hCY : ∀ ω, 0 < p ω → C ω = cG (Y ω))
    (hCFJ : ∀ ω, 0 < p ω → C ω = cFJ (F ω, J ω))
    (hF : ∀ ω, 0 < p ω → F ω = f (X ω, C ω, J ω))
    {k α η₀ ηD ηX : ℝ}
    (hcredit : k - α ≤ conditional (tableMeasure p) W₀ P₀)
    (hcoarse : conditional (tableMeasure p) (fun ω => (F ω, J ω)) P₀ ≤ η₀)
    (hpredD : conditional (tableMeasure p) W₀ (fun ω => (D ω, F ω, J ω)) ≤ ηD)
    (hpredX : conditional (tableMeasure p) W₀ (fun ω => (X ω, F ω, J ω)) ≤ ηX) :
    let μ := tableMeasure (resampledTable p (fun ω => (F ω, J ω)) Y)
    conditional μ (fun z => X z.1) (fun z => (D z.1, J z.1)) ≤
      conditional μ (fun z => X z.1) (fun z => (z.2, J z.1)) - k +
        α + η₀ + ηD + ηX +
          conditional (tableMeasure p) Y (fun ω => (D ω, C ω, J ω)) := by
  letI : DecidableEq (FType × JType) := Classical.typeDecidableEq _
  let coarse : Ω → FType × JType := fun ω => (F ω, J ω)
  let μ := tableMeasure (resampledTable p coarse Y)
  have := tableMeasure_probability (resampledTable p coarse Y)
    (resampledTable_nonneg p hp coarse Y) (resampledTable_sum p hp hpsum coarse Y)
  have hc : k - α ≤ conditional μ (fun z => W₀ z.1) (fun z => P₀ z.1) := by
    change _ ≤ conditional (tableMeasure (resampledTable p coarse Y)) _ _
    rw [conditional_resampling_old p hp coarse Y W₀ P₀]
    exact hcredit
  have hz : conditional μ (fun z => (F z.1, J z.1)) (fun z => P₀ z.1) ≤ η₀ := by
    change conditional (tableMeasure (resampledTable p coarse Y)) _ _ ≤ _
    rw [conditional_resampling_old p hp coarse Y (fun ω => (F ω, J ω)) P₀]
    exact hcoarse
  have hd : conditional μ (fun z => W₀ z.1) (fun z => (D z.1, F z.1, J z.1)) ≤ ηD := by
    change conditional (tableMeasure (resampledTable p coarse Y)) _ _ ≤ _
    rw [conditional_resampling_old p hp coarse Y W₀ (fun ω => (D ω, F ω, J ω))]
    exact hpredD
  have hx : conditional μ (fun z => W₀ z.1) (fun z => (X z.1, F z.1, J z.1)) ≤ ηX := by
    change conditional (tableMeasure (resampledTable p coarse Y)) _ _ ≤ _
    rw [conditional_resampling_old p hp coarse Y W₀ (fun ω => (X ω, F ω, J ω))]
    exact hpredX
  have hincoming := incoming_information_of_credit μ
    (X := fun z => X z.1) (D := fun z => D z.1) (Z := fun z => (F z.1, J z.1))
    (P₀ := fun z => P₀ z.1) (W₀ := fun z => W₀ z.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete hc hz hd hx
  have hbefore := resampling_information_before_credit_on_support p hp hpsum
    X D Y C F J cD cG cFJ f hCD hCY hCFJ hF
  have herr : conditional μ (fun z => Y z.1) (fun z => (D z.1, C z.1, J z.1)) =
      conditional (tableMeasure p) Y (fun ω => (D ω, C ω, J ω)) :=
    conditional_resampling_old p hp coarse Y Y (fun ω => (D ω, C ω, J ω))
  change information μ _ _ _ - conditional μ _ _ ≤ information μ _ _ _ - information μ _ _ _ at hbefore
  rw [herr] at hbefore
  simp only [information_eq_conditional] at hbefore hincoming
  dsimp only
  change conditional μ _ _ ≤ conditional μ _ _ - k + α + η₀ + ηD + ηX + _
  linarith

end Submission.Lib.BR3PacketAssembly
