/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketAssembly.ComplexPrediction
import Submission.Lib.BR3PacketAssembly.IncomingCredit

/-!
Actual complex aperture and candidate geometry supplies the two prediction
costs in incoming credit. The old coarse label stays random and its recovery
cost is charged on the current law. All geometric hypotheses may hold only
almost everywhere, as required after finite branch selections.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

section Prediction

variable {Ω W Q P : Type*}
  [Fintype Ω] [Fintype W] [Fintype Q] [Fintype P] [Nonempty W]
  [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Q] [MeasurableSpace P]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass W]
  [MeasurableSingletonClass Q] [MeasurableSingletonClass P]

/-- A nearby aperture predicts the incoming normal bin. Recovering the old
coarse center and frame costs their actual conditional entropy. -/
theorem conditional_complex_aperture_prediction
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fine : Ω → W) (query : Ω → Q) (coarse : Ω → P)
    (index : W → ℤ) (hinj : Function.Injective index)
    (velocity : Ω → ℂ) (ref normal : P → ℂ) (center frame : Q → ℂ)
    {e h u Cn Cr Cv η : ℝ} {N : ℕ} (he : 0 < e)
    (hbudget : Cr * Cn + Cv ≤ (N : ℝ))
    (hcoarse : conditional μ coarse query ≤ η)
    (hbin : ∀ᵐ ω ∂μ,
      index (fine ω) = ⌊((velocity ω - ref (coarse ω)) * normal (coarse ω)).im / e ^ u⌋)
    (hgeometry : ∀ᵐ ω ∂μ,
      ‖normal (coarse ω)‖ = 1 ∧ ‖frame (query ω)‖ = 1 ∧
      |(normal (coarse ω) / frame (query ω)).im| ≤ Cn * e ^ h ∧
      ‖velocity ω - ref (coarse ω)‖ ≤ Cr * e ^ (u - h) ∧
      |((velocity ω - center (query ω)) * frame (query ω)).im| ≤ Cv * e ^ u) :
    conditional μ fine query ≤ η + Real.log (2 * N + 3 : ℕ) := by
  let predict (q : P × Q) : ℤ :=
    ⌊(((center q.2 - ref q.1) * frame q.2).im *
      (normal q.1 / frame q.2).re) / e ^ u⌋
  have herror : ∀ᵐ ω ∂μ,
      |index (fine ω) - predict (coarse ω, query ω)| ≤ ((N + 1 : ℕ) : ℤ) := by
    filter_upwards [hbin, hgeometry] with ω hbin hgeo
    rw [hbin]
    simpa only [predict, Nat.cast_add, Nat.cast_one] using
      complex_normal_bin_prediction he hgeo.1 hgeo.2.1 hbudget
        hgeo.2.2.1 hgeo.2.2.2.1 hgeo.2.2.2.2
  have hpred := conditional_le_log_of_integer_prediction μ fine
    (fun ω => (coarse ω, query ω)) index hinj predict (N + 1) herror
  have htri := conditional_triangle μ (X := fine) (P := coarse) (Z := query)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hcard : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
  rw [hcard] at hpred
  linarith

/-- The exact candidate velocity predicts the same incoming fine bin. The
old coarse label is recovered before its center and normal are used. -/
theorem conditional_complex_candidate_prediction
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fine : Ω → W) (query : Ω → Q) (coarse : Ω → P)
    (index : W → ℤ) (hinj : Function.Injective index)
    (velocity : Ω → ℂ) (ref normal : P → ℂ) (candidate : Q → ℂ)
    {e u η : ℝ} {N : ℕ} (he : 0 < e)
    (hcoarse : conditional μ coarse query ≤ η)
    (hbin : ∀ᵐ ω ∂μ,
      index (fine ω) = ⌊((velocity ω - ref (coarse ω)) * normal (coarse ω)).im / e ^ u⌋)
    (hgeometry : ∀ᵐ ω ∂μ,
      ‖normal (coarse ω)‖ = 1 ∧
      ‖velocity ω - candidate (query ω)‖ ≤ (N : ℝ) * e ^ u) :
    conditional μ fine query ≤ η + Real.log (2 * N + 3 : ℕ) := by
  let predict (q : P × Q) : ℤ :=
    ⌊((candidate q.2 - ref q.1) * normal q.1).im / e ^ u⌋
  have herror : ∀ᵐ ω ∂μ,
      |index (fine ω) - predict (coarse ω, query ω)| ≤ ((N + 1 : ℕ) : ℤ) := by
    filter_upwards [hbin, hgeometry] with ω hbin hgeo
    rw [hbin]
    simpa only [predict, Nat.cast_add, Nat.cast_one] using
      complex_candidate_bin_prediction (Real.rpow_pos_of_pos he u) hgeo.1 hgeo.2
  have hpred := conditional_le_log_of_integer_prediction μ fine
    (fun ω => (coarse ω, query ω)) index hinj predict (N + 1) herror
  have htri := conditional_triangle μ (X := fine) (P := coarse) (Z := query)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hcard : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
  rw [hcard] at hpred
  linarith

end Prediction

section Resampling

variable {Ω XType DType G CType FType JType PType WType : Type*}
  [Fintype Ω] [Fintype XType] [Fintype DType] [Fintype G] [Fintype CType]
  [Fintype FType] [Fintype JType] [Fintype PType] [Fintype WType] [Nonempty WType]
  [MeasurableSpace Ω] [MeasurableSpace XType] [MeasurableSpace DType]
  [MeasurableSpace G] [MeasurableSpace CType] [MeasurableSpace FType]
  [MeasurableSpace JType] [MeasurableSpace PType] [MeasurableSpace WType]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass XType]
  [MeasurableSingletonClass DType] [MeasurableSingletonClass G]
  [MeasurableSingletonClass CType] [MeasurableSingletonClass FType]
  [MeasurableSingletonClass JType] [MeasurableSingletonClass PType]
  [MeasurableSingletonClass WType]

/-- The literal pointwise incoming credit and actual complex geometry imply
the faithful conditional-entropy gain. All three coarse conversion costs and
both bounded prediction lists are charged under the original assembled law. -/
theorem resampling_incoming_complex_credit
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (X : Ω → XType) (D : Ω → DType) (Y : Ω → G) (C : Ω → CType)
    (F : Ω → FType) (J : Ω → JType) (P₀ : Ω → PType) (W₀ : Ω → WType)
    (cD : DType → CType) (cG : G → CType) (cFJ : FType × JType → CType)
    (f : XType × CType × JType → FType)
    (hCD : ∀ ω, 0 < p ω → C ω = cD (D ω))
    (hCY : ∀ ω, 0 < p ω → C ω = cG (Y ω))
    (hCFJ : ∀ ω, 0 < p ω → C ω = cFJ (F ω, J ω))
    (hF : ∀ ω, 0 < p ω → F ω = f (X ω, C ω, J ω))
    (index : WType → ℤ) (hinj : Function.Injective index)
    (velocity : Ω → ℂ) (ref normal : PType → ℂ)
    (center frame : DType → ℂ) (candidate : XType → ℂ)
    {e h u Cn Cr Cv k α η₀ ηD ηX : ℝ} {ND NX : ℕ}
    (he : 0 < e) (he1 : e < 1) (hbudget : Cr * Cn + Cv ≤ (ND : ℝ))
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (W₀ v, P₀ v)) (W₀ ω, P₀ ω) ≤
        e ^ (k - α) * fiberMass p P₀ (P₀ ω))
    (hcoarse : conditional (tableMeasure p) (fun ω => (F ω, J ω)) P₀ ≤ η₀)
    (hcoarseD : conditional (tableMeasure p) P₀ (fun ω => (D ω, F ω, J ω)) ≤ ηD)
    (hcoarseX : conditional (tableMeasure p) P₀ (fun ω => (X ω, F ω, J ω)) ≤ ηX)
    (hbin : ∀ ω, 0 < p ω →
      index (W₀ ω) = ⌊((velocity ω - ref (P₀ ω)) * normal (P₀ ω)).im / e ^ u⌋)
    (hgeometry : ∀ ω, 0 < p ω →
      ‖normal (P₀ ω)‖ = 1 ∧ ‖frame (D ω)‖ = 1 ∧
      |(normal (P₀ ω) / frame (D ω)).im| ≤ Cn * e ^ h ∧
      ‖velocity ω - ref (P₀ ω)‖ ≤ Cr * e ^ (u - h) ∧
      |((velocity ω - center (D ω)) * frame (D ω)).im| ≤ Cv * e ^ u)
    (hnear : ∀ ω, 0 < p ω → ‖velocity ω - candidate (X ω)‖ ≤ (NX : ℝ) * e ^ u) :
    let μ := tableMeasure (resampledTable p (fun ω => (F ω, J ω)) Y)
    conditional μ (fun z => X z.1) (fun z => (D z.1, J z.1)) ≤
      conditional μ (fun z => X z.1) (fun z => (z.2, J z.1)) -
        (k - α) * Real.log (1 / e) + η₀ + ηD + ηX +
        Real.log (2 * ND + 3 : ℕ) + Real.log (2 * NX + 3 : ℕ) +
        conditional (tableMeasure p) Y (fun ω => (D ω, C ω, J ω)) := by
  have := tableMeasure_probability p hp hpsum
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hpositive := Information.tableMeasure_ae_positive p hp
  have hbinAE := hpositive.mono hbin
  have hgeoAE := hpositive.mono hgeometry
  have hpredD := conditional_complex_aperture_prediction (tableMeasure p) W₀
    (fun ω => (D ω, F ω, J ω)) P₀ index hinj velocity ref normal
    (fun q => center q.1) (fun q => frame q.1) he hbudget hcoarseD hbinAE hgeoAE
  have hpredX := conditional_complex_candidate_prediction (tableMeasure p) W₀
    (fun ω => (X ω, F ω, J ω)) P₀ index hinj velocity ref normal
    (fun q => candidate q.1) he hcoarseX hbinAE
    (hpositive.mono fun ω hω => ⟨(hgeometry ω hω).1, hnear ω hω⟩)
  have hcreditNat : (k - α) * Real.log (1 / e) ≤ conditional (tableMeasure p) W₀ P₀ :=
    (le_div_iff₀ hell).mp (conditional_ge_credit p hp hpsum W₀ P₀ he he1 hcredit)
  have hgain := resampling_incoming_conditional_entropy p hp hpsum
    X D Y C F J P₀ W₀ cD cG cFJ f hCD hCY hCFJ hF
    (k := (k - α) * Real.log (1 / e)) (α := 0)
    (by simpa using hcreditNat) hcoarse hpredD hpredX
  dsimp only at hgain ⊢
  linarith

end Resampling

end Submission.Lib.BR3PacketAssembly
