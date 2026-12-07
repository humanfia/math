-- Adapted from this LOT tree, o070/x0171 at deb4397, StationaryAccuracy.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedTrialBounds
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryActionBound
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryActionError

/-! A common perturbation tolerance on all sufficiently large cutoffs. -/
noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock reference_solves)
open Set Filter MeasureTheory MorseIndex
open scoped Manifold ContDiff NNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "C" => spatialSpace D (onSmooth g scalarBlock)
local notation "G₀" => GraphHilbert.testGraph (operator g (And.left (reference_solves g 0)) 0 1)
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)

theorem spinorColumn_norm (n : ℕ) (d : C n) : ‖spinorColumn g n d‖ ≤ ‖d‖ := by
  let v := spinorColumn g n d
  have pure (x : M) : (field g (d-v).val x).2.1 = 0 := by
    change (field g (d.val-v.val) x).2.1 = 0
    rw [map_sub,Pi.sub_apply,show field g v x = _ from spinorColumn_field g n d x]
    exact sub_self _
  have orth := spinorColumn_orthogonal g n d (d-v) pure
  change ⟪d-v,v⟫ = 0 at orth
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at orth
  have le := (le_abs_self ⟪d,v⟫).trans (abs_real_inner_le_norm d v)
  change ‖v‖ ≤ ‖d‖
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact norm_nonneg _
  exact le_of_mul_le_mul_right (by nlinarith only [orth,le] : ‖v‖*‖v‖ ≤ ‖d‖*‖v‖)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

/-- The connection-only correction has a cutoff-independent scale. The general
Morse correction may be made smaller after fixing the ordinary graph ball. -/
theorem stationary_accuracy (B : ℝ≥0) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (d k w : C n) (m r : ℝ),
      1 ≤ r → r ≤ T → ‖G₀ d.val‖ ≤ B →
      (∀ x, (field g k.val x).2.1 = 0) →
      ‖k‖ ≤ Real.sqrt δ/4 → ‖w‖ ≤ τ → |m| ≤ τ →
      physicalGradient g h n (r,d)+k+w = 0 →
      ‖monopoleResidual g h₀ 0 (G d.val,r)‖^2 ≤ δ ∧
      |physicalAction g h n (r,d)+referenceOffset g h r+m-criticalValue g h r (fieldConfig g h r d.val)| ≤ δ := by
  obtain ⟨A,hA,estimate⟩ := stationary_residual g h B.2 (P := Icc 1 T) isCompact_Icc
  let θ := Real.sqrt δ/4
  let τ := min (θ/(A+1)) (δ/((B:ℝ)+2))
  have hθ : 0 < θ := div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)
  have hτ : 0 < τ := lt_min (div_pos hθ (by linarith)) (div_pos hδ (by positivity))
  have smallgrad : A*τ ≤ θ := by
    have step : τ*(A+1) ≤ θ := (le_div_iff₀ (by linarith : (0:ℝ) < A+1)).mp (min_le_left ..)
    nlinarith only [step,hτ.le]
  have smallval : τ*((B:ℝ)+2) ≤ δ :=
    (le_div_iff₀ (by positivity : (0:ℝ) < (B:ℝ)+2)).mp (min_le_right ..)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [estimate θ hθ] with n hn d k w m r hr hT hd pure hk hw hm eqn
  have res := hn d hd r ⟨hr,hT⟩ k w pure eqn
  have grad := (mul_le_mul_of_nonneg_left hw hA).trans smallgrad
  have rbound : ‖monopoleResidual g h₀ 0 (G d.val,r)‖ ≤ Real.sqrt δ := by
    change ‖k‖ ≤ θ at hk
    have sqpos := Real.sqrt_nonneg δ
    dsimp only [θ] at res hk grad
    linarith only [res,hk,grad,sqpos]
  have sq := pow_le_pow_left₀ (norm_nonneg _) rbound 2
  rw [Real.sq_sqrt hδ.le] at sq
  refine ⟨sq,(stationary_action_error g h n r d k w m pure eqn).trans ?_⟩
  have dsmall : ‖d‖ ≤ (B:ℝ) := by
    apply le_trans _ hd
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,UniformSpace.Completion.norm_coe]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have prod := mul_le_mul hw ((spinorColumn_norm g n d).trans dsmall) (norm_nonneg _) hτ.le
  nlinarith only [hm,prod,smallval,mul_nonneg hτ.le B.2,hτ.le]

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- Stationary measurements at both marks with the constants in selection
order. The absolute bound also supplies the base-action floor for the wall. -/
theorem marked_accuracy (T : ℝ) :
    ∃ S ≥ (0:ℝ), ∃ V ≥ (0:ℝ), ∀ B : ℝ≥0, ∃ R ≥ (0:ℝ), ∀ δ > (0:ℝ), δ ≤ 1 →
      ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (p : OneForm I (M := M)), p=0 ∨ p=h →
      ∀ (d k w : C n) (m r : ℝ), 1 ≤ r → r ≤ T → ‖G₀ d.val‖ ≤ B →
      (∀ x, (field g k.val x).2.1 = 0) → ‖k‖ ≤ Real.sqrt δ/4 → ‖w‖ ≤ τ → |m| ≤ τ →
      physicalGradient g p n (r,d)+k+w = 0 →
      let u := fieldConfig g p r d.val
      let b := physicalAction g p n (r,d)+referenceOffset g p r+m
      |b| ≤ V ∧ |b-criticalValue g p r u| ≤ δ ∧
        ∀ z, degreeBand g r u n δ z → StationaryTrial g p r S R δ n u z := by
  obtain ⟨S,hS,sizes⟩ := marked_trial_bounds g h T
  obtain ⟨V₀,hV₀,value₀⟩ := StationaryEnergy.critical_value_bound g 0 T
  obtain ⟨V₁,_,value₁⟩ := StationaryEnergy.critical_value_bound g h T
  have hV : 0 ≤ max V₀ V₁ := hV₀.trans (le_max_left ..)
  refine ⟨S,hS,max V₀ V₁+1,by linarith,fun B => ?_⟩
  obtain ⟨R,hR,trial⟩ := sizes B
  refine ⟨R,hR,fun δ pos small => ?_⟩
  obtain ⟨τ₀,hτ₀,acc₀⟩ := stationary_accuracy g 0 B T pos
  obtain ⟨τ₁,hτ₁,acc₁⟩ := stationary_accuracy g h B T pos
  refine ⟨min τ₀ τ₁,lt_min hτ₀ hτ₁,?_⟩
  filter_upwards [acc₀,acc₁] with n a₀ a₁ p mark d k w m r hr hrT hd pure hk hw hm eqn
  dsimp only
  let u := fieldConfig g p r d.val
  let b := physicalAction g p n (r,d)+referenceOffset g p r+m
  let c := criticalValue g p r u
  have acc : ‖monopoleResidual g (And.left (reference_solves g p)) 0
      (GraphHilbert.testGraph (operator g (And.left (reference_solves g p)) 0 1) d.val,r)‖^2 ≤ δ ∧
      |b-c| ≤ δ := by
    rcases mark with rfl|rfl
    · exact a₀ d k w m r hr hrT hd pure hk (hw.trans (min_le_left ..)) (hm.trans (min_le_left ..)) eqn
    · exact a₁ d k w m r hr hrT hd pure hk (hw.trans (min_le_right ..)) (hm.trans (min_le_right ..)) eqn
  have defect := ((fieldConfig_defect g p hr d.val
    (no_scalar g ((mem_spatialSpace ..).mp d.property).2.1)).trans acc.1).trans small
  have sm := fieldConfig_smooth g p r d.val
  have ext := fieldConfig_curvature g p r d.val
  have valbound : |c| ≤ max V₀ V₁ := by
    rcases mark with rfl|rfl
    · exact (value₀ hr hrT _ sm ext defect).trans (le_max_left ..)
    · exact (value₁ hr hrT _ sm ext defect).trans (le_max_right ..)
  refine ⟨?_,acc.2,fun z band => trial p mark d hr hrT small hd acc.1 band⟩
  change |b| ≤ max V₀ V₁+1
  calc
    |b| = |(b-c)+c| := by rw [sub_add_cancel]
    _ ≤ |b-c|+|c| := abs_add_le .. 
    _ ≤ 1+max V₀ V₁ := add_le_add (acc.2.trans small) valbound
    _ = _ := add_comm .. 

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
