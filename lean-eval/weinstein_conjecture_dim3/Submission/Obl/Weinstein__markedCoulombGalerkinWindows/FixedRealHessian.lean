-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedRealHessian.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.AbelianEquilibrium
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.KernelPenalty
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialRepresentation

/-! The Hessian on the real fixed fields is curl plus a positive multiple
of the projection onto harmonic connections. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees
open Module MorseIndex
open scoped Manifold ContDiff RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "K" => trialHarmonic g
local notation "B" => connectionTrial g

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem fixed_hessian (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r : ℝ)
    (L : U →L[ℝ] C n) (hL : ∀ x, L x ∈ B n) (x v w : U) :
    fderiv ℝ (fderiv ℝ (fun y => physicalAction g h n (r,L y))) x v w =
      ⟪spatialOperator g n (L v), L w⟫ := by
  let T : C n →L[ℝ] U →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ U (C n) ℝ).flip L).comp (innerSL ℝ)
  have form : fderiv ℝ (fun y => physicalAction g h n (r,L y)) =
      fun y => T (spatialOperator g n (L y) + r • contactColumn g hn) := by
    funext y
    have grad := physical_trial_gradient g h n r (L y)
    change HasGradientAt (fun z => physicalAction g h n (r,z)) (physicalGradient g h n (r,L y)) (L y) at grad
    rw [fixed_gradient g h r hn _ (hL y)] at grad
    exact (grad.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  let A := (spatialOperator g n).toContinuousLinearMap
  have der := T.hasFDerivAt.comp x (((A.comp L).hasFDerivAt).add_const (r • contactColumn g hn))
  rw [form]
  exact congrArg (fun f : U →L[ℝ] U →L[ℝ] ℝ => f v w) der.fderiv

private theorem hessian_add_height (f : U → ℝ) (hf : ContDiff ℝ ∞ f)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : U →L[ℝ] V)
    (μ : ℝ) (x : U) (hp : P x = 0) (v w : U) :
    FixedBlocks.Hess (fun y => f y + μ*HarmonicPenalty.height (P y)) x v w =
      FixedBlocks.Hess f x v w + μ*⟪P v,P w⟫ := by
  let H := fun y => HarmonicPenalty.height (P y)
  have hH : ContDiff ℝ ∞ H := HarmonicPenalty.smooth_height.comp P.contDiff
  have eqn := FixedRegularity.hessian_add_mul f H hf hH μ x
  have h := congrArg (fun form : U →L[ℝ] U →L[ℝ] ℝ => form v w) eqn
  change FixedBlocks.Hess (fun y => f y + μ*H y) x v w = FixedBlocks.Hess f x v w + μ*FixedBlocks.Hess H x v w at h
  rw [show FixedBlocks.Hess H x v w = ⟪P v,P w⟫ from KernelPenalty.height_hessian P x hp v w] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem penalized_fixed_hessian (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ)
    (L : U →L[ℝ] C n) (hL : ∀ x, L x ∈ B n) (x : U) (hx : L x = fixedCenter g hn r) (v w : U) :
    fderiv ℝ (fderiv ℝ (fun y => physicalAction g h n (r,L y) + μ*trialHeight g n (L y))) x v w =
      ⟪spatialOperator g n (L v), L w⟫ + μ * ⟪(K n).orthogonalProjectionOnto (L v),
        (K n).orthogonalProjectionOnto (L w)⟫ := by
  let P := (K n).orthogonalProjectionOnto.comp L
  let f (y : U) := physicalAction g h n (r,L y)
  have hp : P x = 0 := by change (K n).orthogonalProjectionOnto (L x) = 0; rw [hx,fixedCenter_projection]
  have fs : ContDiff ℝ ∞ f := (smooth_physicalAction g h n).comp (contDiff_const.prodMk L.contDiff)
  have val : FixedBlocks.Hess f x v w = ⟪spatialOperator g n (L v),L w⟫ := fixed_hessian g h hn r L hL x v w
  change FixedBlocks.Hess (fun y => f y + μ*HarmonicPenalty.height (P y)) x v w = _
  have add := hessian_add_height (V := ↥(K n)) (U := U) (f := f) (hf := fs) (P := P)
    (μ := μ) (x := x) (hp := hp) (v := v) (w := w)
  rw [val] at add
  exact add


theorem spatialOperator_fixed (n : ℕ) (d : C n) (hd : d ∈ B n) :
    spatialOperator g n d ∈ B n := by
  intro x
  change (field g (operator g (reference_solves g 0).1 0 1 d.val) x).2.1 = 0
  rw [CoulombAction.reference_rows g 0]
  change g.frame.dirac _ (fun y => (field g d.val y).2.1) x = 0
  rw [show (fun y => (field g d.val y).2.1) = fun _ => (0 : Spinor) from funext hd]
  simpa only [zero_smul] using ContactSpinConnection.dirac_complex_smul g.frame
    (g.frame.components 0) (s := fun _ => 0) contMDiff_const 0 x

theorem real_hessian_injective (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ) (hμ : 0 < μ)
    (L : U →L[ℝ] C n) (hL : LinearMap.range L.toLinearMap = B n) (inj : Function.Injective L)
    (x : U) (hx : L x = fixedCenter g hn r) :
    Function.Injective (fderiv ℝ (fderiv ℝ (fun y => physicalAction g h n (r,L y) + μ*trialHeight g n (L y))) x) := by
  let A := spatialOperator g n
  let P := (K n).orthogonalProjectionOnto
  have mem (y : U) : L y ∈ B n := hL ▸ (L.toLinearMap.mem_range_self y)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let d := L v
  let y := A d + μ • (P d : C n)
  have hy : y ∈ B n := (B n).add_mem (spatialOperator_fixed g n d (mem v))
    ((B n).smul_mem μ (P d).property.2)
  obtain ⟨w,hw⟩ := hL.symm ▸ hy
  have zero : ∀ z : U, ⟪y,L z⟫ = 0 := by
    intro z
    have eqn := penalized_fixed_hessian g h hn r μ L mem x hx v z
    rw [hv] at eqn
    change 0 = _ at eqn
    change ⟪A d+μ • (P d : C n),L z⟫ = 0
    rw [inner_add_left,real_inner_smul_left,← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact eqn.symm
  have yz : y = 0 := inner_self_eq_zero.mp (by simpa only [show L w = y from hw] using zero w)
  have py := congrArg P yz
  change P (A d + μ • (P d : C n)) = P 0 at py
  rw [map_add,map_smul,projection_spatialOperator,zero_add,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    map_zero] at py
  have pd := (smul_eq_zero.mp py).resolve_left hμ.ne'
  change A d + μ • (P d : C n) = 0 at yz
  rw [pd,Submodule.coe_zero,smul_zero,add_zero] at yz
  have dk : d ∈ K n := ⟨congrArg Subtype.val yz,mem v⟩
  have eqn := (K n).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,dk⟩
  exact inj ((congrArg Subtype.val (eqn.symm.trans pd)).trans (map_zero L).symm)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
