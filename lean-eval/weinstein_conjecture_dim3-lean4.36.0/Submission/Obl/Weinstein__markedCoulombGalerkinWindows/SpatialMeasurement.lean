-- Adapted from this LOT tree, o070/x0171 at deb4397, SpatialMeasurement.lean.
-- Adapted from this LOT tree, o060/795133c at 795133c, SpatialMeasurement.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, SpatialMeasurement.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MeasuredAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialRepresentation

/-! # Rescaling a finite Coulomb state into the physical stationary measurement -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)

/-- Undo the square-root spinor rescaling and translate the connection by the perturbation. -/
def fieldConfig (s : ℝ) (v : Domain g) : Configuration I M :=
  ⟨h+connectionForm g v,frameExterior g.frame (h+connectionForm g v),
    fun p => (Real.sqrt (2*s))⁻¹ • (field g v p).2.1⟩

omit [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem fieldConfig_smooth (s : ℝ) (v : Domain g) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (fieldConfig g h s v).spinor := by
  change ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => (Real.sqrt (2*s))⁻¹ • (field g v x).2.1)
  exact (((Real.sqrt (2*s))⁻¹ • spinPart) : Variation →L[ℝ] Spinor).contDiff.contMDiff.comp (field_smooth g v)

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem fieldConfig_curvature (s : ℝ) (v : Domain g) :
    IsExteriorDerivative I (fieldConfig g h s v).potential (fieldConfig g h s v).curvature :=
  frameExterior_derivative g.frame _

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem scaled_field {s : ℝ} (hs : 0 < s) (v : Domain g) (x : M) :
    Real.sqrt (2*s) • (fieldConfig g h s v).spinor x = (field g v x).2.1 := by
  change Real.sqrt (2*s) • ((Real.sqrt (2*s))⁻¹ • _) = _
  rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',one_smul]

/-- The physical spinor vanishes exactly on the fixed summand of the frozen representation. -/
theorem fieldConfig_fixed {s : ℝ} (hs : 0 < s) (n : ℕ) (x : C n) :
    (coordinates g n x).2 = 0 ↔ (fieldConfig g h s x.val).spinor = 0 := by
  change (finBasis ℂ (spinorTrial g n)).equivFun (spinorPart g n x) = 0 ↔ _
  rw [(finBasis ℂ (spinorTrial g n)).equivFun.map_eq_zero_iff]
  constructor
  · intro zero
    funext p
    have spin := congrArg (fun w : spinorTrial g n => w.val p) zero
    change (Real.sqrt (2*s))⁻¹ • (field g x.val p).2.1 = 0
    rw [show (field g x.val p).2.1 = 0 from spin,smul_zero]
  · intro zero
    apply Subtype.ext
    funext p
    change (field g x.val p).2.1 = 0
    rw [← scaled_field g h hs,zero,Pi.zero_apply,smul_zero]

/-- Both monopole rows in the physical configuration, including the exact spinor scale. -/
theorem fieldConfig_rows {s : ℝ} (hs : 0 < s) (v : Domain g)
    (sp : ∀ x, (field g v x).2.2 = 0) (x : M) :
    let u := fieldConfig g h s v
    sliceResidual g (u := referenceConfig g h) 0 (field g v) s x =
      (fun j => g.frame.magnetic u.curvature x j - s * (moment j (u.spinor x)-g.frame.components a x j)
        - g.frame.curl (g.frame.components h) x j,
       Real.sqrt (2*s) • g.frame.dirac (g.frame.components u.potential) u.spinor x,
       g.frame.divergence (fun y => (field g v y).1) x) := by
  intro u
  let α := Real.sqrt (2*s)
  have sc (y : M) : α • u.spinor y = (field g v y).2.1 := scaled_field g h hs v y
  have conn : g.frame.components u.potential = fun y j => g.frame.components h y j+(field g v y).1 j := by
    funext y j
    change g.frame.components h y j + g.frame.components (connectionForm g v) y j = _
    rw [connection_components]
  have mag (j : Fin 3) : g.frame.magnetic u.curvature x j =
      g.frame.curl (g.frame.components h) x j + g.frame.curl (fun y => (field g v y).1) x j := by
    rw [frame_magnetic_curl g.frame (fieldConfig_curvature g h s v)]
    have pot : u.potential = h+(1:ℝ) • connectionForm g v := by rw [one_smul]; rfl
    rw [pot,curl_add_smul,connection_components,one_mul]
  have spin : g.frame.dirac (fun y j => g.frame.components h y j+(field g v y).1 j) (fun y => (field g v y).2.1) x =
      α • g.frame.dirac (g.frame.components u.potential) u.spinor x := by
    rw [← dirac_const_smul (g.frame.components u.potential) α (fieldConfig_smooth g h s v) x,conn]
    exact congrArg (fun ψ => g.frame.dirac _ ψ x) (funext fun y => (sc y).symm)
  rw [CoulombAction.spatial_residual_rows g h v sp s x]
  apply Prod.ext
  · funext j
    change g.frame.curl _ x j - moment j (field g v x).2.1/2 + s*g.frame.components a x j =
      g.frame.magnetic u.curvature x j - _ - _
    have m := (congrArg (moment j) (sc x).symm).trans (moment_real_smul α (u.spinor x) j)
    rw [m,mag,show α^2 = 2*s from Real.sq_sqrt (by positivity)]
    ring
  · exact congrArg (fun ψ : Spinor => (ψ,g.frame.divergence (fun y => (field g v y).1) x)) spin

private theorem spin_sq_le {α : ℝ} (hα : 1 ≤ α) (ψ : Spinor) :
    ‖ψ‖^2 ≤ ‖(α • ψ).1‖^2 + ‖(α • ψ).2‖^2 := by
  have b : ‖ψ‖ ≤ ‖α • ψ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hα)]
    exact le_mul_of_one_le_left (norm_nonneg _) hα
  apply (pow_le_pow_left₀ (norm_nonneg _) b 2).trans
  rw [Prod.norm_def]
  rcases le_total ‖(α • ψ).1‖ ‖(α • ψ).2‖ with h|h
  · rw [max_eq_right h]
    linarith only [sq_nonneg ‖(α • ψ).1‖]
  · rw [max_eq_left h]
    linarith only [sq_nonneg ‖(α • ψ).2‖]

/-- At all the prescribed couplings the unweighted squared physical defect is
at most the squared Hilbert residual, with no cutoff-dependent multiplier. -/
theorem fieldConfig_defect {s : ℝ} (hs : 1 ≤ s) (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0) :
    let u := fieldConfig g h s v
    (∫ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖^2 +
      ∑ j, (g.frame.magnetic u.curvature x j - s*(moment j (u.spinor x)-g.frame.components a x j)
        - g.frame.curl (g.frame.components h) x j)^2 ∂g.vol) ≤ ‖monopoleResidual g h₀ 0 (G v,s)‖^2 := by
  intro u
  let y := monopoleResidual g h₀ 0 (G v,s)
  have mass : ‖y‖^2 = ∫ x, ‖y x‖^2 ∂g.vol := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    exact integral_congr_ae (.of_forall fun x => real_inner_self_eq_norm_sq _)
  change _ ≤ ‖y‖^2
  rw [mass]
  apply integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp y).aestronglyMeasurable).mp (Lp.memLp y))
  filter_upwards [monopoleResidual_test g h₀ 0 v s] with x hx
  change _ ≤ ‖monopoleResidual g h₀ 0 (G v,s) x‖^2
  rw [hx,physical_norm_sq,fieldConfig_rows g h (lt_of_lt_of_le zero_lt_one hs) v sp x,fiberPair_self]
  have hi : 1 ≤ Real.sqrt (2*s) := (Real.one_le_sqrt).mpr (by linarith)
  have hψ := spin_sq_le hi (g.frame.dirac (g.frame.components u.potential) u.spinor x)
  dsimp only [Prod.fst,Prod.snd]
  linarith only [hψ,sq_nonneg (g.frame.divergence (fun y => (field g v y).1) x)]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
