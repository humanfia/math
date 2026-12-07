-- Adapted from this LOT tree, o070/x0171 at deb4397, GaugeTestIdentity.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugeTestIdentity.lean.
-- Adapted from this LOT tree, o060/x0156 at 8f62d8d, GaugeTestIdentity.lean.
-- Adapted from this LOT tree, o058/x0147 at 7a7615f, GaugeTestIdentity.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeSpectrum
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhaseHorizontal
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.WeakGauge

/-! # The infinitesimal gauge identity for the spatial monopole residual -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombAction

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombAction

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock connectionForm connection_components)
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (physical_inner_pair)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Set MeasureTheory UniformSpace Filter Function HessianGradient SpectralBands
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "R" => monopoleResidual g h₀ 0
local notation "S" => onSmooth g scalarBlock

theorem residual_test_pair (d e : Domain g) (s : ℝ) :
    ⟪R (G d,s),smoothAsLp g e⟫ =
      ∫ x, variationPair (sliceResidual g (u := referenceConfig g h) 0 (field g d) s x) (field g e x) ∂g.vol := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [monopoleResidual_test g h₀ 0 d s,smoothAsLp_ae g e] with x hx he
  rw [hx,he,physical_inner_pair]

/-- The three physical rows on a scalar-free translated test section. -/
theorem spatial_residual_rows (d : Domain g) (sp : ∀ x, (field g d x).2.2 = 0) (s : ℝ) (x : M) :
    sliceResidual g (u := referenceConfig g h) 0 (field g d) s x =
      (fun j => g.frame.curl (fun y => (field g d y).1) x j - moment j (field g d x).2.1 / 2 + s * g.frame.components a x j,
       g.frame.dirac (fun y j => g.frame.components h y j + (field g d y).1 j) (fun y => (field g d y).2.1) x,
       g.frame.divergence (fun y => (field g d y).1) x) := by
  have hdir := (reference_solves g h).2.2.1 x
  change g.frame.dirac (g.frame.components h) (fun _ => (0 : Spinor)) x = 0 at hdir
  have hm (j : Fin 3) : moment j 0 = 0 := by simp [moment,realPair]
  simp only [sliceResidual,referenceConfig,zero_smul,smul_zero,zero_add,hm,sub_zero,hdir,sp,
    Complex.ofReal_zero,mul_zero,map_zero,add_zero,← spinPair_value,zero_apply]
  refine Prod.ext ?_ rfl
  funext j
  change _ - g.frame.deriv j (fun _ => (0:ℝ)) x = _
  simp [Frame.deriv]
  exact sub_zero _

theorem residual_scalar (d : Domain g) (sp : ∀ x, (field g d x).2.2 = 0)
    (div : ∀ x, (field g (A d) x).2.2 = 0) (v : Domain g) (s : ℝ) :
    ⟪R (G d,s),smoothAsLp g (S v)⟫ = 0 := by
  rw [residual_test_pair]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [spatial_residual_rows g h d sp]
  have hz := div x
  rw [reference_rows] at hz
  change g.frame.divergence (fun y => (field g d y).1) x = 0 at hz
  change variationPair (_,_,_) (0,0,(field g v x).2.2) = 0
  simp [variationPair,realPair,hz]

/-- The spinor part of an infinitesimal gauge change with a fixed smooth scalar. -/
def phaseTest (v d : Domain g) : Domain g := ofSmooth g
  ((gaugePart.contDiff.contMDiff.comp (field_smooth g v)).smul
    (HessianGradient.phase.contDiff.contMDiff.comp (field_smooth g d)))

theorem phaseTest_field (v d : Domain g) (x : M) : field g (phaseTest g v d) x =
    (0,(field g v x).2.2 • (Complex.I • (field g d x).2.1),0) := by
  change ((field g v x).2.2 • (0:Fin 3 → ℝ),_,(field g v x).2.2 • (0:ℝ)) = _
  simp only [smul_zero]
  rfl

private theorem scalar_action (v : Domain g) (x : M) : field g (A (S v)) x =
    (fun j => -g.frame.deriv j (fun y => (field g v y).2.2) x,0,0) := by
  rw [reference_rows]
  have dir := (reference_solves g h).2.2.1 x
  change g.frame.dirac (g.frame.components h) (fun _ => (0 : Spinor)) x = 0 at dir
  change (fun j => g.frame.curl (fun _ => (0:Fin 3 → ℝ)) x j - _,g.frame.dirac _ (fun _ => (0:Spinor)) x,
    g.frame.divergence (fun _ => (0:Fin 3 → ℝ)) x) = _
  change (fun j => g.frame.curl (fun _ => (0:Fin 3 → ℝ)) x j - g.frame.deriv j (fun y => (field g v y).2.2) x,_,_) = _
  simp [dir,Frame.curl,Frame.divergence,Frame.deriv]
  constructor
  · funext j
    let e : ℝ := g.frame.deriv j (fun y => (field g v y).2.2) x
    change (0:ℝ)-0-e = -e
    exact (congrArg (fun t : ℝ => t-e) (sub_self (0:ℝ))).trans (zero_sub e)
  · change ∑ _ : Fin 3, ((0:ℝ)-0) = 0; simp

-- The smoothness of the spinor moments uses the same bilinear expression as
-- o042 GaugeResidual.lean, where its helper is private.
private theorem moment_smooth {ψ : M → Spinor} (hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => moment j (ψ x)) := by
  let L := ((-Complex.I) • cliffL j).restrictScalars ℝ
  have hm (x : M) : moment j (ψ x) = spinPair (L (ψ x)) (ψ x) := by
    rw [spinPair_value,moment]
    change realPair _ _ = realPair ((-Complex.I) • cliffL j (ψ x)) _
    rw [cliffL_apply]
  simp_rw [hm]
  exact spinPair_smooth (L.contDiff.contMDiff.comp hψ) hψ

/-- Every smooth spatial field satisfies the gauge identity, including fields
that are only approximately stationary. -/
theorem gauge_test_identity (d v : Domain g) (sp : ∀ x, (field g d x).2.2 = 0) (s : ℝ) :
    ⟪R (G d,s),smoothAsLp g (A (S v))⟫ + ⟪R (G d,s),smoothAsLp g (phaseTest g v d)⟫ = 0 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let φ := fun x => (field g v x).2.2
  let b := fun x => (field g d x).1
  let ψ := fun x => (field g d x).2.1
  let F := g.frame.curl b
  let α := g.frame.components a
  let μ := fun x j => moment j (ψ x)
  let B := fun x j => g.frame.components h x j + b x j
  have hb := contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp (field_smooth g d))
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := gaugePart.contDiff.contMDiff.comp (field_smooth g v)
  have hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ ψ := spinPart.contDiff.contMDiff.comp (field_smooth g d)
  have hF (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => F y j) := HessianEnergy.smooth_curl_coefficients g.frame hb j
  have hα (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => α y j) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)
  have hμ (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => μ y j) := moment_smooth hψ j
  have divF (x : M) : g.frame.divergence F x = 0 := by
    simpa only [connection_components] using framed_divergence_curl_zero g (connectionForm g d) x
  let div := fun (P : M → Fin 3 → ℝ) (x : M) => g.frame.divergence (fun y j => φ y * P y j) x
  have intF : Integrable (div F) g.vol := framed_divergence_integrable g (fun y j => φ y * F y j) (fun j => hφ.mul (hF j))
  have intα : Integrable (div α) g.vol := framed_divergence_integrable g (fun y j => φ y * α y j) (fun j => hφ.mul (hα j))
  have intμ : Integrable (div μ) g.vol := framed_divergence_integrable g (fun y j => φ y * μ y j) (fun j => hφ.mul (hμ j))
  have val : (∫ x, -(div F x) - s * div α x + (1/2:ℝ) * div μ x ∂g.vol) = 0 := by
    rw [integral_add (f := fun x => -(div F x) - s*div α x) (intF.neg.sub (intα.const_mul _)) (intμ.const_mul _),
      integral_sub (f := fun x => -div F x) (g := fun x => s * div α x) intF.neg (intα.const_mul _),integral_neg,integral_const_mul,integral_const_mul]
    dsimp only [div]
    rw [framed_integral_divergence g (fun y j => φ y * F y j) (fun j => hφ.mul (hF j)),
      framed_integral_divergence g (fun y j => φ y * α y j) (fun j => hφ.mul (hα j)),framed_integral_divergence g (fun y j => φ y * μ y j) (fun j => hφ.mul (hμ j))]
    ring
  rw [← inner_add_right,← map_add,residual_test_pair]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans val
  rw [spatial_residual_rows g h d sp,map_add,Pi.add_apply,scalar_action,phaseTest_field]
  change variationPair (fun j => F x j - μ x j / 2 + s*α x j,g.frame.dirac B ψ x,_)
    ((fun j => -g.frame.deriv j φ x,0,0) + (0,φ x • (Complex.I • ψ x),0)) = _
  dsimp only [div]
  rw [frame_divergence_mul g.frame hφ hF,frame_divergence_mul g.frame hφ hα,
    frame_divergence_mul g.frame hφ hμ,divF,show g.frame.divergence α x = 0 from framed_contact_divergence_zero g x,
    show g.frame.divergence μ x = _ from (dirac_phase_component g.frame B hψ x).symm]
  simp only [variationPair,Prod.fst_add,Prod.snd_add,Pi.add_apply,Pi.zero_apply,add_zero,zero_add,
    mul_zero,← spinPair_value,map_smul,smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

/-- The entire smooth monopole residual annihilates every measured based
gauge column at a spatial trial, at every coupling. -/
theorem residual_horizontal (d : Domain g) (sp : ∀ x, (field g d x).2.2 = 0)
    (s : ℝ) (v : Domain g) :
    ⟪R (G d,s), smoothAsLp g (A (S v)) +
      GaugePrimitive.phaseMap g h₀ 0 1 (smoothAsL4 g d) (smoothAsLp g (A (S v)))⟫ = 0 := by
  apply GaugePrimitive.horizontal g h₀ 0 1 S (scalar_idem g)
    (GaugeModes.square_commutes (scalar_symm g) (operator_symmetric g h₀ 0 1)
      (GaugeModes.scalar_square g (reference_solves g h))) d _ _ v
  intro w
  rw [GaugePrimitive.phase_test_eq g h₀ 0 1 w d (phaseTest g w d) (phaseTest_field g w d)]
  exact gauge_test_identity g h d w sp s

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombAction
