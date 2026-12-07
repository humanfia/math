-- Adapted from this LOT tree, o070/x0171 at deb4397, ActionDensity.lean.
-- Adapted from this LOT tree, o060/795133c at 795133c, ActionDensity.lean.
-- Adapted from this LOT tree, o060/x0157, b405255, ActionDensity.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialAction
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombRows
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeVelocity

/-! # The full Coulomb trial action on a smooth spatial field -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionConfinement

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves formTest)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open MeasureTheory SpectralBands HessianGradient UniformSpace
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert

-- Adapted from this LOT tree, o058/x0147 at 93e7fb6, EndpointAction.lean,
-- which adapted o028/x0139 at 28a70e1.
private theorem cubic_density (v : Variation) :
    fiberPair (SpatialCubic.spatialVariation v v) v =
      3 * fiberPair (SpatialCubic.spatialVariation v v) (v.1,0,0) := by
  simp only [SpatialCubic.spatialVariation_apply,fiberPair_apply,variationPair]
  norm_num [Fin.sum_univ_succ,cliff,realPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "Q" => testProduct g SpatialCubic.spatialVariation

/-- Spinorial Dirac pairing for the full connection, including the reference perturbation. -/
def diracTerm (v : Domain g) : ℝ :=
  ∫ x, realPair (g.frame.dirac (fun y j => g.frame.components h y j+(field g v y).1 j)
    (fun y => (field g v y).2.1) x) (field g v x).2.1 ∂g.vol

omit [I.Boundaryless] in
private theorem measured_inner (v w : Domain g) : ⟪smoothAsLp g v,smoothAsLp g w⟫ = ⟪v,w⟫ := by
  rw [← physicalEquiv_coe,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe]

omit [T2Space M] [I.Boundaryless] in
private theorem cubic_form (v : Domain g) : ⟪Q v v,v⟫ = 3*⟪Q v v,formTest g v⟫ := by
  rw [inner_eq,inner_eq]
  unfold l2Pair
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => cubic_density (field g v x))

omit [T2Space M] [I.Boundaryless] in
private theorem spin_equation (v : Domain g) (sp : ∀ y, (field g v y).2.2 = 0) :
    ⟪A v + Q v v,v-formTest g v⟫ = diracTerm g h v := by
  rw [inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  have hv : field g (v-formTest g v) x = (0,(field g v x).2.1,0) := by
    change ((field g v x).1-(field g v x).1,(field g v x).2.1-0,(field g v x).2.2-0) = _
    simp [sp]
  rw [hv,map_add]
  change fiberPair (field g (A v) x + SpatialCubic.spatialVariation (field g v x) (field g v x)) _ = _
  rw [CoulombAction.reference_rows,SpatialCubic.spatialVariation_apply]
  simp only [fiberPair_apply,variationPair,Prod.fst_add,Prod.snd_add,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_add,add_zero]
  have d := frame_dirac_perturb g.frame (g.frame.components h) (fun y => (field g v y).1)
    (fun y => (field g v y).2.1) 1 x
  simpa only [one_mul,one_smul] using congrArg (fun z => realPair z (field g v x).2.1) d.symm

private theorem pure_kinetic (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0) :
    ⟪A v,formTest g v⟫ = ⟪referenceHessian g (formTest g v),formTest g v⟫ := by
  rw [inner_eq,inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [CoulombAction.reference_rows,referenceHessian_blocks]
  have z : (fun y => (field g v y).2.2) = (fun _ => (0 : ℝ)) := funext sp
  rw [z]
  change fiberPair (_,_,_) ((field g v x).1,0,0) = fiberPair (_,_,_) ((field g v x).1,0,0)
  simp [fiberPair_apply,variationPair,realPair]
  rfl

omit [T2Space M] [I.Boundaryless] in
private theorem pure_coupling (v : Domain g) : ⟪couplingTest g,v⟫ = ⟪couplingTest g,formTest g v⟫ := by
  rw [inner_eq,inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change fiberPair (g.frame.components a x,0,0) (field g v x) =
    fiberPair (g.frame.components a x,0,0) ((field g v x).1,0,0)
  simp [fiberPair_apply,variationPair,realPair]

/-- The exact off-shell action is the magnetic helicity, the contact pairing,
and half the Dirac pairing for the original connection. -/
theorem smooth_action (s : ℝ) (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0) :
    CoulombAction.action g h₀ 0 s (G v) =
      (1/2:ℝ)*⟪referenceHessian g (formTest g v),formTest g v⟫ +
        s*⟪couplingTest g,formTest g v⟫ + (1/2:ℝ)*diracTerm g h v := by
  have spin := spin_equation g h v sp
  simp only [inner_add_left,inner_sub_right] at spin
  have cubic := cubic_form g v
  have column : couplingColumn g s = s • smoothAsLp g (couplingTest g) := rfl
  simp only [CoulombAction.action,GalerkinAction.energy,← SpatialCubic.spatial_measured,
    graphAction_test,graphValue_test,physicalEquiv_coe,column,real_inner_smul_left,measured_inner]
  rw [← pure_kinetic g h v sp,← pure_coupling g v]
  linarith only [spin,cubic]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionConfinement
