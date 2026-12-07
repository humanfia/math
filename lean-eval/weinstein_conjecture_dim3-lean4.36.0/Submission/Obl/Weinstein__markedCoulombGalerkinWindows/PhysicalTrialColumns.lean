-- Adapted from this LOT tree, o070/x0171 at 343d6cf, PhysicalTrialColumns.lean.
-- Public column identities follow o060/x0156, PhysicalTrialColumns.lean at cae4817.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, PhysicalTrialColumns.lean.
-- Adapted from this LOT tree, o060/x0156 at 8f62d8d, PhysicalTrialColumns.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugeTestIdentity
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialProjections
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialAction

/-! # The physical finite Coulomb gradient and exact scalar gauge columns -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory UniformSpace HessianGradient MorseIndex SpectralBands Set
open scoped Manifold ContDiff Topology NNReal ENNReal RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "X" => exactSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

theorem scalar_column_reference (v : Domain g) : A (S v) = (D).op (S v) := by
  apply field_injective g
  rw [GaugeModes.scalar_image g (reference_solves g h),
    show field g ((D).op (S v)) = _ from GaugeModes.scalar_image g (reference_solves g 0) v]
  rfl

theorem no_scalar {v : Domain g} (hv : S v = 0) (x : M) : (field g v x).2.2 = 0 :=
  congrArg (fun w => (field g w x).2.2) hv

theorem residual_no_scalar (n : ℕ) (d : C n) (s : ℝ) (v : Domain g) :
    ⟪monopoleResidual g h₀ 0 (G d.val,s),smoothAsLp g (S v)⟫ = 0 := by
  obtain ⟨_,sp,div⟩ := (mem_spatialSpace D S n d.val).mp d.property
  apply CoulombAction.residual_scalar g h d.val (no_scalar g sp) _ v s
  intro x
  have hr := no_scalar g div x
  change (field g (operator g g₀ 0 1 d.val) x).2.2 = 0 at hr
  rw [CoulombAction.reference_rows g 0] at hr
  rw [CoulombAction.reference_rows g h]
  exact hr

/-- The finite flat gradient of the actual translated spatial action is the
adjoint restriction of the monopole residual, in the original grading basis. -/
theorem physical_trial_gradient (n : ℕ) (s : ℝ) (d : C n) :
    HasGradientAt (fun w => CoulombAction.action g h₀ 0 s (CoulombAction.lift g h₀ 0 (C n) w))
      ((j n).adjoint (monopoleResidual g h₀ 0 (G d.val,s))) d := by
  have eqn : CoulombAction.measured g (C n) = j n := by
    ext1 z
    exact (physicalEquiv_coe g z.val).symm
  rw [← eqn]
  exact CoulombAction.hasGradientAt_action g h₀ 0 (C n)
    (fun w => no_scalar g ((mem_spatialSpace D S n w.val).mp w.property).2.1) s d

/-- One fixed based scalar inverse works for every translated configuration.
Its gauge coordinate depends linearly on the current spinor. -/
def trialPhase (n : ℕ) (d : Domain g) : X n →L[ℝ] SectionL2 g :=
  (GaugePrimitive.phaseMap g g₀ 0 1 (smoothAsL4 g d)).comp (e n)

theorem trial_horizontal (n : ℕ) (d : C n) (s : ℝ) (z : X n) :
    let y := monopoleResidual g h₀ 0 (G d.val,s)
    ⟪y,e n z + trialPhase g n d.val z⟫ = 0 := by
  obtain ⟨v,hv,hz⟩ := z.property
  have fix := ((mem_scalarSpace D S n v).mp hv).2
  have ec : e n z = smoothAsLp g ((D).op (S v)) := (physicalEquiv_coe g z.val).trans
    (by rw [fix,hz])
  let y := monopoleResidual g h₀ 0 (G d.val,s)
  change ⟪y,e n z + GaugePrimitive.phaseMap g g₀ 0 1 (smoothAsL4 g d.val) (e n z)⟫ = 0
  rw [ec]
  apply GaugePrimitive.horizontal g g₀ 0 1 S (CoulombAction.scalar_idem g)
    (GaugeModes.square_commutes (CoulombAction.scalar_symm g) (D).symmetric
      (GaugeModes.scalar_square g (reference_solves g 0))) d.val y _ v
  intro w
  rw [GaugePrimitive.phase_test_eq g g₀ 0 1 w d.val (CoulombAction.phaseTest g w d.val)
    (CoulombAction.phaseTest_field g w d.val)]
  change ⟪y,smoothAsLp g ((D).op (S w))⟫ + ⟪y,smoothAsLp g (CoulombAction.phaseTest g w d.val)⟫ = 0
  rw [← scalar_column_reference g h w]
  exact CoulombAction.gauge_test_identity g h d.val w
    (no_scalar g ((mem_spatialSpace D S n d.val).mp d.property).2.1) s

private theorem phase_spatial (v w : Domain g) :
    S (CoulombAction.phaseTest g v w) = 0 ∧ S ((D).op (CoulombAction.phaseTest g v w)) = 0 := by
  let z := CoulombAction.phaseTest g v w
  have form : (fun x => (field g z x).1) = (0 : M → Fin 3 → ℝ) :=
    funext fun x => congrArg Prod.fst (CoulombAction.phaseTest_field g v w x)
  constructor
  · apply field_injective g
    funext x
    change ((0:Fin 3 → ℝ),(0:Spinor),(field g z x).2.2) = (0,0,0)
    rw [CoulombAction.phaseTest_field]
  · apply field_injective g
    funext x
    change ((0:Fin 3 → ℝ),(0:Spinor),(field g (operator g g₀ 0 1 z) x).2.2) = (0,0,0)
    rw [CoulombAction.reference_rows]
    change ((0:Fin 3 → ℝ),(0:Spinor),g.frame.divergence (fun y => (field g z y).1) x) = (0,0,0)
    rw [form]
    simp [Frame.divergence,Frame.deriv,mfderiv_const]
    exact Finset.sum_eq_zero (fun _ _ => sub_self (0:ℝ))

/-- Recover the actual smooth phase section using any preimage of an exact trial vector. -/
theorem phase_primitive_test (n : ℕ) (d v : Domain g) (z : X n) (eqn : (D).op v = z.val) :
    trialPhase g n d z = smoothAsLp g (CoulombAction.phaseTest g (GaugePrimitive.basedPart g g₀ 0 1 v) d) := by
  let b := GaugePrimitive.basedPart g g₀ 0 1 v
  have ec : e n z = smoothAsLp g ((D).op v) := (physicalEquiv_coe g z.val).trans (by rw [eqn])
  change GaugePrimitive.phaseMap g g₀ 0 1 (smoothAsL4 g d) (e n z) = _
  rw [ec]
  apply Lp.ext
  filter_upwards [GaugePrimitive.phaseMap_test_action g g₀ 0 1 v d,
    smoothAsLp_ae g (CoulombAction.phaseTest g b d)] with x hx htest
  apply hx.trans
  rw [htest,CoulombAction.phaseTest_field]

/-- Each phase of a finite exact source is the measured value of an actual
smooth purely spinorial section. Its unprojected value is horizontal. -/
theorem phase_column (n : ℕ) (d : Domain g) (z : X n) :
    ∃ w : Domain g, S w = 0 ∧ S ((D).op w) = 0 ∧ trialPhase g n d z = smoothAsLp g w := by
  obtain ⟨v,hv,eqn⟩ := z.property
  let b := GaugePrimitive.basedPart g g₀ 0 1 v
  exact ⟨CoulombAction.phaseTest g b d,(phase_spatial g b d).1,(phase_spatial g b d).2,
    phase_primitive_test g n d v z eqn⟩

theorem phase_projection (n : ℕ) (d : Domain g) (z : X n) :
    let p := trialPhase g n d z
    j n ((j n).adjoint p) = (windowRange F (space D n)).starProjection p := by
  obtain ⟨w,sp,div,eqn⟩ := phase_column g n d z
  change j n ((j n).adjoint (trialPhase g n d z)) = _
  rw [eqn,← physicalEquiv_coe]
  exact project_spatial_test D S F (CoulombAction.scalar_symm g) n (CoulombGrading.ref_invariant g n) w sp div

/-- A pure connection force pairs to zero with every based spinor phase. -/
theorem connection_phase (n : ℕ) (d : Domain g) (k : C n)
    (hk : ∀ x, (field g k.val x).2.1 = 0) (z : X n) : ⟪j n k,trialPhase g n d z⟫ = 0 := by
  obtain ⟨v,_,eqn⟩ := z.property
  have ec : e n z = smoothAsLp g (operator g g₀ 0 1 v) := (physicalEquiv_coe g z.val).trans
    (by change smoothAsLp g z.val = smoothAsLp g ((D).op v); rw [eqn])
  change ⟪F (k.val : L2 g),GaugePrimitive.phaseMap g g₀ 0 1 (smoothAsL4 g d) (e n z)⟫ = 0
  rw [physicalEquiv_coe,ec,MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [smoothAsLp_ae g k.val,GaugePrimitive.phaseMap_test_action g g₀ 0 1 v d] with x hx hz
  rw [hx,hz,Submission.Obl.Weinstein__irreducibleActionHalfArcs.physical_inner_pair]
  simp [variationPair,realPair,hk x]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
