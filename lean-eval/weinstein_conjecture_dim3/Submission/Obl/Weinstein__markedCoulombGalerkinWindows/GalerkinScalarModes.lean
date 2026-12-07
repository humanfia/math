-- Adapted from this LOT tree, o070/x0171 at deb4397, GalerkinScalarModes.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinSpatialCoordinates

/-! Based scalar primitives of the exact reference modes. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombGalerkin (Modes)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock reference_solves)
open MorseIndex MeasureTheory Module Set UniformSpace SpectralBands
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (n : ℕ)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "X" => exactSpace D S
local notation "e" => exactOrtho g n
local notation "origin" => Submission.Lib.CoulombGalerkin.origin I M
local notation "ref" => And.left (reference_solves g 0)
local notation "G" => GraphHilbert.testGraph (operator g ref 0 1)
local notation "Act" => graphAction g ref 0 1
local notation "Val" => graphValue g ref 0 1
local notation "oneScalar" => S (CoulombNullity.scalarTest g (contMDiff_const (c := (1:ℝ))))

def scalarCoordinate : Modes (finrank ℝ (X n)) →ₗ[ℝ] (M → ℝ) where
  toFun z x := (field g (potentialLift g n ((e).symm z)) x).2.2
  map_add' u v := by funext x; simp
  map_smul' r u := by funext x; simp

theorem scalar_mean_pair (v : Domain g) :
    ⟪oneScalar,v⟫ = ∫ x, (field g v x).2.2 ∂g.vol := by
  rw [inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [fiberPair_apply]
  change variationPair (0,0,1) (field g v x) = _
  simp [variationPair,realPair]

theorem basedPart_mean (v : Domain g) :
    (∫ x, (field g (GaugePrimitive.basedPart g ref 0 1 v) x).2.2 ∂g.vol) = 0 := by
  letI : CompleteSpace (Act).range := (hessian_closed_range g ref 0 1).2.completeSpace_coe
  let k : Domain g := oneScalar
  let u := GaugePrimitive.basedPart g ref 0 1 v
  have value : Val (G k) = smoothAsLp g k := (graphValue_test g ref 0 1 k).trans (physicalEquiv_coe g k)
  have act : Act (G k) = 0 := by
    rw [graphAction_test]
    change physicalEquiv g ((↑((D).op k)) : L2 g) = 0
    rw [show (D).op k = 0 from CoulombGrading.ref_constant g]
    simp
  have cok : smoothAsLp g k ∈ (Act).rangeᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨y,rfl⟩
    rw [← value]
    change ⟪Act y,Val (G k)⟫ = 0
    exact (physical_graph_green g ref 0 1 y (G k)).trans (by rw [act,inner_zero_right])
  have proj := GaugePrimitive.basedPart_projection g ref 0 1 v
  have ort : smoothAsLp g u ∈ (Act).rangeᗮᗮ := (Act).rangeᗮ.starProjection_apply_eq_zero_iff.mp proj
  have hi := (Submodule.mem_orthogonal _ _).mp ort _ cok
  rw [← physicalEquiv_coe,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe] at hi
  exact (scalar_mean_pair g u).symm.trans hi

theorem scalarCoordinate_mean (z : Modes (finrank ℝ (X n))) :
    (∫ x, scalarCoordinate g n z x ∂g.vol) = 0 := by
  obtain ⟨v,_,_,eqn⟩ := potentialLift_preimage g n ((e).symm z)
  change (∫ x, (field g (potentialLift g n ((e).symm z)) x).2.2 ∂g.vol) = 0
  rw [eqn]
  exact basedPart_mean g v

theorem scalarCoordinate_metric (u v : Modes (finrank ℝ (X n))) :
    ⟪u,v⟫ = ∫ x, ∑ j, g.frame.deriv j (scalarCoordinate g n u) x *
      g.frame.deriv j (scalarCoordinate g n v) x ∂g.vol := by
  rw [← (e).symm.inner_map_map u v]
  change ⟪((e).symm u).val,((e).symm v).val⟫ = _
  rw [inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [potentialLift_field g n ((e).symm u) x,potentialLift_field g n ((e).symm v) x,fiberPair_apply]
  simp [variationPair,realPair,scalarCoordinate]

theorem scalar_band :
    ((space (D) n).map (field g) : Submodule ℝ (M → Variation)) =
      SpectralBands.band g 0 origin 0 {z | |z| ≤ n} := by
  rw [← VariationHilbert.band_map g (origin_smooth (I := I) (M := M)),TrialColumns.reference_eq]
  rfl

variable [ConnectedSpace M]

theorem scalarCoordinate_range : range (scalarCoordinate g n) = Submission.Lib.CoulombGalerkin.scalarModes g n := by
  let ker := ShiftedHessian.kernelTest g ref 0 1
  ext f
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨?_,scalarCoordinate_mean g n z⟩
    change _ ∈ SpectralBands.band g 0 origin 0 {t | |t| ≤ n}
    rw [← scalar_band g n]
    obtain ⟨v,vscalar,_,eqn⟩ := potentialLift_preimage g n ((e).symm z)
    have hk : ker (smoothAsLp g v) ∈ space (D) n := Submodule.subset_span ⟨(0:ℝ),by simp,by
      change (D).op (ker _) = (0:ℝ) • ker _
      rw [zero_smul]
      exact ShiftedHessian.kernelTest_action g ref 0 1 (smoothAsLp g v)⟩
    have hv := (mem_scalarSpace (D) (S) n v).mp vscalar
    refine ⟨S (potentialLift g n ((e).symm z)),CoulombGrading.ref_invariant g n _ ?_,rfl⟩
    rw [eqn]
    exact (space (D) n).sub_mem hv.1 hk
  · rintro ⟨hb,mean⟩
    change (fun x => ((0 : Fin 3 → ℝ),(0 : Spinor),f x)) ∈ SpectralBands.band g 0 origin 0 {t | |t| ≤ n} at hb
    rw [← scalar_band g n] at hb
    obtain ⟨v,vm,vf⟩ := hb
    have scalar : S v = v := by
      apply field_injective g
      funext x
      change (0,0,(field g v x).2.2) = (field g v x)
      rw [congrFun vf x]
    let z : X n := ⟨(D).op v,v,(mem_scalarSpace (D) (S) n v).mpr ⟨vm,scalar⟩,rfl⟩
    let w := S (potentialLift g n z)
    have pure : S (v-w) = v-w := by rw [map_sub,scalar,CoulombAction.scalar_idem g]
    have eq0 : (D).op (v-w) = 0 := by rw [map_sub,potentialLift_action]; exact sub_self _
    obtain ⟨k,hk⟩ := CoulombGrading.ref_constants g (v-w) pure eq0
    have mv : ⟪oneScalar,v⟫ = 0 := by rw [scalar_mean_pair,vf]; exact mean
    have mw : ⟪oneScalar,w⟫ = 0 := by
      rw [scalar_mean_pair]
      change (∫ x, (field g (potentialLift g n z) x).2.2 ∂g.vol) = 0
      have got := scalarCoordinate_mean g n (e z)
      simpa only [scalarCoordinate,LinearMap.coe_mk,AddHom.coe_mk,LinearIsometryEquiv.symm_apply_apply] using got
    have same : v-w = 0 := inner_self_eq_zero.mp (calc
      ⟪v-w,v-w⟫ = ⟪k • oneScalar,v-w⟫ := congrArg (fun y => ⟪y,v-w⟫) hk
      _ = 0 := by rw [real_inner_smul_left,inner_sub_right,mv,mw,sub_zero,mul_zero])
    refine ⟨e z,?_⟩
    funext x
    change (field g (potentialLift g n ((e).symm (e z))) x).2.2 = f x
    rw [(e).symm_apply_apply]
    exact (congrArg (fun d => (field g d x).2.2) (sub_eq_zero.mp same).symm).trans
      (congrArg (fun t : Variation => t.2.2) (congrFun vf x))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
