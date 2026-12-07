-- Adapted from this LOT tree, o070/x0171 at deb4397, ReferenceResidual.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, ReferenceResidual.lean.
-- Adapted from this LOT tree, o060/x0156 at 36e4749, ReferenceResidual.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombResidualTail
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphRellich

/-! # Monopole residuals in the cutoffs calibrated by the unperturbed reference -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter MeasureTheory UniformSpace HessianGradient MorseIndex
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "D" => CoulombGrading.reference g
local notation "A" => operator g (And.left hu) r 1
local notation "G" => GraphHilbert.testGraph A
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "J₀" => graphValue g g₀ 0 1
local notation "L₀" => graphL4 g g₀ 0 1
local notation "F" => physicalEquiv g

/-- The zeroth-order difference extends to the common measured Hilbert space.
Evaluating the extension on a smooth test returns the actual operator difference. -/
theorem measured_difference :
    ∃ k : SectionL2 g →L[ℝ] SectionL2 g, ∀ d : Domain g,
      k (smoothAsLp g d) = smoothAsLp g (A d - (D).op d) := by
  obtain ⟨C,hC,hb⟩ := CoulombGrading.path_bound g hu
  let K := (smoothAsLp g).comp (A-(D).op)
  let k := K.mkContinuous C (fun d => (norm_smoothAsLp g _).le.trans (hb 1 (right_mem_Icc.mpr zero_le_one) d))
  refine ⟨k.fromCompletion.comp (F).symm.toContinuousLinearEquiv.toContinuousLinearMap,fun d => ?_⟩
  change k.fromCompletion ((F).symm (smoothAsLp g d)) = _
  rw [← physicalEquiv_coe,(F).symm_apply_apply,ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun z : ℝ≥0 => (z:ℝ≥0∞)) h

set_option maxHeartbeats 1000000 in
/-- Subtracting the unperturbed principal operator leaves a compact set of
possible lower-order forces, including the translated connection term. -/
theorem compact_remainder (R : ℝ) {P : Set ℝ} (hp : IsCompact P) :
    ∃ K : Set (SectionL2 g), IsCompact K ∧ ∀ d : Domain g, ‖G₀ d‖ ≤ R → ∀ s ∈ P,
      monopoleResidual g hu.1 r (G d,s) - smoothAsLp g ((D).op d) ∈ K := by
  obtain ⟨k,hk⟩ := measured_difference g hu
  obtain ⟨U,hU,subU⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (J₀).toLinearMap) (physical_graph_compact g g₀ 0 1) R
  obtain ⟨V,hV,subV⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (L₀).toLinearMap)
    (Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert.graphL4_compact g g₀ 0 1) R
  let B := quadraticFiber.holderL g.vol 4 4 2
  let f (z : ℝ × SectionL2 g × Lp Variation 4 g.vol) :=
    k z.2.1 + couplingColumn g z.1 + B z.2.2 z.2.2
  have cf : Continuous f := ((k.continuous.comp continuous_snd.fst).add
    ((couplingColumn g).continuous.comp continuous_fst)).add
    ((B.continuous.comp continuous_snd.snd).clm_apply continuous_snd.snd)
  refine ⟨f '' (P ×ˢ (U ×ˢ V)),(hp.prod (hU.prod hV)).image cf,?_⟩
  intro d bd s hs
  have ball : G₀ d ∈ Metric.closedBall 0 R := by simpa only [Metric.mem_closedBall,dist_zero_right] using bd
  refine ⟨(s,J₀ (G₀ d),L₀ (G₀ d)),⟨hs,subU ⟨_,ball,rfl⟩,subV ⟨_,ball,rfl⟩⟩,?_⟩
  have ja := (graphValue_test g g₀ 0 1 d).trans (physicalEquiv_coe g d)
  have ta := (graphAction_test g hu.1 r 1 d).trans (physicalEquiv_coe g _)
  change k (J₀ (G₀ d)) + couplingColumn g s + B (L₀ (G₀ d)) (L₀ (G₀ d)) =
    graphAction g hu.1 r 1 (G d) + couplingColumn g s +
    B (graphL4 g hu.1 r 1 (G d)) (graphL4 g hu.1 r 1 (G d)) - smoothAsLp g ((D).op d)
  rw [ja,ta,hk d,(smoothAsLp g).map_sub,graphL4_test g g₀ 0 1 d,graphL4_test g hu.1 r 1 d]
  abel

theorem reference_bands_uniform {K : Set (SectionL2 g)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n y => (windowRange F (space D n)).starProjection y) id atTop K := by
  have mono : Monotone (space D) := by
    intro n m h
    apply Submodule.span_mono
    rintro v ⟨e,he,hv⟩
    exact ⟨e,(show |e| ≤ (n:ℝ) from he).trans (Nat.cast_le.mpr h),hv⟩
  have cover (i) : ∃ n, (D).resolution.vector i ∈ space D n := by
    obtain ⟨n,hn⟩ := exists_nat_ge |(D).resolution.value i|
    exact ⟨n,Submodule.subset_span ⟨_,hn,(D).resolution.eigen i⟩⟩
  exact compact_window (D).resolution F (space D) mono cover hK

/-- Uniform high-mode decay in the grading bands, even when the physical
residual uses a different reference connection. -/
theorem residual_on_reference_bands (R : ℝ) {P : Set ℝ} (hp : IsCompact P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ space D n, ‖G₀ d‖ ≤ R → ∀ s ∈ P,
      let y := monopoleResidual g hu.1 r (G d,s)
      ‖y - includeWindow F (space D n) ((includeWindow F (space D n)).adjoint y)‖ < ε := by
  obtain ⟨K,hK,inc⟩ := compact_remainder g hu R hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (reference_bands_uniform g hK) ε he] with n hn d hd bd s hs
  let y := monopoleResidual g hu.1 r (G d,s)
  let a := smoothAsLp g ((D).op d)
  let pr := (windowRange F (space D n)).starProjection
  have fix : pr a = a := Submodule.starProjection_eq_self_iff.mpr
    ⟨⟨(D).op d,preserves_band _ _ hd⟩,physicalEquiv_coe g _⟩
  have est : ‖(y-a)-pr (y-a)‖ < ε := by
    simpa only [id_eq,dist_eq_norm] using hn (y-a) (inc d bd s hs)
  rw [map_sub,fix,sub_sub_sub_cancel_right] at est
  simpa only [← projection_window] using est

/-- The whole residual, before either spatial projection, is bounded uniformly
on reference graph balls for parameters in any compact set. -/
theorem residual_bound (R : ℝ) {P : Set ℝ} (hp : IsCompact P) :
    ∃ B ≥ (0:ℝ), ∀ d : Domain g, ‖G₀ d‖ ≤ R → ∀ s ∈ P, ‖monopoleResidual g hu.1 r (G d,s)‖ ≤ B := by
  obtain ⟨K,hK,inc⟩ := compact_remainder g hu R hp
  obtain ⟨B,hb⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let T := graphAction g g₀ 0 1
  refine ⟨|B|+‖T‖*|R|,by positivity,?_⟩
  intro d bd s hs
  let y := monopoleResidual g hu.1 r (G d,s)
  have eqn : T (G₀ d) = smoothAsLp g ((D).op d) := (graphAction_test g g₀ 0 1 d).trans (physicalEquiv_coe g _)
  have hm : ‖y - T (G₀ d)‖ ≤ B := eqn ▸ hb _ (inc d bd s hs)
  calc ‖y‖ ≤ ‖y-T (G₀ d)‖ + ‖T (G₀ d)‖ := by simpa only [sub_add_cancel] using norm_add_le (y-T (G₀ d)) (T (G₀ d))
       _ ≤ |B|+‖T‖*|R| := add_le_add (hm.trans (le_abs_self B))
         ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd.trans (le_abs_self R)) (norm_nonneg T)))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
