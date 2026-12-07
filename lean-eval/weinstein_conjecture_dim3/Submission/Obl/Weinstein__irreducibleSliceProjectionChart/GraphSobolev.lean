-- Adapted from this LOT tree, o008/x0017 at 4866f50, GraphSobolev.lean.
import Mathlib.MeasureTheory.Function.Holder
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ShrunkCover
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PhysicalFredholm

/-! # The fourth-power Sobolev embedding of the physical Hessian graph -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne box_in_double box_open box_ball)
open MeasureTheory Set Metric UniformSpace SpectralBands HessianGradient ChartGaugeGradient BandSampling
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The Sobolev estimate for any smooth variation in the unperturbed frame.
No spectral window, connection or solution enters its constant. -/
theorem frame_fourth_power : ∃ C ≥ (0 : ℝ), ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    (∫ x, ‖v x‖^4 ∂g.vol) ≤ C*(∫ x, mass v x + kinetic g.frame 0 v x ∂g.vol)^2 := by
  obtain ⟨ρ,hρ,J,hJ,small⟩ := LocalSobolev.shrunk_integral g
  obtain ⟨S,hS,localBound⟩ := LocalSobolev.interior_sobolev (W := Variation) hρ.1 hρ.2
  obtain ⟨B,hB,covect⟩ := cover_covectors c g.frame
  obtain ⟨T,hT,compare⟩ := CoverIntegration.cover_integral_comparison g
  let K := 1+18*B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  refine ⟨J*c.size*S*(K*T)^2,by positivity,?_⟩
  intro v hv
  let Z := fun x => mass v x+kinetic g.frame 0 v x
  have hz : Continuous Z := (mass_continuous hv.continuous).add (kinetic_continuous g.frame 0 hv)
  have hz₀ (x) : 0 ≤ Z x := add_nonneg (fiberPair_nonneg _) (kinetic_nonneg ..)
  have htot := (compare Z hz hz₀).2
  have hchart (i : Fin c.size) : (∫ p in ball 0 ρ, ‖v (c.chart i p)‖^4) ≤ S*((K*T)*∫ x, Z x ∂g.vol)^2 := by
    let V := v ∘ c.chart i
    have hV : ContDiffOn ℝ 1 V wideBox := fun p hp =>
      (((hv _).comp p (c.smooth i p (ball_subset_closedBall hp)).2.1).contDiffAt.of_le (by simp)).contDiffWithinAt
    apply (localBound V hV).trans
    apply mul_le_mul_of_nonneg_left _ hS
    apply pow_le_pow_left₀ (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have comp := CoverIntegration.chart_integrable i hz
    have hwide : closedBall (0:BoxSpace) 1 ⊆ wideBox := closedBall_subset_ball (by norm_num)
    have hi : IntegrableOn (fun p => ‖V p‖^2+‖fderiv ℝ V p‖^2) box :=
      ((((hV.continuousOn.norm.pow 2).add ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).norm.pow 2)).mono hwide).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (box_ball ▸ ball_subset_closedBall)
    have bound : (∫ p in box, ‖V p‖^2+‖fderiv ℝ V p‖^2) ≤ K*∫ p in box, Z (c.chart i p) := by
      rw [← integral_const_mul]
      apply integral_mono_ae hi (comp.const_mul K)
      apply ae_restrict_of_forall_mem box_open.measurableSet
      intro p hp
      have zeroPot : ‖pullOne I (c.chart i) (0:OneForm I (M := M)) p - fderiv ℝ (fun _ : BoxSpace => (0:ℝ)) p‖ ≤ 0 := by
        change ‖(0 : TangentSpace I (c.chart i p) →L[ℝ] ℝ).comp _ - _‖ ≤ 0
        simp
        apply ContinuousLinearMap.ext
        intro w
        rfl
      have der := coordinate_deriv_bound g.frame 0 (c.smooth i p (box_in_double hp)).2.1 hv
        (differentiableAt_const (c := (0:ℝ))) (zero_le_one.trans hB)
        (fun j => covect i j p (box_in_double hp)) le_rfl zeroPot
      have hg : gauged (fun _ => 0) (v ∘ c.chart i) = V := by
        funext y
        simp [gauged,rotor,turn_apply,V]
      rw [hg] at der
      simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at der
      change ‖fderiv ℝ V p‖^2 ≤ 18*B^2*kinetic g.frame 0 v (c.chart i p) at der
      have massbd := norm_sq_le_metric (V p)
      change ‖V p‖^2 ≤ mass v (c.chart i p) at massbd
      dsimp only [K,Z]
      nlinarith only [massbd,der,kinetic_nonneg g.frame 0 v (c.chart i p),
        mul_nonneg (sq_nonneg B) (fiberPair_nonneg (v (c.chart i p)))]
    apply bound.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (Finset.single_le_sum (fun j _ => integral_nonneg (fun p => hz₀ (c.chart j p))) (Finset.mem_univ i)).trans htot
  have start := small _ (hv.continuous.norm.pow 4) (fun x => pow_nonneg (norm_nonneg (v x)) 4)
  apply start.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hchart i
  calc
    _ ≤ J*∑ _i : Fin c.size, (S*((K*T)*∫ x, Z x ∂g.vol)^2) := mul_le_mul_of_nonneg_left hsum hJ
    _ = _ := by simp [Z]; ring

variable [T2Space M] [I.Boundaryless] {u : Configuration I M}
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

theorem graph_fourth_power : ∃ C ≥ (0:ℝ), ∀ v : Domain g,
    (∫ x, ‖field g v x‖^4 ∂g.vol) ≤ C*(‖v‖^2+‖operator g hu r t v‖^2)^2 := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨S,hS,sob⟩ := frame_fourth_power g
  obtain ⟨B,hB,kin⟩ := graph_energy_bound g hu r t
  refine ⟨S*(1+B)^2,by positivity,?_⟩
  intro v
  let F := field g v
  have hF := field_smooth g v
  have hm := (mass_continuous hF.continuous).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hk := (kinetic_continuous g.frame 0 hF).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have he := sob F hF
  rw [integral_add hm hk,show (∫ x, mass F x ∂g.vol) = ‖v‖^2 from (norm_sq_eq g v).symm] at he
  apply he.trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hS
  apply pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (integral_nonneg fun x => kinetic_nonneg ..))
  have e := kin v
  nlinarith only [e,sq_nonneg ‖operator g hu r t v‖]

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

/-- Smooth variations evaluated in L⁴ with their original product norm. -/
def smoothAsL4 : Domain g →ₗ[ℝ] Lp Variation 4 g.vol :=
  (ContinuousMap.toLp 4 g.vol ℝ).toLinearMap.comp
    (show Domain g →ₗ[ℝ] C(M,Variation) from
    { toFun := fun v => ⟨field g v,(field_smooth g v).continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem smoothAsL4_ae (v : Domain g) : (fun x => smoothAsL4 g v x) =ᵐ[g.vol] field g v :=
  ContinuousMap.coeFn_toLp g.vol ⟨field g v,(field_smooth g v).continuous⟩

/-- Evaluation of the smooth graph core is bounded in the L⁴ norm. -/
def graphTestL4 : GraphHilbert.Domain (operator g hu r t) →L[ℝ] Lp Variation 4 g.vol :=
  ((smoothAsL4 g).comp (GraphHilbert.value _).toLinearMap).mkContinuousOfExistsBound (by
    obtain ⟨C,hC,bound⟩ := graph_fourth_power g hu r t
    let K := 1+C
    have hK : 1 ≤ K := by dsimp [K]; linarith
    refine ⟨K,fun v => ?_⟩
    let w := GraphHilbert.value (operator g hu r t) v
    change ‖smoothAsL4 g w‖ ≤ K*‖v‖
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg (zero_le_one.trans hK) (norm_nonneg _))
    have hp : ‖smoothAsL4 g w‖^4 = ∫ x, ‖field g w x‖^4 ∂g.vol := by
      change lpNorm (fun x => smoothAsL4 g w x) (4:ℝ≥0∞) g.vol ^ 4 = _
      apply (LocalSobolev.lpNorm_pow (μ := g.vol) (Lp.aestronglyMeasurable (smoothAsL4 g w)) (by decide : 4 ≠ 0)).trans
      exact integral_congr_ae ((smoothAsL4_ae g w).mono fun _ hx => congrArg (fun z => ‖z‖^4) hx)
    rw [hp]
    apply (bound w).trans
    rw [show ‖w‖^2+‖operator g hu r t w‖^2 = ‖v‖^2 from (GraphHilbert.norm_sq _ v).symm,mul_pow,← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show C ≤ K from le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hK (by decide : 4 ≠ 0)))

/-- Evaluation extends continuously from smooth tests to the whole closed
graph, with the same physical field represented in L⁴. -/
def graphL4 : GraphHilbert.Space (operator g hu r t) →L[ℝ] Lp Variation 4 g.vol :=
  (graphTestL4 g hu r t).extend Completion.toComplL

theorem graphL4_test (v : Domain g) :
    graphL4 g hu r t (GraphHilbert.testGraph _ v) = smoothAsL4 g v :=
  ContinuousLinearMap.extend_eq _ Completion.denseRange_coe (Completion.isUniformInducing_coe _) _

local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0),← ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0),← ENNReal.coe_add]
    norm_num

/-- Every fixed bilinear operation on the fibers extends to a continuous
bilinear operation from two graph sections into the physical measured space. -/
def graphBilinear (B : Variation →L[ℝ] Variation →L[ℝ] Submission.Lib.FramedHessianL2.Fiber) :
    GraphHilbert.Space (operator g hu r t) →L[ℝ]
      GraphHilbert.Space (operator g hu r t) →L[ℝ] Submission.Lib.FramedHessianL2.SectionL2 g :=
  (B.holderL g.vol 4 4 2).bilinearComp (graphL4 g hu r t) (graphL4 g hu r t)

theorem graphBilinear_test (B : Variation →L[ℝ] Variation →L[ℝ] Submission.Lib.FramedHessianL2.Fiber)
    (v w : Domain g) :
    (fun x => graphBilinear g hu r t B (GraphHilbert.testGraph _ v) (GraphHilbert.testGraph _ w) x) =ᵐ[g.vol]
      fun x => B (field g v x) (field g w x) := by
  change ⇑(B.holder 2 (graphL4 g hu r t (GraphHilbert.testGraph _ v)) (graphL4 g hu r t (GraphHilbert.testGraph _ w))) =ᵐ[g.vol] _
  rw [graphL4_test,graphL4_test]
  filter_upwards [B.coeFn_holder (r := 2) (smoothAsL4 g v) (smoothAsL4 g w),smoothAsL4_ae g v,smoothAsL4_ae g w] with x hx hv hw
  exact hx.trans (congrArg₂ (fun v w => B v w) hv hw)

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
