-- Adapted from this LOT tree, o058/x0147 at 7a7615f, GraphRellich.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, GraphRellich.lean.
-- Adapted from this LOT tree, o008/x0087 at 2551309, GraphRellich.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphSobolevPower
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.GraphSobolev

/-! # Compactness of the nonlinear topology of the Hessian graph -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function MeasureTheory UniformSpace SpectralBands Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

private theorem fourth_power_interpolate {M V : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup V] {μ : Measure M} [IsFiniteMeasure μ]
    {v : M → V} (hv : Continuous v) :
    (∫ x, ‖v x‖^4 ∂μ)^2 ≤ (∫ x, ‖v x‖^2 ∂μ) * ∫ x, ‖v x‖^6 ∂μ := by
  let f (n : ℕ) : C(M,ℝ) := ⟨fun x => ‖v x‖^n, hv.norm.pow n⟩
  let h (n : ℕ) := ContinuousMap.toLp 2 μ ℝ (f n)
  have gram (i j : ℕ) : inner ℝ (h i) (h j) = ∫ x, ‖v x‖^(i+j) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f i),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f j)] with x hi hj
    change inner ℝ (h i x) (h j x) = _
    change h i x = ‖v x‖^i at hi
    change h j x = ‖v x‖^j at hj
    rw [hi,hj,Real.inner_apply,pow_add,mul_comm]
  have hcs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (abs_real_inner_le_norm (h 1) (h 3))
  rwa [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    gram,gram,gram] at hcs

private theorem compact_of_interpolate {X Y W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (J : X →L[ℝ] Y) (L : X →L[ℝ] W) (hc : IsCompactOperator J) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x, ‖L x‖^8 ≤ C*‖J x‖^2*‖x‖^6) : IsCompactOperator L := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall L.toLinearMap zero_lt_one).mpr
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have near : ∀ᶠ b : ℝ in 𝓝 0, C*b^2*2^6 < ε^8 :=
    (show ContinuousAt (fun b : ℝ => C*b^2*2^6) 0 from by fun_prop).tendsto.eventually_lt_const (by simp; positivity)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨s,hs,hfin,cover⟩ := Metric.finite_approx_of_totallyBounded
    ((hc.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure) δ hδ
  let : Finite s := hfin.to_subtype
  choose u hu huJ using fun v : s => hs v.property
  refine ⟨range (fun v : s => L (u v)),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,htx⟩ := mem_iUnion₂.mp (cover (mem_image_of_mem J hx))
  let v : s := ⟨t,ht⟩
  refine mem_iUnion₂.mpr ⟨L (u v),mem_range_self v,?_⟩
  have dJ : ‖J (x - u v)‖ < δ := by
    rw [map_sub,show J (u v) = t from huJ v,← dist_eq_norm]
    exact htx
  have dx : ‖x - u v‖ ≤ 2 := by
    have h₁ : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have h₂ : ‖u v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hu v)
    linarith [norm_sub_le x (u v)]
  change dist (L x) (L (u v)) < ε
  rw [dist_eq_norm,← L.map_sub]
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 8 ≠ 0)).mp
  exact (bound _).trans_lt <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dx 6)
    (mul_nonneg hC (sq_nonneg _))).trans_lt (hsmall (by simpa only [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)] using dJ))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local instance rellichExponent : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

/-- Interpolation gives a quantitative modulus for the fourth-power norm in
terms of the measured norm, uniformly on graph balls. -/
theorem graph_interpolation :
    ∃ C ≥ (0 : ℝ), ∀ x, ‖graphL4 g hu r t x‖^8 ≤
      C * ‖graphValue g hu r t x‖^2 * ‖x‖^6 := by
  let A := operator g hu r t
  let L := graphL4 g hu r t
  let J := graphValue g hu r t
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨C,hC,bound⟩ := graph_sobolev_power g hu r t 3 (Or.inr rfl)
  refine ⟨C,hC, isClosed_property (GraphHilbert.dense_testGraph A)
    (isClosed_le (L.continuous.norm.pow 8) ((continuous_const.mul (J.continuous.norm.pow 2)).mul (continuous_norm.pow 6))) ?_⟩
  intro v
  let x := GraphHilbert.testGraph A v
  let f := field g v
  have hf := (field_smooth g v).continuous
  have h₄ : ‖L x‖^4 = ∫ y, ‖f y‖^4 ∂g.vol := by
    change ‖graphL4 g hu r t (GraphHilbert.testGraph A v)‖^4 = _
    rw [graphL4_test]
    change lpNorm (fun y => smoothAsL4 g v y) (4:ENNReal) g.vol ^ 4 = _
    apply (Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev.lpNorm_pow (μ := g.vol) (Lp.aestronglyMeasurable (smoothAsL4 g v)) (by decide : 4 ≠ 0)).trans
    exact integral_congr_ae ((smoothAsL4_ae g v).mono fun _ h => congrArg (fun z => ‖z‖^4) h)
  have jnorm : ‖J x‖ = ‖v‖ := by
    change ‖graphValue g hu r t (GraphHilbert.testGraph A v)‖ = _
    rw [graphValue_test, (physicalEquiv g).norm_map, Completion.norm_coe]
  have xnorm : ‖x‖^2 = ‖v‖^2 + ‖A v‖^2 := by
    rw [GraphHilbert.completed_norm_sq]
    simp [x]
  have hmass : (∫ y, ‖f y‖^2 ∂g.vol) ≤ ‖v‖^2 := by
    rw [norm_sq_eq]
    apply integral_mono ((hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((BandSampling.mass_continuous hf).integrable_of_hasCompactSupport (.of_compactSpace _))
    exact fun y => HessianGradient.norm_sq_le_metric (f y)
  have sixth : (∫ y, ‖f y‖^6 ∂g.vol) ≤ C*‖x‖^6 := by
    have h := bound v
    change (∫ y, ‖f y‖^6 ∂g.vol) ≤ C*(‖v‖^2 + ‖A v‖^2)^3 at h
    rwa [← xnorm,← pow_mul] at h
  change ‖L x‖^8 ≤ C * ‖J x‖^2 * ‖x‖^6
  rw [show (8 : ℕ) = 4*2 from rfl,pow_mul,h₄,jnorm]
  exact (fourth_power_interpolate (μ := g.vol) hf).trans <|
    (mul_le_mul hmass sixth (integral_nonneg fun _ => by positivity) (sq_nonneg _)).trans_eq (by ring)

/-- The graph embeds compactly in L⁴ on the three-manifold. In particular the
quadratic term of the physical residual is relatively compact on every graph ball. -/
theorem graphL4_compact : IsCompactOperator (graphL4 g hu r t) := by
  obtain ⟨C,hC,bound⟩ := graph_interpolation g hu r t
  exact compact_of_interpolate _ _ (physical_graph_compact g hu r t) hC bound

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert
