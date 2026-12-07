import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.ColumnInitial
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.StrongInitial
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.KernelBridge
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.LocalizedRows

/-! # The initial value of a chart-weighted physical heat row -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [IsFiniteMeasure g.vol]

/-- The representative of the initial row in the spin Hilbert space. -/
def initialSpinSection (χ : C(M,ℝ)) (v : C(M,Fiber)) : C(M,SpinHilbert) :=
  ⟨fun x => χ x • spinProjection (v x), χ.continuous.smul (spinProjection.continuous.comp v.continuous)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The initial value of each chart row represents chart multiplication of the projected
physical eigenvector. -/
theorem initialSpinSection_toLp {r s : ℝ} {u : Configuration I M} (m : Modes g r u s)
    (i : m.carrier) (χ : C(M,ℝ)) :
    ContinuousMap.toLp 2 g.vol ℝ (initialSpinSection χ (HeatColumns.representative m i)) =
      weightedSpin g χ (spinMode g m i) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol
    (initialSpinSection χ (HeatColumns.representative m i)),
    weightedSpin_apply g χ (spinMode g m i), spinMode_repr g m i] with x hx hw hs
  rw [hx,hw,hs]
  rfl

/-- On a single chart, testing the centered columns against a physical section converges
in the spin L² space, including at centers where the chart weight vanishes. -/
theorem weighted_test_row_initial (i : Fin c.size)
    (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (κ : ContDiffBump (0:HeatSpace))
    {b : ℝ} (hb : b ≤ 1) (χ : C(M,ℝ)) (hχ : tsupport ⇑χ ⊆ c.chart i '' ball 0 b)
    (hκ : ∀ p ∈ ball (0:BoxSpace) b,
      MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box)
    (v : C(M,Fiber)) (Y : ℝ → C(M,SpinHilbert))
    (hY : ∀ t, 0 < t → ∀ x z, ⟪z,Y t x⟫ =
      χ x * testedColumn g i P F κ ((c.chart i).symm x) z.ofLp
        (fun y => (spinProjection (v y)).ofLp) t) :
    Tendsto (fun t => ContinuousMap.toLp 2 g.vol ℝ (Y t)) (𝓝[>] 0)
      (𝓝 (ContinuousMap.toLp 2 g.vol ℝ (initialSpinSection χ v))) := by
  let ξ (x : M) := (spinProjection (v x)).ofLp
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toContinuousLinearMap
  have hξ : Continuous ξ := L.continuous.comp (spinProjection.continuous.comp v.continuous)
  have hin (x : M) (hx : χ x ≠ 0) : x ∈ c.chart i '' ball 0 b :=
    hχ (subset_tsupport _ hx)
  have hpbox {p : BoxSpace} (hp : p ∈ ball 0 b) : p ∈ box := box_ball ▸ ball_subset_ball hb hp
  have hinv {p : BoxSpace} (hp : p ∈ ball 0 b) : (c.chart i).symm (c.chart i p) = p :=
    (c.chart i).left_inv (c.smooth i p (box_in_double (hpbox hp))).1
  have hpair (x : M) (z : SpinHilbert) : Tendsto (fun t => ⟪z,Y t x⟫)
      (𝓝[>] 0) (𝓝 ⟪z,initialSpinSection χ v x⟫) := by
    change Tendsto _ _ (𝓝 ⟪z,χ x • spinProjection (v x)⟫)
    rw [real_inner_smul_right,spin_inner]
    by_cases hx : χ x = 0
    · rw [hx,zero_mul]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hY t ht x z,hx,zero_mul]
    · obtain ⟨p,hp,rfl⟩ := hin x hx
      have h := (testedColumn_initial P κ g i F (hpbox hp) (hκ p hp) z.ofLp hξ).const_mul (χ (c.chart i p))
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hY t ht _ z,hinv hp]
  have hpoint (x : M) : Tendsto (fun t => Y t x) (𝓝[>] 0) (𝓝 (initialSpinSection χ v x)) := by
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => (hpair x (spinBasis j)).smul
      (tendsto_const_nhds (x := spinBasis j)))
    simpa only [spinBasis.sum_repr'] using hsum
  obtain ⟨C,hC,hB⟩ := testedColumn_uniform_bound g F hξ
  apply toLp_initial g.vol Y (initialSpinSection χ v) hpoint (C := ‖χ‖*C*‖L‖)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  intro x
  let z := Y t x
  have hinner : |⟪z,Y t x⟫| ≤ (‖χ‖*C*‖L‖)*‖z‖ := by
    rw [hY t ht.1 x z,abs_mul]
    by_cases hx : χ x = 0
    · rw [hx,abs_zero,zero_mul]
      positivity
    · obtain ⟨p,hp,hp'⟩ := hin x hx
      have htest := hB i p (hpbox hp) P κ (hκ p hp) t ht.1 ht.2 z.ofLp
      rw [← hp',hinv hp]
      have hnorm : ‖z.ofLp‖ ≤ ‖L‖*‖z‖ := L.le_opNorm z
      calc
        _ ≤ ‖χ‖ * (C * ‖z.ofLp‖) := mul_le_mul (χ.norm_coe_le_norm _) htest (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖χ‖ * (C * (‖L‖*‖z‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hC) (norm_nonneg _)
        _ = _ := by ring
  change |⟪z,z⟫| ≤ _ at hinner
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at hinner
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    positivity
  · exact le_of_mul_le_mul_right hinner (norm_pos_iff.mpr hz)

/-- Testing a physical row discards the one-form and scalar summands. -/
theorem rowMap_inner_fiber (T : SpinEnd) (b : Fiber) (z : SpinHilbert) :
    ⟪z,rowMap T b⟫ = realPair (T z.ofLp) (spinProjection b).ofLp := by
  change ⟪z,(columnMap T).adjoint b⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(0 : EuclideanSpace ℝ (Fin 3)),b.fst⟫ +
    (⟪WithLp.toLp 2 (T z.ofLp),b.snd.fst⟫ + ⟪(0:ℝ),b.snd.snd⟫) = _
  simp only [inner_zero_left,zero_add,add_zero]
  exact spin_inner ..

variable [SecondCountableTopology M]

/-- The adjoint physical rows of the centered weighted heat matrix start at the actual
chart-weighted spin projection of each physical eigenmode. -/
theorem weighted_matrix_row_initial {r s : ℝ} {u : Configuration I M} (m : Modes g r u s)
    (j : m.carrier) (i : Fin c.size)
    (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (κ : ContDiffBump (0:HeatSpace))
    {b : ℝ} (hb : b ≤ 1) (χ : C(M,ℝ)) (hχ : tsupport ⇑χ ⊆ c.chart i '' ball 0 b)
    (hκ : ∀ p ∈ ball (0:BoxSpace) b,
      MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box)
    (K : ℝ → C(M × M,SpinEnd)) (hK : ∀ t, 0 < t → ∀ x y, K t (x,y) =
      χ x • cutoffKernel g.frame (c.chart i) P F κ t ((c.chart i).symm x) y) :
    Tendsto (fun t => ContinuousMap.toLp 2 g.vol ℝ
      (SpatialKernels.applyKernel g.vol (rowKernelMap M (K t)) (HeatColumns.representative m j)))
      (𝓝[>] 0) (𝓝 (weightedSpin g χ (spinMode g m j))) := by
  rw [← initialSpinSection_toLp g m j χ]
  apply weighted_test_row_initial g i P F κ hb χ hχ hκ (HeatColumns.representative m j)
  intro t ht x z
  let v := HeatColumns.representative m j
  let A := rowKernelMap M (K t)
  have hi : Integrable (fun y => A (x,y) (v y)) g.vol :=
    ((A.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
      v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  change ⟪z,∫ y, A (x,y) (v y) ∂g.vol⟫ = _
  rw [← integral_inner hi, testedColumn, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ⟪z,rowMap (K t (x,y)) (v y)⟫ = _
  rw [rowMap_inner_fiber,hK t ht]
  simp only [v,smul_apply,← spinPair_value,map_smul,smul_eq_mul]

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
