import Submission.Obl.Weinstein__coulombMonopoleChartBounds.ChartIntegrals
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoordinateInterpolation
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ShrunkCover
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevProducts

/-! # The two Sobolev embeddings over the physical measure -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_ball box_in_double)
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev (shrunk_cover shrunk_integral compact_sobolev)
open MeasureTheory Set Metric Filter Function
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def cutField (b : ContDiffBump (0:BoxSpace)) (i : Fin c.size) (u : M → V) (p : BoxSpace) : V :=
  b p • u (c.chart i p)

omit [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutField_support {b : ContDiffBump (0:BoxSpace)} (hb : b.rOut < 1)
    (i : Fin c.size) (u : M → V) : tsupport (cutField b i u) ⊆ box := by
  exact (tsupport_smul_subset_left (b : BoxSpace → ℝ) (u ∘ c.chart i)).trans
    (b.tsupport_eq ▸ box_ball ▸ closedBall_subset_ball hb)

omit [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutField_smooth {b : ContDiffBump (0:BoxSpace)} (hb : b.rOut < 1)
    (i : Fin c.size) {u : M → V} (hu : ContMDiff I 𝓘(ℝ,V) ∞ u) : ContDiff ℝ ∞ (cutField b i u) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ box
  · exact b.contDiffAt.smul ((hu _).comp p (c.smooth i p (box_in_double hp)).2.1).contDiffAt
  · exact (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (cutField_support hb i u h)))

omit [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutField_compact {b : ContDiffBump (0:BoxSpace)} (hb : b.rOut < 1)
    (i : Fin c.size) (u : M → V) : HasCompactSupport (cutField b i u) :=
  (isCompact_closedBall (0:BoxSpace) 1).of_isClosed_subset (isClosed_tsupport _)
    ((cutField_support hb i u).trans (box_ball ▸ ball_subset_closedBall))

private theorem cutField_integral {b : ContDiffBump (0:BoxSpace)} (hb : b.rOut < 1)
    (i : Fin c.size) (m : ℕ) (U : ℕ → M → V) (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hu : UniformOrder g.frame g.vol m U) :
    ∃ D : ℝ, ∀ n, (∫ p, ‖iteratedFDeriv ℝ m (cutField b i (U n)) p‖^2) ≤ D := by
  let A (p : BoxSpace) := b p • ContinuousLinearMap.id ℝ V
  have hA (p : BoxSpace) : ContDiffAt ℝ ∞ A p := b.contDiffAt.smul contDiffAt_const
  obtain ⟨D,hD⟩ := (chartBound_coefficient g m i A (fun p _ => hA p) U hU hu).bound
  refine ⟨D,fun n => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box) (fun p hp => ?_)]
  · exact hD n
  · have hsub := (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := cutField b i (U n)) m).trans
        (cutField_support hb i _)
    rw [image_eq_zero_of_notMem_tsupport (fun hy => hp (hsub hy))]
    norm_num

local instance : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

set_option backward.isDefEq.respectTransparency true in
private def boxEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] BoxSpace :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [BoxSpace, Module.finrank_prod, Complex.finrank_real_complex])

set_option maxHeartbeats 800000 in
/-- Use the same cutoff on every member of a smaller finite cover. Its order-one
bound gives the fourth-power integral, and its order-two bound gives pointwise control. -/
theorem productEmbeddings [FiniteDimensional ℝ V] : ProductEmbeddings g.frame g.vol V := by
  constructor
  · intro U hU hu
    obtain ⟨ρ,hρ,J,hJ,compare⟩ := shrunk_integral g
    let b : ContDiffBump (0 : BoxSpace) := ⟨ρ,(ρ+1)/2,hρ.1,by linarith [hρ.2]⟩
    have hb : b.rOut < 1 := by dsimp [b]; linarith [hρ.2]
    obtain ⟨S,hS,sob⟩ := compact_sobolev (W := V)
    have hD (i : Fin c.size) := cutField_integral g hb i 1 U hU hu
    simp only [norm_iteratedFDeriv_one] at hD
    choose D hD using hD
    refine ⟨J * ∑ i, S * (D i)^2,fun n => ?_⟩
    apply (compare (fun x => ‖U n x‖^4) ((hU n).continuous.norm.pow 4) (fun _ => by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hJ
    apply Finset.sum_le_sum
    intro i _
    let f := cutField b i (U n)
    have hf := cutField_smooth hb i (hU n)
    have hc := cutField_compact hb i (U n)
    have hcont : Continuous (fun p => ‖f p‖^4) := hf.continuous.norm.pow 4
    have hcs : HasCompactSupport (fun p => ‖f p‖^4) :=
      hc.comp_left (g := fun v : V => ‖v‖^4) (by simp)
    have hi := hcont.integrable_of_hasCompactSupport (μ := volume) hcs
    calc
      _ = ∫ p in ball 0 ρ, ‖f p‖^4 := setIntegral_congr_fun isOpen_ball.measurableSet (fun p hp => by
        simp only [f,cutField,b.one_of_mem_closedBall (ball_subset_closedBall hp : p ∈ closedBall 0 ρ),one_smul])
      _ ≤ ∫ p, ‖f p‖^4 := integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => by positivity) hi
      _ ≤ _ := (sob f (hf.of_le (by simp)) ((cutField_support hb i _).trans
        (box_ball ▸ ball_subset_closedBall))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hD i n) 2) hS)
  · intro U hU hu
    obtain ⟨ρ,hρ,cover⟩ := shrunk_cover c
    let b : ContDiffBump (0 : BoxSpace) := ⟨ρ,(ρ+1)/2,hρ.1,by linarith [hρ.2]⟩
    have hb : b.rOut < 1 := by dsimp [b]; linarith [hρ.2]
    have d : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    obtain ⟨S,hS,sob⟩ := SobolevUniform.coordinate_sup_bound (W := V) boxEquiv (by rw [d]; decide)
      volume (ε := 1) zero_lt_one
    have hz (i : Fin c.size) := cutField_integral g hb i 0 U hU hu.1.1
    simp only [norm_iteratedFDeriv_zero] at hz
    choose A hA using hz
    choose D hD using fun i => cutField_integral g hb i 2 U hU hu
    let C (i : Fin c.size) := S * Real.sqrt (A i) + Real.sqrt (D i)
    obtain ⟨L,hL⟩ := Finite.bddAbove_range C
    refine ⟨L,fun n x => ?_⟩
    obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ i, c.chart i '' ball 0 ρ from cover ▸ mem_univ x)
    have h := sob (cutField b i (U n)) (cutField_smooth hb i (hU n)) (cutField_compact hb i _) p
    rw [show cutField b i (U n) p = U n (c.chart i p) by
      simp only [cutField,b.one_of_mem_closedBall (ball_subset_closedBall hp : p ∈ closedBall 0 ρ),one_smul],one_mul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hA i n)) hS)
      (Real.sqrt_le_sqrt (hD i n))).trans (hL (mem_range_self i)))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
