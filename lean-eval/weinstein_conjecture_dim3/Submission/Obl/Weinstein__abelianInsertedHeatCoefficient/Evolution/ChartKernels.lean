-- Adapted from this LOT tree, o008/x0024 at ccf3df7, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/ChartKernels.lean.
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.GaussianVolume
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpatialKernels

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ChartKernels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_open box_in_double)
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_in_chart framed_volume_finite chartVolume)
open MeasureTheory GaussianVolume Real Set Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

private theorem box_gaussian (x : BoxSpace) {W : ℝ} (hW : 0 < W) :
    let f := fun p : BoxSpace => density W ‖p-x‖
    Integrable f ∧ (∫ p, f p) ≤ GaussianVolume.constant * volume.real (closedBall (0:BoxSpace) 1) := by
  let v := (volume : Measure BoxSpace)
  let _ : v.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : Module.finrank ℝ BoxSpace = 3 := by simp [BoxSpace,Module.finrank_prod,Complex.finrank_real_complex]
  have hc := coordinate_sublevels v hd v 1 (by simp) 1 zero_lt_one x (fun p => ‖p-x‖) (fun _ => by simp)
  simp only [NNReal.coe_one,one_mul,one_pow,mul_one] at hc
  have h := normalized v (fun p => ‖p-x‖) (by fun_prop) (fun _ => norm_nonneg _) measureReal_nonneg hc hW
  exact ⟨h.1,h.2.2.1⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- A continuous nonnegative function supported in one frame chart and bounded
there by a Gaussian has uniformly bounded physical integral. -/
theorem chart_mass : ∃ C ≥ (1:ℝ), ∀ (i : Fin c.size) (x : BoxSpace) (W A : ℝ), 0 < W → 0 ≤ A →
    ∀ (f : M → ℝ), Continuous f → (∀ y, 0 ≤ f y) → (∀ y, y ∉ c.chart i '' box → f y = 0) →
    (∀ p ∈ box, f (c.chart i p) ≤ A*density W ‖p-x‖) → (∫ y, f y ∂g.vol) ≤ C*A := by
  choose D U hD hU using framed_volume_in_chart g
  let V := GaussianVolume.constant * volume.real (closedBall (0:BoxSpace) 1)
  let C := (∑ j, (U j:ℝ))*V
  have hV : 0 ≤ V := mul_nonneg constant_nonneg measureReal_nonneg
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro i x W A hW hA f hf hpos hzero hbound
  let e := c.chart i
  have he : AEMeasurable e (volume.restrict box) := (e.continuousOn.mono
    (fun p hp => (c.smooth i p (box_in_double hp)).1)).aemeasurable box_open.measurableSet
  obtain ⟨hi,hg⟩ := box_gaussian x hW
  have hib : Integrable (fun p => A*density W ‖p-x‖) (volume.restrict box) := (hi.const_mul A).restrict
  have hb : (fun p => f (e p)) ≤ᵐ[volume.restrict box] (fun p => A*density W ‖p-x‖) :=
    ae_restrict_of_forall_mem box_open.measurableSet hbound
  have hif : Integrable f (chartVolume e) := (integrable_map_measure hf.aestronglyMeasurable he).mpr
    (hib.mono' (hf.aestronglyMeasurable.comp_aemeasurable he) (hb.mono fun p hp => by
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hpos (e p))] using hp))
  have hchart := integral_mono_measure (hU i) (Filter.Eventually.of_forall hpos)
    (hif.smul_measure ENNReal.coe_ne_top)
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul] at hchart
  have hloc := integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => hpos (e p)) hib hb
  have hwide := integral_mono_measure (Measure.restrict_le_self (μ := (volume : Measure BoxSpace)) (s := box))
    (Filter.Eventually.of_forall fun p => mul_nonneg hA (density_nonneg hW.le ‖p-x‖)) (hi.const_mul A)
  simp only [integral_const_mul] at hwide hloc
  have hval : (∫ y, f y ∂chartVolume e) ≤ A*V := (integral_map he hf.aestronglyMeasurable).trans_le
    (hloc.trans (hwide.trans (mul_le_mul_of_nonneg_left hg hA)))
  have hU₁ : (U i : ℝ) ≤ ∑ j, (U j:ℝ) := Finset.single_le_sum (fun j _ => (U j).coe_nonneg) (Finset.mem_univ i)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine hchart.trans ((mul_le_mul_of_nonneg_left hval (U i).coe_nonneg).trans ?_)
  calc
    _ = ((U i:ℝ)*V)*A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hU₁ hV).trans (le_max_right 1 C)) hA

variable {V : Type*} [NormedAddCommGroup V]

/-- Each summand of the partitioned kernel is supported in one coordinate box
in both variables and obeys the common Gaussian upper estimate there. -/
structure LocalBound (c : BoxCover I M) (W A : ℝ) (K : Fin c.size → C(M × M,V)) : Prop where
  support : ∀ i x y, x ∉ c.chart i '' box ∨ y ∉ c.chart i '' box → K i (x,y) = 0
  gaussian : ∀ i, ∀ p ∈ box, ∀ q ∈ box, ‖K i (c.chart i p,c.chart i q)‖ ≤ A*density W ‖q-p‖

private def swap (f : C(M × M,V)) : C(M × M,V) := f.comp ⟨Prod.swap,continuous_swap⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] in
private theorem swap_bound {W A : ℝ} {K : Fin c.size → C(M × M,V)} (h : LocalBound c W A K) :
    LocalBound c W A (fun i => swap (K i)) where
  support i x y hxy := h.support i y x hxy.symm
  gaussian i p hp q hq := (h.gaussian i q hq p hp).trans_eq (by rw [norm_sub_rev])

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- Summing the chart cutoffs preserves the uniform row and column integral
estimates, and gives the squared row estimate with the scale factor W⁻³. -/
theorem integral_bounds : ∃ C ≥ (1:ℝ), ∀ (W A : ℝ), 0 < W → 0 ≤ A →
    ∀ (K : Fin c.size → C(M × M,V)), LocalBound c W A K →
    let k := fun x y => ∑ i, K i (x,y)
    (∀ x, (∫ y, ‖k x y‖ ∂g.vol) ≤ C*A) ∧ (∀ y, (∫ x, ‖k x y‖ ∂g.vol) ≤ C*A) ∧
    (∀ x, (∫ y, ‖k x y‖^2 ∂g.vol) ≤ C*A^2*(W^3)⁻¹) := by
  let _ := framed_volume_finite g
  obtain ⟨J,hJ,hchart⟩ := chart_mass g
  let n : ℝ := c.size
  let D := n*J
  let C := max 1 (max D (n*D))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD : D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hD' : n*D ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,le_max_left ..,?_⟩
  intro W A hW hA K hK
  have hrow (G : Fin c.size → C(M × M,V)) (hG : LocalBound c W A G) (x : M) :
      (∫ y, ‖∑ i, G i (x,y)‖ ∂g.vol) ≤ D*A := by
    have hcont (i : Fin c.size) : Continuous (fun y => ‖G i (x,y)‖) :=
      ((G i).continuous.comp (continuous_const.prodMk continuous_id)).norm
    have hi (i : Fin c.size) := (hcont i).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
    have hmass (i : Fin c.size) : (∫ y, ‖G i (x,y)‖ ∂g.vol) ≤ J*A := by
      by_cases hx : x ∈ c.chart i '' box
      · obtain ⟨p,hp,rfl⟩ := hx
        exact hchart i p W A hW hA _ (hcont i) (fun _ => norm_nonneg _)
          (fun y hy => by rw [hG.support i _ _ (Or.inr hy),norm_zero]) (hG.gaussian i p hp)
      · have hzero (y : M) : G i (x,y) = 0 := hG.support i x y (Or.inl hx)
        simpa only [hzero,norm_zero,integral_zero] using mul_nonneg (zero_le_one.trans hJ) hA
    have hm := integral_mono_of_nonneg (μ := g.vol) (Filter.Eventually.of_forall (fun y => norm_nonneg (∑ i, G i (x,y))))
      (integrable_finsetSum Finset.univ (fun i _ => hi i)) (Filter.Eventually.of_forall (fun y => norm_sum_le Finset.univ (fun i => G i (x,y))))
    rw [integral_finsetSum _ (fun i _ => hi i)] at hm
    have h := hm.trans (Finset.sum_le_sum fun i _ => hmass i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n,D,mul_assoc] using h
  have hscl : 0 ≤ (W^3)⁻¹ := by positivity
  have hsup (x y : M) : ‖∑ i, K i (x,y)‖ ≤ n*(A*(W^3)⁻¹) := by
    have hs (i : Fin c.size) : ‖K i (x,y)‖ ≤ A*(W^3)⁻¹ := by
      by_cases hx : x ∈ c.chart i '' box
      · by_cases hy : y ∈ c.chart i '' box
        · obtain ⟨p,hp,rfl⟩ := hx
          obtain ⟨q,hq,rfl⟩ := hy
          exact (hK.gaussian i p hp q hq).trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hscl (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) hA)
        · rw [hK.support i x y (Or.inr hy),norm_zero]; exact mul_nonneg hA hscl
      · rw [hK.support i x y (Or.inl hx),norm_zero]; exact mul_nonneg hA hscl
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,n] using
      (norm_sum_le Finset.univ (fun i => K i (x,y))).trans (Finset.sum_le_sum fun i _ => hs i)
  refine ⟨fun x => (hrow K hK x).trans (mul_le_mul_of_nonneg_right hD hA),
    fun y => (hrow _ (swap_bound hK) y).trans (mul_le_mul_of_nonneg_right hD hA),fun x => ?_⟩
  let f (y : M) := ‖∑ i, K i (x,y)‖
  have hc : Continuous f := (continuous_finsetSum _ (fun i _ => (K i).continuous.comp (continuous_const.prodMk continuous_id))).norm
  have hi := hc.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have h := integral_mono_of_nonneg (μ := g.vol) (Filter.Eventually.of_forall (fun y => sq_nonneg (f y)))
    (hi.const_mul (n*(A*(W^3)⁻¹))) (Filter.Eventually.of_forall fun y =>
      (sq (f y)).trans_le (mul_le_mul_of_nonneg_right (hsup x y) (norm_nonneg _)))
  rw [integral_const_mul] at h
  calc
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (hrow K hK x) (mul_nonneg hn (mul_nonneg hA hscl)))
    _ = (n*D)*A^2*(W^3)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' (sq_nonneg _)) hscl


variable {U Z ι κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Fintype κ]
  [SecondCountableTopology M] [IsFiniteMeasure g.vol]

universe w

/-- A finite system of Gaussian chart kernels has uniformly bounded operator
norm and squared Hilbert–Schmidt norm of order W⁻³, on the actual frame volume. -/
theorem physical_rows_uniform (b : OrthonormalBasis κ ℝ Z) :
    ∃ C ≥ (1:ℝ), ∀ (ι : Type w) (W A : ℝ), 0 < W → 0 ≤ A →
    ∀ (K : Fin c.size → C(M × M,U →L[ℝ] Z)), LocalBound c W A K →
    ∀ (v : ι → C(M,U)), Orthonormal ℝ (fun i => ContinuousMap.toLp 2 g.vol ℝ (v i)) →
    let z := fun i => ContinuousMap.toLp 2 g.vol ℝ (SpatialKernels.applyKernel g.vol (∑ j, K j) (v i))
    (∀ i, ‖z i‖ ≤ C*A) ∧ (∀ S : Finset ι, ∑ i ∈ S, ‖z i‖^2 ≤ C*A^2*(W^3)⁻¹) := by
  obtain ⟨J,hJ,hraw⟩ := integral_bounds (V := U →L[ℝ] Z) g
  let D := (Fintype.card κ:ℝ)*g.vol.real univ*J
  let C := max J D
  have hJC : J ≤ C := le_max_left .. 
  have hDC : D ≤ C := le_max_right ..
  refine ⟨C,hJ.trans hJC,?_⟩
  intro ι W A hW hA K hK v hv
  let T : C(M × M,U →L[ℝ] Z) := ∑ j, K j
  let z (i) := ContinuousMap.toLp 2 g.vol ℝ (SpatialKernels.applyKernel g.vol T (v i))
  have hT (x y : M) : T (x,y) = ∑ i, K i (x,y) := by simp [T]
  obtain ⟨hr,hc,hs⟩ := hraw W A hW hA K hK
  have hrow (x) : (∫ y, ‖T (x,y)‖ ∂g.vol) ≤ J*A := by simpa only [hT] using hr x
  have hcol (y) : (∫ x, ‖T (x,y)‖ ∂g.vol) ≤ J*A := by simpa only [hT] using hc y
  have hsq (x) : (∫ y, ‖T (x,y)‖^2 ∂g.vol) ≤ J*A^2*(W^3)⁻¹ := by simpa only [hT] using hs x
  have hJA := mul_nonneg (zero_le_one.trans hJ) hA
  constructor
  · intro i
    have ho := SpatialKernels.operator_bound g.vol g.vol T (fun p => ‖T p‖) T.continuous.norm (fun _ _ => le_rfl)
      (J*A) (J*A) hJA hrow hcol (v i)
    rw [hv.norm_eq_one i,one_pow,mul_one,← sq] at ho
    exact (le_of_sq_le_sq ho hJA).trans (mul_le_mul_of_nonneg_right hJC hA)
  · intro S
    have hb := SpatialKernels.hs_bound g.vol g.vol b T v hv S
    have hi := integral_mono_of_nonneg (μ := g.vol)
      (Filter.Eventually.of_forall (fun x => integral_nonneg (fun y => sq_nonneg ‖T (x,y)‖)))
      (integrable_const (J*A^2*(W^3)⁻¹)) (Filter.Eventually.of_forall hsq)
    rw [integral_const,smul_eq_mul] at hi
    refine hb.trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans ?_)
    calc
      _ = D*A^2*(W^3)⁻¹ := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (sq_nonneg A)) (by positivity)

/-- Gaussian row bounds for a specified indexing type. -/
theorem physical_rows (b : OrthonormalBasis κ ℝ Z) :
    ∃ C ≥ (1:ℝ), ∀ (W A : ℝ), 0 < W → 0 ≤ A →
    ∀ (K : Fin c.size → C(M × M,U →L[ℝ] Z)), LocalBound c W A K →
    ∀ (v : ι → C(M,U)), Orthonormal ℝ (fun i => ContinuousMap.toLp 2 g.vol ℝ (v i)) →
    let z := fun i => ContinuousMap.toLp 2 g.vol ℝ (SpatialKernels.applyKernel g.vol (∑ j, K j) (v i))
    (∀ i, ‖z i‖ ≤ C*A) ∧ (∀ S : Finset ι, ∑ i ∈ S, ‖z i‖^2 ≤ C*A^2*(W^3)⁻¹) := by
  obtain ⟨C,hC,h⟩ := physical_rows_uniform (U := U) g b
  exact ⟨C,hC,h ι⟩


end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ChartKernels
