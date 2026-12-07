-- Adapted from this LOT tree, o008/x0024 at a1bfcad, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/SpatialKernels.lean.
import Mathlib

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpatialKernels

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Weighted scalar Cauchy–Schwarz on a finite compact measure space. -/
theorem weighted_square (w f : Y → ℝ) (hw : Continuous w) (hf : Continuous f)
    (hw₀ : ∀ y, 0 ≤ w y) (hf₀ : ∀ y, 0 ≤ f y) :
    (∫ y, w y*f y ∂ν)^2 ≤ (∫ y, w y ∂ν)*(∫ y, w y*(f y)^2 ∂ν) := by
  let a := fun y => sqrt (w y)
  let b := fun y => a y*f y
  have ha : Continuous a := hw.sqrt
  have hb : Continuous b := ha.mul hf
  have ha₀ (y) : 0 ≤ a y := sqrt_nonneg _
  have hb₀ (y) : 0 ≤ b y := mul_nonneg (ha₀ y) (hf₀ y)
  have hab (y) : a y*b y = w y*f y := by
    dsimp only [a,b]; rw [← mul_assoc,mul_self_sqrt (hw₀ y)]
  have ha₂ (y) : a y^(2:ℝ) = w y := by rw [rpow_two]; exact sq_sqrt (hw₀ y)
  have hb₂ (y) : b y^(2:ℝ) = w y*(f y)^2 := by
    dsimp only [b,a]; rw [rpow_two,mul_pow,sq_sqrt (hw₀ y)]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (f := a) (g := b) (Filter.Eventually.of_forall ha₀) (Filter.Eventually.of_forall hb₀)
    (ha.memLp_of_hasCompactSupport (.of_compactSpace _)) (hb.memLp_of_hasCompactSupport (.of_compactSpace _))
  simp only [hab,ha₂,hb₂,← sqrt_eq_rpow] at h
  have h₁ : 0 ≤ ∫ y, w y*f y ∂ν := integral_nonneg fun y => mul_nonneg (hw₀ y) (hf₀ y)
  have h₂ := (sq_le_sq₀ h₁ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mpr h
  rwa [mul_pow,sq_sqrt (integral_nonneg hw₀),sq_sqrt (integral_nonneg fun y => mul_nonneg (hw₀ y) (sq_nonneg _))] at h₂

/-- Uniform integral bounds in the two variables give the squared L² operator
estimate for a kernel with values in continuous linear maps. -/
theorem schur [SecondCountableTopologyEither X Y]
    {𝕜 U V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
    (K : X → Y → U →L[𝕜] V) (W : X × Y → ℝ) (hW : Continuous W)
    (hK : ∀ x y, ‖K x y‖ ≤ W (x,y)) (A B : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ x, (∫ y, W (x,y) ∂ν) ≤ A) (hcol : ∀ y, (∫ x, W (x,y) ∂μ) ≤ B)
    (v : Y → U) (hv : Continuous v) :
    (∫ x, ‖∫ y, K x y (v y) ∂ν‖^2 ∂μ) ≤ A*B*(∫ y, ‖v y‖^2 ∂ν) := by
  let F (p : X × Y) := W p * ‖v p.2‖^2
  have hF : Continuous F := hW.mul ((hv.comp continuous_snd).norm.pow 2)
  have hi := hF.integrable_of_hasCompactSupport (μ := μ.prod ν) (.of_compactSpace _)
  have hw₀ (x y) : 0 ≤ W (x,y) := (norm_nonneg _).trans (hK x y)
  have hline (x : X) : ‖∫ y, K x y (v y) ∂ν‖^2 ≤ A*(∫ y, F (x,y) ∂ν) := by
    have hw : Continuous (fun y : Y => W (x,y)) := hW.comp (continuous_const.prodMk continuous_id)
    have hmono := integral_mono_of_nonneg (μ := ν) (f := fun y => ‖K x y (v y)‖)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((hw.mul hv.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Filter.Eventually.of_forall fun y => ((K x y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)))
    have hb := (norm_integral_le_integral_norm _).trans hmono
    have hcs := weighted_square ν (fun y => W (x,y)) (fun y => ‖v y‖) hw hv.norm (hw₀ x) (fun _ => norm_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (hrow x) (integral_nonneg fun y => mul_nonneg (hw₀ x y) (sq_nonneg _))))
  have htot := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.integral_prod_left.const_mul A) (Filter.Eventually.of_forall hline)
  rw [integral_const_mul,integral_integral_swap hi] at htot
  have hswap (y : Y) : (∫ x, F (x,y) ∂μ) ≤ B*‖v y‖^2 := by
    dsimp only [F]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)
  have h := integral_mono_ae hi.integral_prod_right
    (((hv.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul B) (Filter.Eventually.of_forall hswap)
  rw [integral_const_mul] at h
  exact htot.trans ((mul_le_mul_of_nonneg_left h hA).trans_eq (mul_assoc ..).symm)

variable {U V ι κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopologyEither Y U] [SecondCountableTopologyEither Y V] [Fintype κ]

omit [CompleteSpace U] in
private theorem toLp_inner (v w : C(Y,U)) :
    inner ℝ (ContinuousMap.toLp 2 ν ℝ v) (ContinuousMap.toLp 2 ν ℝ w) =
      ∫ y, inner ℝ (v y) (w y) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp ν (p := 2) (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp ν (p := 2) (𝕜 := ℝ) w] with y hv hw
  rw [hv,hw]

omit [CompleteSpace U] in
theorem toLp_norm_sq (v : C(Y,U)) : ‖ContinuousMap.toLp 2 ν ℝ v‖^2 = ∫ y, ‖v y‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,toLp_inner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

omit [SecondCountableTopologyEither Y V] in
/-- Bessel's inequality applied to the adjoint kernel gives a squared row bound
for any finite family selected from a smooth orthonormal system. -/
theorem row_bessel (b : OrthonormalBasis κ ℝ V) (K : Y → U →L[ℝ] V) (hK : Continuous K)
    (v : ι → C(Y,U)) (hv : Orthonormal ℝ (fun i => ContinuousMap.toLp 2 ν ℝ (v i))) (S : Finset ι) :
    (∑ i ∈ S, ‖∫ y, K y (v i y) ∂ν‖^2) ≤ (Fintype.card κ:ℝ)*(∫ y, ‖K y‖^2 ∂ν) := by
  classical
  let z (i : ι) := ∫ y, K y (v i y) ∂ν
  let T := ContinuousMap.toLp (E := U) 2 ν ℝ
  let A (j : κ) : C(Y,U) :=
    ⟨fun y => (K y).adjoint (b j), (ContinuousLinearMap.adjoint.continuous.comp hK).clm_apply continuous_const⟩
  have he (i : ι) (j : κ) : inner ℝ (b j) (z i) = inner ℝ (T (v i)) (T (A j)) := by
    rw [toLp_inner,← integral_inner ((hK.clm_apply (v i).continuous).integrable_of_hasCompactSupport
      (μ := ν) (.of_compactSpace _)) (b j)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact ((K y).adjoint_inner_left (v i y) (b j)).symm.trans (real_inner_comm ..)
  have hA (j : κ) : ‖T (A j)‖^2 ≤ ∫ y, ‖K y‖^2 ∂ν := by
    rw [toLp_norm_sq]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hK.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    apply Filter.Eventually.of_forall
    intro y
    have hn := ((K y).adjoint.le_opNorm (b j)).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map,b.orthonormal.norm_eq_one,mul_one])
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  calc
    _ = ∑ i ∈ S, ∑ j : κ, ‖inner ℝ (b j) (z i)‖^2 := Finset.sum_congr rfl fun i _ => (b.sum_sq_norm_inner_right _).symm
    _ = ∑ j : κ, ∑ i ∈ S, ‖inner ℝ (T (v i)) (T (A j))‖^2 := by simp only [he]; rw [Finset.sum_comm]
    _ ≤ ∑ _j : κ, (∫ y, ‖K y‖^2 ∂ν) := Finset.sum_le_sum fun j _ => (hv.sum_inner_products_le (T (A j))).trans (hA j)
    _ = _ := by simp


variable [FirstCountableTopology X] [LocallyCompactSpace X] [SecondCountableTopologyEither X V]

/-- The continuous output section of an integral kernel at a fixed positive time. -/
def applyKernel (K : C(X × Y,U →L[ℝ] V)) (v : C(Y,U)) : C(X,V) where
  toFun x := ∫ y, K (x,y) (v y) ∂ν
  continuous_toFun := by
    have hc : Continuous (fun p : X × Y => K p (v p.2)) := K.continuous.clm_apply (v.continuous.comp continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν) (f := fun x y => K (x,y) (v y)) hc isCompact_univ

/-- Integrating a matrix kernel against one continuous input section depends
continuously and linearly on the kernel in the uniform norm. -/
def integrateKernel (v : C(Y,U)) : C(X × Y,U →L[ℝ] V) →L[ℝ] C(X,V) := by
  have hi (K : C(X × Y,U →L[ℝ] V)) (x : X) : Integrable (fun y => K (x,y) (v y)) ν :=
    (((K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply v.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  let L : C(X × Y,U →L[ℝ] V) →ₗ[ℝ] C(X,V) :=
    { toFun := fun K => applyKernel ν K v
      map_add' := fun K G => ContinuousMap.ext fun x => integral_add (hi K x) (hi G x)
      map_smul' := fun a K => ContinuousMap.ext fun x => integral_smul a (fun y => K (x,y) (v y)) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(X × Y,U →L[ℝ] V)) (F := C(X,V)) (σ := RingHom.id ℝ) L (ν.real univ * ‖v‖) ?_
  intro K
  apply ((L K).norm_le (by positivity)).mpr
  intro x
  have hb (y : Y) : ‖K (x,y) (v y)‖ ≤ ‖K‖*‖v‖ := ((K (x,y)).le_opNorm _).trans
    (mul_le_mul (K.norm_coe_le_norm _) (v.norm_coe_le_norm _) (norm_nonneg (v y)) (norm_nonneg K))
  have h := (norm_integral_le_integral_norm (μ := ν) (fun y => K (x,y) (v y))).trans
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
      (Filter.Eventually.of_forall hb))
  rw [integral_const,smul_eq_mul] at h
  exact h.trans_eq (by ring)

omit [MeasurableSpace X] [BorelSpace X] [CompleteSpace U] [CompleteSpace V] [SecondCountableTopologyEither Y U] [SecondCountableTopologyEither X V] in
theorem integrateKernel_apply (v : C(Y,U)) (K : C(X × Y,U →L[ℝ] V)) :
    integrateKernel ν v K = applyKernel ν K v := rfl

/-- The Hilbert–Schmidt row bound in the physical L² space follows from the
spatial integral of the squared operator norm of the kernel. -/
theorem hs_bound [SecondCountableTopologyEither X Y] (b : OrthonormalBasis κ ℝ V)
    (K : C(X × Y,U →L[ℝ] V)) (v : ι → C(Y,U))
    (hv : Orthonormal ℝ (fun i => ContinuousMap.toLp 2 ν ℝ (v i))) (S : Finset ι) :
    (∑ i ∈ S, ‖ContinuousMap.toLp 2 μ ℝ (applyKernel ν K (v i))‖^2) ≤
      (Fintype.card κ:ℝ)*(∫ x, ∫ y, ‖K (x,y)‖^2 ∂ν ∂μ) := by
  have hi (i) : Integrable (fun x => ‖applyKernel ν K (v i) x‖^2) μ :=
    ((applyKernel ν K (v i)).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := ((K.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ := μ.prod ν) (.of_compactSpace _)).integral_prod_left
  simp only [toLp_norm_sq]
  rw [← integral_finsetSum S (fun i _ => hi i),← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (hj.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  exact row_bessel ν b (fun y => K (x,y)) (K.continuous.comp (continuous_const.prodMk continuous_id)) v hv S

omit [CompleteSpace U] [CompleteSpace V] in
/-- The Schur estimate on actual L² representatives at a fixed parameter. -/
theorem operator_bound [SecondCountableTopologyEither X Y] (K : C(X × Y,U →L[ℝ] V))
    (W : X × Y → ℝ) (hW : Continuous W) (hK : ∀ x y, ‖K (x,y)‖ ≤ W (x,y)) (A B : ℝ) (hA : 0 ≤ A)
    (hrow : ∀ x, (∫ y, W (x,y) ∂ν) ≤ A) (hcol : ∀ y, (∫ x, W (x,y) ∂μ) ≤ B) (v : C(Y,U)) :
    ‖ContinuousMap.toLp 2 μ ℝ (applyKernel ν K v)‖^2 ≤ A*B*‖ContinuousMap.toLp 2 ν ℝ v‖^2 := by
  rw [toLp_norm_sq,toLp_norm_sq]
  exact schur μ ν (fun x y => K (x,y)) W hW hK A B hA hrow hcol v v.continuous


end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpatialKernels
