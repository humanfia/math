import Submission.Obl.Weinstein__chargeBoundInFixedGrading.UnitaryGauge

/-! # A uniformly bounded gauge for the actual solution curvature -/

-- The coframe estimates below are adapted from the private lemmas in
-- o015, Weinstein__framedPrimitivePairing/PairingBounds.lean.

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

private theorem bound_on_boxes {ι V : Type*} [Finite ι] [SeminormedAddCommGroup V]
    (v : ι → BoxSpace → V) (hv : ∀ i, ContinuousOn (v i) (closedBall 0 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i p, p ∈ box → ‖v i p‖ ≤ A := by
  choose D hD using fun i ↦ (isCompact_closedBall (0 : BoxSpace) 2).exists_bound_of_continuousOn (hv i)
  obtain ⟨A,hA⟩ := Finite.bddAbove_range D
  exact ⟨max 0 A, le_max_left _ _, fun i p hp ↦
    ((hD i p (box_in_double hp)).trans (hA (mem_range_self i))).trans (le_max_right _ _)⟩

private theorem frame_chart_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i j p, p ∈ box → ‖pullOne I (c.chart i) (f.covec j) p‖ ≤ A := by
  let v (q : Fin c.size × Fin 3) := pullOne I (c.chart q.1) (f.covec q.2)
  obtain ⟨A,hA,hv⟩ := bound_on_boxes v (fun q p hp ↦
    (pullOne_smoothAt (f.covec q.2) (c.smooth q.1 p hp).2.1).continuousAt.continuousWithinAt)
  exact ⟨A,hA,fun i j ↦ hv (i,j)⟩

variable [T2Space M]

private theorem all_frame_entries (f : Frame I M)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    {x : M} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j, |f.magnetic F x j| ≤ B) :
    ∀ i j, |F x (f.vec i x) (f.vec j x)| ≤ B := by
  have h01 : |F x (f.vec 0 x) (f.vec 1 x)| ≤ B := hf 2
  have h12 : |F x (f.vec 1 x) (f.vec 2 x)| ≤ B := hf 0
  have h20 : |F x (f.vec 2 x) (f.vec 0 x)| ≤ B := hf 1
  have hr (i j : Fin 3) : |F x (f.vec i x) (f.vec j x)| = |F x (f.vec j x) (f.vec i x)| := by
    rw [Submission.Lib.ReebFlow.exteriorDerivative_skew hF x (f.vec i x) (f.vec j x), abs_neg]
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h01 | exact h12 | exact h20
    | exact (hr _ _).trans_le h01 | exact (hr _ _).trans_le h12 | exact (hr _ _).trans_le h20
    | simpa only [Submission.Lib.ReebFlow.exteriorDerivative_apply_self hF,abs_zero] using hB

private theorem form_in_chart_bound (c : BoxCover I M) (f : Frame I M)
    {A : ℝ} (hA : 0 ≤ A) (hcoord : ∀ i j p, p ∈ box → ‖pullOne I (c.chart i) (f.covec j) p‖ ≤ A)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    (i : Fin c.size) (p : BoxSpace) (hp : p ∈ box) {B : ℝ} (hB : 0 ≤ B)
    (hmag : ∀ j, |f.magnetic F (c.chart i p) j| ≤ B) :
    twoFormSize I (c.chart i) F p ≤ 9*A^2*B := by
  let x := c.chart i p
  let D : BoxSpace →L[ℝ] E := mfderiv IB I (c.chart i) p
  let T : E →L[ℝ] E →L[ℝ] ℝ := F x
  let u (j : Fin 3) := pullOne I (c.chart i) (f.covec j) p
  let X (j : Fin 3) : E := f.vec j x
  have hu (j : Fin 3) (v : BoxSpace) : |u j v| ≤ A*‖v‖ :=
    ((u j).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hcoord i j p hp) (norm_nonneg v))
  have hex (v : BoxSpace) : D v = ∑ j, u j v • X j := (f.expand x (D v)).symm
  have hT := all_frame_entries f hF hB hmag
  change ‖T.bilinearComp D D‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hcoeff (j k : Fin 3) : |u j v * u k w * T (X j) (X k)| ≤
      (A*‖v‖)*(A*‖w‖)*B := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hu _ _) (hu _ _) (abs_nonneg _) (by positivity)) (hT j k)
      (abs_nonneg _) (by positivity)
  have hvw : T (D v) (D w) = ∑ j, ∑ k, u j v * u k w * T (X j) (X k) := by
    rw [hex v,hex w]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  change |T (D v) (D w)| ≤ _
  rw [hvw]
  calc
    _ ≤ ∑ j, |∑ k, u j v * u k w * T (X j) (X k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, ∑ _k : Fin 3, (A*‖v‖)*(A*‖w‖)*B := Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hcoeff j k)
    _ = _ := by simp; ring

/-- A bound for the magnetic components gives a linearly bounded connection
in the unitary gauge orbit of the specified primitive, uniformly in the scale. -/
theorem bounded_potential_of_magnetic [CompactSpace M] [I.Boundaryless]
    (c : BoxCover I M) (f : Frame I M) {B : ℝ} (hB : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (r : ℝ) (A : OneForm I (M := M)) (F : TwoForm I (M := M)),
      1 ≤ r → IsExteriorDerivative I A F → (∀ x j, |f.magnetic F x j| ≤ B*r) →
      ∃ (P : OneForm I (M := M)) (z : M → ℂ), UnitaryGauge A P z ∧
        IsExteriorDerivative I P F ∧ PrimitiveBound I c P (U*r) := by
  obtain ⟨G,hG,hframe⟩ := frame_chart_bound c f
  obtain ⟨C,hC,hgauge⟩ := exists_bounded_unitary_gauge c
  let Z := 9*G^2*B
  let V := volume.real box
  let K := max 1 (max Z (V*Z))
  have hK : 1 ≤ K := le_max_left ..
  have hZK : Z ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hVK : V*Z ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C*(1+K), mul_nonneg hC.le (by linarith only [hK]), ?_⟩
  intro r A F hr hF hmag
  have hr₀ := zero_lt_one.trans_le hr
  have hKr := mul_pos (zero_lt_one.trans_le hK) hr₀
  have hsize i p (hp : p ∈ box) : twoFormSize I (c.chart i) F p ≤ Z*r := by
    simpa only [Z, mul_assoc] using form_in_chart_bound c f hG hframe hF i p hp
      (mul_nonneg hB hr₀.le) (hmag _)
  let : IsFiniteMeasure ((volume : Measure BoxSpace).restrict box) :=
    isFiniteMeasure_restrict.mpr ((measure_mono box_in_double).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  have hbounds : CurvatureBounds I c F (K*r) (K*r) := by
    intro i
    refine ⟨fun p hp ↦ (hsize i p hp).trans (mul_le_mul_of_nonneg_right hZK hr₀.le), ?_⟩
    have hnonneg (p : BoxSpace) : 0 ≤ twoFormSize I (c.chart i) F p := by
      let D : BoxSpace →L[ℝ] E := mfderiv IB I (c.chart i) p
      let form : E →L[ℝ] E →L[ℝ] ℝ := F (c.chart i p)
      exact norm_nonneg (form.bilinearComp D D)
    calc
      (∫ p in box, twoFormSize I (c.chart i) F p) ≤ ∫ _ : BoxSpace in box, Z*r :=
        integral_mono_of_nonneg (ae_of_all _ hnonneg) (integrable_const _)
        ((ae_restrict_mem box_open.measurableSet).mono fun p hp ↦ hsize i p hp)
      _ = (V*Z)*r := by
        rw [setIntegral_const, smul_eq_mul]
        exact (mul_assoc V Z r).symm
      _ ≤ K*r := mul_le_mul_of_nonneg_right hVK hr₀.le
  obtain ⟨P,z,hz,hPF,hP⟩ := hgauge A F _ _ hKr hKr hF hbounds
  have hpow : (K*r)^(2/3 : ℝ) * (K*r)^(1/3 : ℝ) = K*r := by
    rw [← Real.rpow_add hKr, show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one]
  refine ⟨P,z,hz,hPF,fun i p hp ↦ (hP i p hp).trans ?_⟩
  rw [hpow]
  nlinarith only [mul_nonneg hC.le (sub_nonneg.mpr hr)]

end
end Submission.Obl.Weinstein__chargeBoundInFixedGrading
