import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes
import Submission.Obl.Weinstein__framedPrimitivePairing.Magnetic

namespace Submission.Obl.Weinstein__framedPrimitivePairing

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

/-- A coordinate bound for a covector controls all of its coefficients in the
global frame. The constant depends only on the finite cover and the frame. -/
private theorem chart_frame_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (P : OneForm I (M := M)) L, 0 ≤ L → PrimitiveBound I c P L →
      ∀ x j, |f.components P x j| ≤ B*L := by
  let v (q : Fin c.size × Fin 3) : BoxSpace → BoxSpace :=
    VectorField.mpullback IB I (c.chart q.1) (f.vec q.2)
  have hc (q : Fin c.size × Fin 3) : ContinuousOn (v q) (closedBall 0 2) := by
    intro p hp
    obtain ⟨hp',he,he'⟩ := c.smooth q.1 p hp
    have hinv := chart_inverse_derivatives hp' he he'
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp
      (((f.vec q.2).contMDiff (c.chart q.1 p)).mpullback_vectorField_preimage he
        (.of_inverse hinv.1 hinv.2) (m := ∞) (by simp))).continuousAt.continuousWithinAt
  obtain ⟨B,hB,hv⟩ := bound_on_boxes v hc
  refine ⟨B,hB,?_⟩
  intro P L hL hP x j
  obtain ⟨i,p,hp,rfl⟩ := c.covers x
  have he : mfderiv IB I (c.chart i) p (v (i,j) p) = f.vec j (c.chart i p) :=
    ((chart_invertible (c.smooth i) hp).inverse_apply_eq.mp rfl).symm
  calc
    _ = ‖pullOne I (c.chart i) P p (v (i,j) p)‖ := congrArg abs (congrArg (P _) he.symm)
    _ ≤ ‖pullOne I (c.chart i) P p‖ * ‖v (i,j) p‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L*B := mul_le_mul (hP i p hp) (hv _ p hp) (norm_nonneg _) hL
    _ = _ := mul_comm .. 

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

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem integral_chart_bound [IsFiniteMeasure g.vol] {J : ℝ≥0}
    (hJ : coverVolume c ≤ (J : ℝ≥0∞) • g.vol)
    {W : M → ℝ} (hc : Continuous W) (hW : ∀ x, 0 ≤ W x) (i : Fin c.size)
    {K : ℝ} (hK : 0 ≤ K) {F : TwoForm I (M := M)}
    (hF : ∀ p ∈ box, twoFormSize I (c.chart i) F p ≤ K*W (c.chart i p)) :
    ∫ p in box, twoFormSize I (c.chart i) F p ≤ K * J * ∫ x, W x ∂g.vol := by
  let ν := volume.restrict box
  have hm : AEMeasurable (c.chart i) ν :=
    ((c.chart i).continuousOn.mono (fun p hp ↦ (c.smooth i p (box_in_double hp)).1)).aemeasurable
      box_open.measurableSet
  have hi := hc.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hij : chartVolume (c.chart i) ≤ (J : ℝ≥0∞) • g.vol :=
    (Finset.single_le_sum (fun j _ ↦ (bot_le : (⊥ : Measure M) ≤ chartVolume (c.chart j)))
      (Finset.mem_univ i)).trans hJ
  have hig := hi.smul_measure (c := (J : ℝ≥0∞)) ENNReal.coe_ne_top
  have him : Integrable (fun p ↦ W (c.chart i p)) ν :=
    (integrable_map_measure hc.aestronglyMeasurable hm).mp (hig.mono_measure hij)
  have hv := integral_mono_measure hij (Eventually.of_forall hW) hig
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at hv
  change ∫ x, W x ∂ν.map (c.chart i) ≤ _ at hv
  rw [integral_map hm hc.aestronglyMeasurable] at hv
  calc
    _ ≤ ∫ p in box, K*W (c.chart i p) := by
      apply integral_mono_of_nonneg (f := twoFormSize I (c.chart i) F)
        (Eventually.of_forall fun p ↦ (show 0 ≤ twoFormSize I (c.chart i) F p by
          let D : BoxSpace →L[ℝ] E := mfderiv IB I (c.chart i) p
          let T : E →L[ℝ] E →L[ℝ] ℝ := F (c.chart i p)
          exact norm_nonneg (T.bilinearComp D D)))
        (him.const_mul K)
      filter_upwards [ae_restrict_mem box_open.measurableSet] with p hp using hF p hp
    _ ≤ _ := by rw [integral_const_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left hv hK

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem pairing_abs_bound [IsFiniteMeasure g.vol] {W : M → ℝ}
    (hc : Continuous W) {K B : ℝ} (hB : 0 ≤ B)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hP : ∀ x j, |g.frame.components P x j| ≤ B)
    (hF : ∀ x j, |g.frame.magnetic F x j| ≤ K*W x) :
    |pairing g P F| ≤ (3*B*K) * ∫ x, W x ∂g.vol := by
  have hi := hc.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  calc
    _ ≤ ∫ x, |∑ j, g.frame.components P x j * g.frame.magnetic F x j| ∂g.vol :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, (3*B*K)*W x ∂g.vol := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi.const_mul _)
      apply Eventually.of_forall
      intro x
      calc
        _ ≤ ∑ j, |g.frame.components P x j * g.frame.magnetic F x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, B*(K*W x) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hP x j) (hF x j) (abs_nonneg _) hB
        _ = _ := by simp; ring
    _ = _ := integral_const_mul ..

/-- The chart curvature bounds and the charge estimate use a common constant
for all scales and all solutions satisfying the two spinor estimates. -/
theorem framed_primitive_pairing [Nonempty M] (h : OneForm I (M := M))
    (L b : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, L ≤ C ∧ ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r → Solves g h r u →
      Pointwise g L r u → CurvaturePairing I c C r (energy g b u) (charge g h u) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨K,hK1,hfields⟩ := magnetic_density_bounds g h L b hL
  obtain ⟨A,hA,hcoord⟩ := frame_chart_bound c g.frame
  obtain ⟨B,hB,hprobe⟩ := chart_frame_bound c g.frame
  obtain ⟨J,hJ⟩ := coverVolume_le_framed_volume g
  have hh : Continuous (fun x ↦ g.frame.components h x) :=
    continuous_pi fun j ↦ continuous_frame_component g h j
  obtain ⟨H,hH⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  let H₀ := max 0 H
  have hH0 : 0 ≤ H₀ := le_max_left _ _
  have hpert (x : M) (j : Fin 3) : |g.frame.components h x j| ≤ H₀ :=
    ((norm_le_pi_norm (g.frame.components h x) j).trans (hH x (mem_univ x))).trans (le_max_right _ _)
  let U := 9*A^2*K
  let V := 3*K^2*(B+2*H₀)
  let C := max L (max (2*U) (max (U*J*K) V))
  have hK := zero_le_one.trans hK1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC1 : 2*U ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : U*J*K ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC3 : V ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,le_max_left _ _,?_⟩
  intro r u hr hu hpoint
  obtain ⟨W,hc,hw,hmag,hmass⟩ := hfields r u hr hu hpoint
  have hw0 (x : M) := zero_le_one.trans (hw x).1
  let en := 1+|energy g b u|
  have hen : 0 ≤ en := by dsimp [en]; positivity
  have hf (i : Fin c.size) (p : BoxSpace) (hp : p ∈ box) :
      twoFormSize I (c.chart i) u.curvature p ≤ U*W (c.chart i p) := by
    simpa only [U,mul_assoc] using form_in_chart_bound c g.frame hA hcoord hu.2.1 i p hp
      (mul_nonneg hK (hw0 _)) (hmag _)
  refine ⟨u.curvature,⟨u.potential,hu.2.1⟩,fun i ↦ ⟨fun p hp ↦ ?_,?_⟩,?_⟩
  · calc
      _ ≤ U*W _ := hf i p hp
      _ ≤ U*(2*r) := mul_le_mul_of_nonneg_left (hw _).2 hU
      _ = (2*U)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (zero_le_one.trans hr)
  · calc
      _ ≤ U*J*(∫ x, W x ∂g.vol) := integral_chart_bound g hJ hc hw0 i hU (hf i)
      _ ≤ U*J*(K*en) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (U*J*K)*en := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 hen
  · intro P S hP hS
    obtain ⟨i,p,hp,_⟩ := c.covers (Classical.ofNonempty : M)
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS i p hp)
    have hpair {Q : OneForm I (M := M)} {Z : ℝ} (hZ : 0 ≤ Z)
        (hQ : ∀ x j, |g.frame.components Q x j| ≤ Z) :
        |pairing g Q u.curvature| ≤ 3*Z*K^2*en := calc
      _ ≤ (3*Z*K)*(∫ x, W x ∂g.vol) := pairing_abs_bound g hc hZ hQ hmag
      _ ≤ (3*Z*K)*(K*en) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by ring
    have hcharge := hpair (mul_nonneg hB hS0) (hprobe P S hS0 hS)
    have hfixed := hpair hH0 hpert
    have hcoef : B*S + 2*H₀ ≤ (B+2*H₀)*(1+S) := by nlinarith only [mul_nonneg hH0 hS0,hB]
    rw [charge,pairing_primitive_eq g hu.2.1 hP]
    calc
      _ ≤ |pairing g P u.curvature| + 2*|pairing g h u.curvature| := by
        linarith only [le_abs_self (pairing g P u.curvature),neg_le_abs (pairing g h u.curvature)]
      _ ≤ 3*(B*S)*K^2*en + 2*(3*H₀*K^2*en) :=
        add_le_add hcharge (mul_le_mul_of_nonneg_left hfixed (by norm_num))
      _ = (3*K^2*en)*(B*S+2*H₀) := by ring
      _ ≤ (3*K^2*en)*((B+2*H₀)*(1+S)) := mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = V*en*(1+S) := by dsimp [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hen) (by positivity)

end
end Submission.Obl.Weinstein__framedPrimitivePairing
