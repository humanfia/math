import Submission.MorseFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products

open LeanEval.Geometry.MorseInequalities
open scoped ContDiff ContinuousMap InnerProductSpace Manifold NNReal Topology

namespace Submission

noncomputable section

namespace MorseAttachment

open CategoryTheory CategoryTheory.Limits Function Manifold Set
open MorseFiltration MorseFlow MorseHandle

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

abbrev CriticalFiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (data : CriticalValueFiltration I f) (c : data.CriticalValue) :=
  {x : M // IsCriticalPoint I f x ∧ f x = c.1}

@[reducible] noncomputable def criticalFiberFintype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    Fintype (CriticalFiber I f data c) :=
  (hf.critical_finite.subset (t := {x | IsCriticalPoint I f x ∧ f x = c.1})
    fun _ hx => hx.1).fintype

theorem criticalFiber_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    Nonempty (CriticalFiber I f data c) := by
  obtain ⟨x, hx, hfx⟩ := (data.mem_values c.1).mp c.2
  exact ⟨⟨x, hx, hfx⟩⟩

theorem handleBlock_mono
    {index coindex : ℕ} {r s : ℝ} (hrs : r ≤ s) :
    handleBlock index coindex r ⊆ handleBlock index coindex s := by
  intro z hz
  constructor
  · exact Metric.closedBall_subset_closedBall (by linarith) hz.1
  · exact Metric.closedBall_subset_closedBall hrs hz.2

def openHandleBlock (index coindex : ℕ) (radius : ℝ) :
    Set (HandleSpace index coindex) :=
  Metric.ball 0 (2 * radius) ×ˢ Metric.ball 0 radius

theorem isOpen_openHandleBlock (index coindex : ℕ) (radius : ℝ) :
    IsOpen (openHandleBlock index coindex radius) :=
  Metric.isOpen_ball.prod Metric.isOpen_ball

theorem openHandleBlock_subset_handleBlock {index coindex : ℕ} {radius : ℝ} :
    openHandleBlock index coindex radius ⊆ handleBlock index coindex radius :=
  Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall

theorem standardQuadratic_ge_on_handleBlock
    {index coindex : ℕ} {radius : ℝ} (hradius : 0 ≤ radius)
    {z : HandleSpace index coindex} (hz : z ∈ handleBlock index coindex radius) :
    -(4 * radius ^ 2) ≤ standardQuadratic z := by
  have hnegative : ‖z.1‖ ≤ 2 * radius := by
    simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
  dsimp [standardQuadratic]
  nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1]

def radialNormSq {index coindex : ℕ} (z : HandleSpace index coindex) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

noncomputable def radialMorseBump {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) :
    ContDiffBump (0 : HandleSpace index coindex) where
  rIn := radius / 2
  rOut := radius
  rIn_pos := half_pos hradius
  rIn_lt_rOut := by linarith

noncomputable def radialMorseMultiplier {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) (z : HandleSpace index coindex) : ℝ :=
  (1 - (radialMorseBump radius hradius).toFun z) / (2 * radialNormSq z)

noncomputable def radialMorseField {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) (z : HandleSpace index coindex) :
    HandleSpace index coindex :=
  radialMorseMultiplier radius hradius z • (z.1, -z.2)

def standardQuadraticSlope {index coindex : ℕ}
    (z w : HandleSpace index coindex) : ℝ :=
  -2 * ⟪z.1, w.1⟫_ℝ + 2 * ⟪z.2, w.2⟫_ℝ

theorem radialNormSq_nonneg {index coindex : ℕ} (z : HandleSpace index coindex) :
    0 ≤ radialNormSq z := by
  dsimp [radialNormSq]
  positivity

theorem radialNormSq_eq_zero_iff {index coindex : ℕ}
    (z : HandleSpace index coindex) :
    radialNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsquares := (add_eq_zero_iff_of_nonneg
      (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)).mp h
    apply Prod.ext
    · simpa using hsquares.1
    · simpa using hsquares.2
  · rintro rfl
    simp [radialNormSq]

theorem contDiff_radialNormSq {index coindex : ℕ} :
    ContDiff ℝ ∞ (radialNormSq : HandleSpace index coindex → ℝ) := by
  exact (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

theorem contDiff_radialMorseMultiplier {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) :
    ContDiff ℝ ∞ (radialMorseMultiplier (index := index) (coindex := coindex)
      radius hradius) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have heq : radialMorseMultiplier (index := index) (coindex := coindex)
        radius hradius =ᶠ[𝓝 0] 0 := by
      filter_upwards [(radialMorseBump (index := index) (coindex := coindex)
        radius hradius).eventuallyEq_one] with y hy
      have hy' : (radialMorseBump (index := index) (coindex := coindex)
        radius hradius).toFun y = 1 := by simpa using hy
      simp [radialMorseMultiplier, hy']
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hnorm : radialNormSq z ≠ 0 := by
      exact (radialNormSq_eq_zero_iff z).not.mpr hz
    have hnumerator : ContDiff ℝ ∞ (fun y : HandleSpace index coindex =>
        1 - (radialMorseBump radius hradius).toFun y) :=
      contDiff_const.sub (radialMorseBump radius hradius).contDiff
    have hdenominator : ContDiff ℝ ∞ (fun y : HandleSpace index coindex =>
        (2 : ℝ) * radialNormSq y) :=
      contDiff_const.mul contDiff_radialNormSq
    exact hnumerator.contDiffAt.div hdenominator.contDiffAt
      (mul_ne_zero (by norm_num) hnorm)

theorem contDiff_radialMorseField {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) :
    ContDiff ℝ ∞ (radialMorseField (index := index) (coindex := coindex)
      radius hradius) := by
  exact (contDiff_radialMorseMultiplier radius hradius).smul
    (contDiff_fst.prodMk contDiff_snd.neg)

theorem fderiv_standardQuadratic_apply {index coindex : ℕ}
    (z w : HandleSpace index coindex) :
    fderiv ℝ standardQuadratic z w = standardQuadraticSlope z w := by
  have hderiv := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).norm_sq.neg.add
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  change fderiv ℝ ((-fun q : HandleSpace index coindex => ‖q.1‖ ^ 2) +
    fun q : HandleSpace index coindex => ‖q.2‖ ^ 2) z w = standardQuadraticSlope z w
  rw [hderiv.fderiv]
  simp [standardQuadraticSlope, ContinuousLinearMap.comp_apply]

theorem standardQuadraticSlope_radialMorseField {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) (z : HandleSpace index coindex) :
    standardQuadraticSlope z (radialMorseField radius hradius z) =
      -2 * radialMorseMultiplier radius hradius z * radialNormSq z := by
  simp [standardQuadraticSlope, radialMorseField, radialNormSq,
    real_inner_smul_right, inner_neg_right]
  ring

theorem radialMorseMultiplier_nonneg {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) (z : HandleSpace index coindex) :
    0 ≤ radialMorseMultiplier radius hradius z := by
  apply div_nonneg
  · exact sub_nonneg.mpr (radialMorseBump radius hradius).le_one
  · exact mul_nonneg (by norm_num) (radialNormSq_nonneg z)

theorem radialMorseBump_eq_zero_of_not_mem_openHandleBlock {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) {z : HandleSpace index coindex}
    (hz : z ∉ openHandleBlock index coindex radius) :
    (radialMorseBump radius hradius).toFun z = 0 := by
  apply (radialMorseBump radius hradius).zero_of_le_dist
  change radius ≤ dist z 0
  rw [Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right]
  by_contra hmax
  have hmax' : max ‖z.1‖ ‖z.2‖ < radius := lt_of_not_ge hmax
  have hcomponents := max_lt_iff.mp hmax'
  apply hz
  constructor
  · rw [Metric.mem_ball, dist_zero_right]
    exact hcomponents.1.trans (by linarith)
  · rw [Metric.mem_ball, dist_zero_right]
    exact hcomponents.2

theorem radialMorseMultiplier_eq_of_not_mem_openHandleBlock {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) {z : HandleSpace index coindex}
    (hz : z ∉ openHandleBlock index coindex radius) :
    radialMorseMultiplier radius hradius z = (2 * radialNormSq z)⁻¹ := by
  rw [radialMorseMultiplier,
    radialMorseBump_eq_zero_of_not_mem_openHandleBlock radius hradius hz]
  simp [div_eq_mul_inv]

theorem radialNormSq_pos_of_not_mem_openHandleBlock {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) {z : HandleSpace index coindex}
    (hz : z ∉ openHandleBlock index coindex radius) :
    0 < radialNormSq z := by
  refine (radialNormSq_nonneg z).lt_of_ne' ?_
  intro hzero
  have hz0 := (radialNormSq_eq_zero_iff z).mp hzero
  subst z
  apply hz
  simp [openHandleBlock, hradius]

theorem radialMorseMultiplier_pos_of_not_mem_openHandleBlock {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) {z : HandleSpace index coindex}
    (hz : z ∉ openHandleBlock index coindex radius) :
    0 < radialMorseMultiplier radius hradius z := by
  rw [radialMorseMultiplier_eq_of_not_mem_openHandleBlock radius hradius hz]
  exact inv_pos.mpr (mul_pos (by norm_num)
    (radialNormSq_pos_of_not_mem_openHandleBlock radius hradius hz))

theorem standardQuadraticSlope_radialMorseField_nonpos {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) (z : HandleSpace index coindex) :
    standardQuadraticSlope z (radialMorseField radius hradius z) ≤ 0 := by
  rw [standardQuadraticSlope_radialMorseField]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (radialMorseMultiplier_nonneg radius hradius z))
    (radialNormSq_nonneg z)

theorem standardQuadraticSlope_radialMorseField_eq_neg_one {index coindex : ℕ}
    (radius : ℝ) (hradius : 0 < radius) {z : HandleSpace index coindex}
    (hz : z ∉ openHandleBlock index coindex radius) :
    standardQuadraticSlope z (radialMorseField radius hradius z) = -1 := by
  rw [standardQuadraticSlope_radialMorseField,
    radialMorseMultiplier_eq_of_not_mem_openHandleBlock radius hradius hz]
  have hnorm : radialNormSq z ≠ 0 :=
    (radialNormSq_pos_of_not_mem_openHandleBlock radius hradius hz).ne'
  field_simp

theorem radialMorseField_positiveFace_inward {index coindex : ℕ}
    {cellRadius handleRadius : ℝ} (hcell : 0 < cellRadius)
    (hcellHandle : cellRadius < handleRadius) {z : HandleSpace index coindex}
    (hzpositive : ‖z.2‖ = handleRadius) :
    ⟪z.2, (radialMorseField cellRadius hcell z).2⟫_ℝ < 0 := by
  have hzOutside : z ∉ openHandleBlock index coindex cellRadius := by
    intro hz
    have hpositive : ‖z.2‖ < cellRadius := by
      simpa [openHandleBlock, Metric.mem_ball, dist_zero_right] using hz.2
    linarith
  have hmult := radialMorseMultiplier_pos_of_not_mem_openHandleBlock
    cellRadius hcell hzOutside
  simp only [radialMorseField, Prod.smul_snd, smul_neg, real_inner_smul_right,
    inner_neg_right]
  rw [real_inner_self_eq_norm_sq]
  rw [hzpositive]
  exact neg_neg_of_pos (mul_pos hmult (sq_pos_of_pos (hcell.trans hcellHandle)))

theorem negativeFace_mem_lowerSublevel {index coindex : ℕ}
    {radius : ℝ} (hradius : 0 ≤ radius) {z : HandleSpace index coindex}
    (hznegative : ‖z.1‖ = 2 * radius) (hzpositive : ‖z.2‖ ≤ radius) :
    z ∈ lowerSublevel index coindex radius := by
  apply standardQuadratic_le_lower hradius
  constructor
  · simpa [Metric.mem_sphere, dist_zero_right] using hznegative
  · simpa [Metric.mem_closedBall, dist_zero_right] using hzpositive

theorem contDiffOn_standardHandleCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) :
    ContDiffOn ℝ ∞ normalForm.standardHandleCoordinates
      normalForm.standardHandleCoordinates.source := by
  simpa [MorseNormalFormAt.standardHandleCoordinates] using
    normalForm.standardProductCoordinateEquiv.contDiff.comp_contDiffOn
      normalForm.smooth_coordinates

theorem contDiffOn_standardHandleCoordinates_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x) :
    ContDiffOn ℝ ∞ normalForm.standardHandleCoordinates.symm
      normalForm.standardHandleCoordinates.target := by
  simpa [MorseNormalFormAt.standardHandleCoordinates] using
    normalForm.smooth_coordinates_symm.comp
      normalForm.standardProductCoordinateEquiv.symm.contDiff.contDiffOn
      (fun y hy => by
        simpa [MorseNormalFormAt.standardHandleCoordinates] using hy)

noncomputable def radialMorseChartField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) (y : E) : E :=
  fderiv ℝ normalForm.standardHandleCoordinates.symm
    (normalForm.standardHandleCoordinates y)
    (radialMorseField radius hradius (normalForm.standardHandleCoordinates y))

theorem contDiffOn_radialMorseChartField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) :
    ContDiffOn ℝ ∞ (radialMorseChartField normalForm radius hradius)
      normalForm.standardHandleCoordinates.source := by
  let coordinates := normalForm.standardHandleCoordinates
  have hcoordinates : ContDiffOn ℝ ∞ coordinates coordinates.source :=
    contDiffOn_standardHandleCoordinates normalForm
  have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ coordinates.symm) coordinates.target :=
    (contDiffOn_standardHandleCoordinates_symm normalForm).fderiv_of_isOpen
      coordinates.open_target (by simp)
  have hderivComp : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ coordinates.symm (coordinates y)) coordinates.source :=
    hderiv.comp hcoordinates (fun y hy => coordinates.map_source hy)
  have hradial : ContDiffOn ℝ ∞
      (fun y => radialMorseField radius hradius (coordinates y)) coordinates.source :=
    (contDiff_radialMorseField radius hradius).comp_contDiffOn hcoordinates
  exact hderivComp.clm_apply hradial

noncomputable def radialMorseChartTangentField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) (y : E) : TangentSpace 𝓘(ℝ, E) y :=
  (NormedSpace.fromTangentSpace y).symm (radialMorseChartField normalForm radius hradius y)

theorem contMDiffAt_radialMorseChartTangentField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : E}
    (hy : y ∈ normalForm.standardHandleCoordinates.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y => (⟨y, radialMorseChartTangentField normalForm radius hradius y⟩ :
        TangentBundle 𝓘(ℝ, E) E)) y := by
  rw [contMDiffAt_vectorSpace_iff_contDiffAt]
  change ContDiffAt ℝ ∞ (radialMorseChartField normalForm radius hradius) y
  exact (contDiffOn_radialMorseChartField normalForm radius hradius).contDiffAt
    (normalForm.standardHandleCoordinates.open_source.mem_nhds hy)

noncomputable def transportedRadialMorseField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) (y : M) : TangentSpace I y :=
  VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x)
    (radialMorseChartTangentField normalForm radius hradius) y

noncomputable def positiveCoordinateNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) (y : M) : ℝ :=
  ‖(attachment.normalForm.standardHandleCoordinates (extChartAt I x y)).2‖ ^ 2

noncomputable def negativeCoordinateNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) (y : M) : ℝ :=
  ‖(attachment.normalForm.standardHandleCoordinates (extChartAt I x y)).1‖ ^ 2

theorem fderiv_standardHandleCoordinates_radialMorseChartField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : E}
    (hy : y ∈ normalForm.standardHandleCoordinates.source) :
    fderiv ℝ normalForm.standardHandleCoordinates y
      (radialMorseChartField normalForm radius hradius y) =
        radialMorseField radius hradius (normalForm.standardHandleCoordinates y) := by
  let coordinates := normalForm.standardHandleCoordinates
  let z := coordinates y
  have hz : z ∈ coordinates.target := coordinates.map_source hy
  have hforward : HasFDerivAt coordinates (fderiv ℝ coordinates y) y :=
    ((contDiffOn_standardHandleCoordinates normalForm).contDiffAt
      (coordinates.open_source.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hinverse : HasFDerivAt coordinates.symm (fderiv ℝ coordinates.symm z) z :=
    ((contDiffOn_standardHandleCoordinates_symm normalForm).contDiffAt
      (coordinates.open_target.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hinv_z : coordinates.symm z = y := coordinates.left_inv hy
  have hforward' : HasFDerivAt coordinates (fderiv ℝ coordinates y)
      (coordinates.symm z) := by simpa only [hinv_z] using hforward
  have hcomp := hforward'.comp z hinverse
  have heq : coordinates ∘ coordinates.symm =ᶠ[𝓝 z] id := by
    filter_upwards [coordinates.open_target.mem_nhds hz] with q hq
    exact coordinates.right_inv hq
  have hid : HasFDerivAt (coordinates ∘ coordinates.symm)
      (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq heq
  have hlinear : (fderiv ℝ coordinates y).comp (fderiv ℝ coordinates.symm z) =
      ContinuousLinearMap.id ℝ _ := hcomp.unique hid
  have happ := congrArg
    (fun linear : HandleSpace (morseIndex I f x)
        (Module.finrank ℝ E - morseIndex I f x) →L[ℝ]
          HandleSpace (morseIndex I f x)
            (Module.finrank ℝ E - morseIndex I f x) =>
      linear (radialMorseField radius hradius z)) hlinear
  simpa only [radialMorseChartField, coordinates, z, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using happ

theorem fderiv_positiveCoordinateNormSq_radialMorseChartField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : E}
    (hy : y ∈ normalForm.standardHandleCoordinates.source) :
    fderiv ℝ (fun p : E => ‖(normalForm.standardHandleCoordinates p).2‖ ^ 2) y
        (radialMorseChartField normalForm radius hradius y) =
      2 * ⟪(normalForm.standardHandleCoordinates y).2,
        (radialMorseField radius hradius
          (normalForm.standardHandleCoordinates y)).2⟫_ℝ := by
  let coordinates := normalForm.standardHandleCoordinates
  have hcoordinates : HasFDerivAt coordinates (fderiv ℝ coordinates y) y :=
    ((contDiffOn_standardHandleCoordinates normalForm).contDiffAt
      (coordinates.open_source.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hsnd := hcoordinates.snd
  rw [hsnd.norm_sq.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  rw [fderiv_standardHandleCoordinates_radialMorseChartField normalForm radius hradius hy]
  simp [coordinates]

theorem fderiv_normalForm_radialMorseChartField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (normalForm : MorseNormalFormAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : E}
    (hy : y ∈ normalForm.standardHandleCoordinates.source) :
    fderiv ℝ (fun p => f ((extChartAt I x).symm p)) y
      (radialMorseChartField normalForm radius hradius y) =
        standardQuadraticSlope (normalForm.standardHandleCoordinates y)
          (radialMorseField radius hradius (normalForm.standardHandleCoordinates y)) := by
  let coordinates := normalForm.standardHandleCoordinates
  let z := coordinates y
  have hcoordinates : HasFDerivAt coordinates (fderiv ℝ coordinates y) y :=
    ((contDiffOn_standardHandleCoordinates normalForm).contDiffAt
      (coordinates.open_source.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  have hquadratic : HasFDerivAt standardQuadratic (fderiv ℝ standardQuadratic z) z := by
    apply DifferentiableAt.hasFDerivAt
    have hquadraticSmooth : ContDiff ℝ ∞
        (standardQuadratic : HandleSpace (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) → ℝ) := by
      unfold standardQuadratic
      exact (contDiff_fst.norm_sq ℝ).neg.add (contDiff_snd.norm_sq ℝ)
    exact ContDiffAt.differentiableAt (ContDiff.contDiffAt hquadraticSmooth) (by simp)
  have hquadratic' : HasFDerivAt standardQuadratic
      (fderiv ℝ standardQuadratic z) (coordinates y) := by
    simpa only [z] using hquadratic
  have hquadraticComp := hquadratic'.comp y hcoordinates
  have hrhs : HasFDerivAt (fun p => f x + standardQuadratic (coordinates p))
      ((fderiv ℝ standardQuadratic z).comp (fderiv ℝ coordinates y)) y := by
    simpa only [Function.comp_apply] using hquadraticComp.const_add (f x)
  have heq : (fun p => f ((extChartAt I x).symm p)) =ᶠ[𝓝 y]
      (fun p => f x + standardQuadratic (coordinates p)) := by
    filter_upwards [coordinates.open_source.mem_nhds hy] with p hp
    exact normalForm.normal_form_handleCoordinates hp
  have hlhs := hrhs.congr_of_eventuallyEq heq
  rw [hlhs.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_standardHandleCoordinates_radialMorseChartField normalForm radius hradius hy,
    fderiv_standardQuadratic_apply]

noncomputable def restrictRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    (r : ℝ) (hr : 0 < r) (hrle : r ≤ attachment.radius) :
    LocalCellAttachmentAt I f x where
  normalForm := attachment.normalForm
  radius := r
  radius_pos := hr
  block_subset_target := by
    intro z hz
    exact attachment.block_subset_target (handleBlock_mono hrle hz)

@[simp]
theorem restrictRadius_radius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    (r : ℝ) (hr : 0 < r) (hrle : r ≤ attachment.radius) :
    (restrictRadius attachment r hr hrle).radius = r := rfl

theorem exists_restrictRadius_manifoldHandleBlock_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hrle : r ≤ attachment.radius,
      (restrictRadius attachment r hr hrle).manifoldHandleBlock ⊆ U := by
  let coordinates := attachment.normalForm.standardHandleCoordinates
  let coordinateToManifold :
      HandleSpace (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x) → M :=
    fun z => (extChartAt I x).symm (coordinates.symm z)
  have hzeroBlock : (0 : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x)) ∈
      handleBlock (morseIndex I f x) (Module.finrank ℝ E - morseIndex I f x)
        attachment.radius := by
    simp [handleBlock, attachment.radius_pos.le]
  have hzeroTarget : (0 : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x)) ∈ coordinates.target :=
    attachment.block_subset_target hzeroBlock
  have hcenterCoordinates : coordinates (extChartAt I x x) = 0 := by
    change attachment.normalForm.standardProductCoordinateEquiv
      (attachment.normalForm.coordinates (extChartAt I x x)) = 0
    rw [attachment.normalForm.center_to_zero]
    exact map_zero attachment.normalForm.standardProductCoordinateEquiv
  have hcoordinatesSymmZero : coordinates.symm 0 = extChartAt I x x := by
    rw [← hcenterCoordinates]
    exact coordinates.left_inv attachment.normalForm.center_mem_source
  have hcenterChartTarget : extChartAt I x x ∈ (extChartAt I x).target :=
    attachment.normalForm.source_subset_chart_target
      attachment.normalForm.center_mem_source
  have hcoordinateToManifold_zero : coordinateToManifold 0 = x := by
    dsimp [coordinateToManifold]
    rw [hcoordinatesSymmZero]
    exact (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
  have hcoordinateToManifold_continuous : ContinuousAt coordinateToManifold 0 := by
    have hchart : ContinuousAt ((extChartAt I x).symm : E → M) (extChartAt I x x) :=
      continuousAt_extChartAt_symm'' hcenterChartTarget
    have hcoordinates : ContinuousAt (coordinates.symm :
        HandleSpace (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) → E) 0 :=
      coordinates.continuousAt_symm hzeroTarget
    simpa only [coordinateToManifold, Function.comp_def] using
      hchart.comp_of_eq hcoordinates hcoordinatesSymmZero
  have hpreimage : coordinateToManifold ⁻¹' U ∈ 𝓝 0 := by
    apply hcoordinateToManifold_continuous.preimage_mem_nhds
    rw [hcoordinateToManifold_zero]
    exact hU.mem_nhds hxU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpreimage
  let r : ℝ := min attachment.radius (ε / 3)
  have hr : 0 < r := lt_min attachment.radius_pos (by positivity)
  have hrle : r ≤ attachment.radius := min_le_left _ _
  refine ⟨r, hr, hrle, ?_⟩
  rintro y ⟨v, hv, rfl⟩
  rcases hv with ⟨z, hz, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hznegative : ‖z.1‖ ≤ 2 * r := by
    simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
  have hzpositive : ‖z.2‖ ≤ r := by
    simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
  have hrε : r ≤ ε / 3 := min_le_right _ _
  have hmax : max ‖z.1‖ ‖z.2‖ ≤ 2 * r :=
    max_le hznegative (hzpositive.trans (by linarith [hr.le]))
  exact hmax.trans_lt (by linarith)

theorem exists_pairwiseDisjoint_localAttachments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    ∃ attachments : ∀ x : CriticalFiber I f data c, LocalCellAttachmentAt I f x.1,
      Pairwise fun x y : CriticalFiber I f data c =>
        Disjoint (attachments x).manifoldHandleBlock (attachments y).manifoldHandleBlock := by
  let fiberSet : Set M := {x | IsCriticalPoint I f x ∧ f x = c.1}
  have hfiberSet : fiberSet.Finite :=
    hf.critical_finite.subset fun _ hx => hx.1
  obtain ⟨U, hU, hUdisjoint⟩ := hfiberSet.t2_separation
  have hlocal (x : CriticalFiber I f data c) :
      Nonempty (LocalCellAttachmentAt I f x.1) :=
    exists_localCellAttachmentAt hf x.2.1
  let initial := fun x : CriticalFiber I f data c => Classical.choice (hlocal x)
  have hrestricted (x : CriticalFiber I f data c) :
      ∃ r : ℝ, ∃ hr : 0 < r, ∃ hrle : r ≤ (initial x).radius,
        (restrictRadius (initial x) r hr hrle).manifoldHandleBlock ⊆ U x.1 :=
    exists_restrictRadius_manifoldHandleBlock_subset (initial x) (hU x.1).2 (hU x.1).1
  choose radius radius_pos radius_le hblock using hrestricted
  let attachments := fun x : CriticalFiber I f data c =>
    restrictRadius (initial x) (radius x) (radius_pos x) (radius_le x)
  refine ⟨attachments, ?_⟩
  intro x y hxy
  have hval_ne : x.1 ≠ y.1 := by
    intro h
    exact hxy (Subtype.ext h)
  have hdisjoint : Disjoint (U x.1) (U y.1) :=
    hUdisjoint x.2 y.2 hval_ne
  exact hdisjoint.mono (hblock x) (hblock y)

theorem manifoldHandleBlock_restrictRadius_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    (r : ℝ) (hr : 0 < r) (hrle : r ≤ attachment.radius) :
    (restrictRadius attachment r hr hrle).manifoldHandleBlock ⊆
      attachment.manifoldHandleBlock := by
  rintro y ⟨v, ⟨z, hz, hv⟩, hy⟩
  refine ⟨v, ⟨z, handleBlock_mono hrle hz, ?_⟩, hy⟩
  exact hv

def manifoldOpenHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) : Set M :=
  (extChartAt I x).source ∩ (extChartAt I x) ⁻¹'
    (attachment.normalForm.standardHandleCoordinates.symm ''
      openHandleBlock (morseIndex I f x)
        (Module.finrank ℝ E - morseIndex I f x) attachment.radius)

theorem isOpen_manifoldOpenHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    IsOpen (manifoldOpenHandleBlock attachment) := by
  have hopenModel := isOpen_openHandleBlock (morseIndex I f x)
    (Module.finrank ℝ E - morseIndex I f x) attachment.radius
  have hmodelTarget :
      openHandleBlock (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) attachment.radius ⊆
        attachment.normalForm.standardHandleCoordinates.target :=
    openHandleBlock_subset_handleBlock.trans attachment.block_subset_target
  have hopenLocal : IsOpen
      (attachment.normalForm.standardHandleCoordinates.symm ''
        openHandleBlock (morseIndex I f x)
          (Module.finrank ℝ E - morseIndex I f x) attachment.radius) :=
    attachment.normalForm.standardHandleCoordinates.symm.isOpen_image_of_subset_source
      hopenModel hmodelTarget
  exact isOpen_extChartAt_preimage' x hopenLocal

theorem manifoldOpenHandleBlock_coordinate_mem_source
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    {y : M} (hy : y ∈ manifoldOpenHandleBlock attachment) :
    extChartAt I x y ∈ attachment.normalForm.standardHandleCoordinates.source := by
  rcases hy.2 with ⟨z, hz, hzy⟩
  have hzTarget : z ∈ attachment.normalForm.standardHandleCoordinates.target :=
    attachment.block_subset_target (openHandleBlock_subset_handleBlock hz)
  rw [← hzy]
  exact attachment.normalForm.standardHandleCoordinates.symm.map_source hzTarget

theorem contMDiffAt_positiveCoordinateNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    {y : M} (hy : y ∈ manifoldOpenHandleBlock attachment) :
    ContMDiffAt I 𝓘(ℝ) ∞ (positiveCoordinateNormSq attachment) y := by
  let coordinates := attachment.normalForm.standardHandleCoordinates
  have hpSource : extChartAt I x y ∈ coordinates.source :=
    manifoldOpenHandleBlock_coordinate_mem_source attachment hy
  have hlocal : ContDiffAt ℝ ∞ (fun p : E => ‖(coordinates p).2‖ ^ 2)
      (extChartAt I x y) :=
    ((contDiffOn_standardHandleCoordinates attachment.normalForm _ hpSource).snd.norm_sq ℝ)
      |>.contDiffAt (coordinates.open_source.mem_nhds hpSource)
  have hyChart : y ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hy.1
  change ContMDiffAt I 𝓘(ℝ) ∞
    ((fun p : E => ‖(coordinates p).2‖ ^ 2) ∘ extChartAt I x) y
  exact hlocal.comp_contMDiffAt (contMDiffAt_extChartAt' hyChart)

theorem contMDiffAt_negativeCoordinateNormSq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    {y : M} (hy : y ∈ manifoldOpenHandleBlock attachment) :
    ContMDiffAt I 𝓘(ℝ) ∞ (negativeCoordinateNormSq attachment) y := by
  let coordinates := attachment.normalForm.standardHandleCoordinates
  have hpSource : extChartAt I x y ∈ coordinates.source :=
    manifoldOpenHandleBlock_coordinate_mem_source attachment hy
  have hlocal : ContDiffAt ℝ ∞ (fun p : E => ‖(coordinates p).1‖ ^ 2)
      (extChartAt I x y) :=
    ((contDiffOn_standardHandleCoordinates attachment.normalForm _ hpSource).fst.norm_sq ℝ)
      |>.contDiffAt (coordinates.open_source.mem_nhds hpSource)
  have hyChart : y ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hy.1
  change ContMDiffAt I 𝓘(ℝ) ∞
    ((fun p : E => ‖(coordinates p).1‖ ^ 2) ∘ extChartAt I x) y
  exact hlocal.comp_contMDiffAt (contMDiffAt_extChartAt' hyChart)

theorem contMDiffOn_transportedRadialMorseField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    (radius : ℝ) (hradius : 0 < radius) :
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, transportedRadialMorseField attachment.normalForm
        radius hradius y⟩ : TangentBundle I M))
      (manifoldOpenHandleBlock attachment) := by
  intro y hy
  have hmodel := contMDiffAt_radialMorseChartTangentField attachment.normalForm
    radius hradius (manifoldOpenHandleBlock_coordinate_mem_source attachment hy)
  have hyChart : y ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hy.1
  have hpullback := hmodel.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) hyChart) (isInvertible_mfderiv_extChartAt hy.1)
    (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))
  simpa only [transportedRadialMorseField] using hpullback.contMDiffWithinAt

theorem realMfderivAt_transportedRadialMorseField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (attachment : LocalCellAttachmentAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : M}
    (hy : y ∈ manifoldOpenHandleBlock attachment) :
    realMfderivAt I f y
        (transportedRadialMorseField attachment.normalForm radius hradius y) =
      standardQuadraticSlope
        (attachment.normalForm.standardHandleCoordinates (extChartAt I x y))
        (radialMorseField radius hradius
          (attachment.normalForm.standardHandleCoordinates (extChartAt I x y))) := by
  let p : E := extChartAt I x y
  let coordinates := attachment.normalForm.standardHandleCoordinates
  have hpSource : p ∈ coordinates.source :=
    manifoldOpenHandleBlock_coordinate_mem_source attachment hy
  have hpTarget : p ∈ (extChartAt I x).target := (extChartAt I x).map_source hy.1
  have hsymm : (extChartAt I x).symm p = y := (extChartAt I x).left_inv hy.1
  have hright : extChartAt I x ((extChartAt I x).symm p) = p :=
    (extChartAt I x).right_inv hpTarget
  have hinverse : (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y).inverse =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) p := by
    rw [← hsymm]
    apply ContinuousLinearMap.inverse_eq
    · exact mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hpTarget
    · exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hpTarget
  have hsymmAt : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm p := by
    rw [← mdifferentiableWithinAt_univ]
    simpa only [I.range_eq_univ] using
      (mdifferentiableWithinAt_extChartAt_symm hpTarget)
  have hfAt : MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I x).symm p) := by
    rw [hsymm]
    exact hf.smooth.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hfAt hsymmAt
  have hcompApply :
      (NormedSpace.fromTangentSpace (f ((extChartAt I x).symm p)))
          ((mfderiv I 𝓘(ℝ) f ((extChartAt I x).symm p))
            ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm p)
              (radialMorseChartTangentField attachment.normalForm radius hradius p))) =
        fderiv ℝ (fun q => f ((extChartAt I x).symm q)) p
          (radialMorseChartField attachment.normalForm radius hradius p) := by
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, mfderiv_eq_fderiv]
    rfl
  have hchart :
      realMfderivAt I f y
          (transportedRadialMorseField attachment.normalForm radius hradius y) =
        fderiv ℝ (fun q => f ((extChartAt I x).symm q)) p
          (radialMorseChartField attachment.normalForm radius hradius p) := by
    rw [← hsymm] at hinverse ⊢
    rw [transportedRadialMorseField, VectorField.mpullback_apply, hinverse]
    rw [hright]
    simpa only [p, realMfderivAt, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      radialMorseChartTangentField, hsymm, Function.comp_apply,
      I.range_eq_univ, mfderivWithin_univ, ContinuousLinearEquiv.coe_apply] using hcompApply
  rw [hchart]
  simpa only [p, coordinates] using
    fderiv_normalForm_radialMorseChartField attachment.normalForm radius hradius hpSource

theorem realMfderivAt_positiveCoordinateNormSq_transportedRadialMorseField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x)
    (radius : ℝ) (hradius : 0 < radius) {y : M}
    (hy : y ∈ manifoldOpenHandleBlock attachment) :
    realMfderivAt I (positiveCoordinateNormSq attachment) y
        (transportedRadialMorseField attachment.normalForm radius hradius y) =
      2 * ⟪(attachment.normalForm.standardHandleCoordinates (extChartAt I x y)).2,
        (radialMorseField radius hradius
          (attachment.normalForm.standardHandleCoordinates (extChartAt I x y))).2⟫_ℝ := by
  let g := positiveCoordinateNormSq attachment
  let p : E := extChartAt I x y
  let coordinates := attachment.normalForm.standardHandleCoordinates
  have hpSource : p ∈ coordinates.source :=
    manifoldOpenHandleBlock_coordinate_mem_source attachment hy
  have hpTarget : p ∈ (extChartAt I x).target := (extChartAt I x).map_source hy.1
  have hsymm : (extChartAt I x).symm p = y := (extChartAt I x).left_inv hy.1
  have hright : extChartAt I x ((extChartAt I x).symm p) = p :=
    (extChartAt I x).right_inv hpTarget
  have hinverse : (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y).inverse =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) p := by
    rw [← hsymm]
    apply ContinuousLinearMap.inverse_eq
    · exact mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hpTarget
    · exact mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hpTarget
  have hsymmAt : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm p := by
    rw [← mdifferentiableWithinAt_univ]
    simpa only [I.range_eq_univ] using
      (mdifferentiableWithinAt_extChartAt_symm hpTarget)
  have hgAt : MDifferentiableAt I 𝓘(ℝ) g ((extChartAt I x).symm p) := by
    rw [hsymm]
    exact (contMDiffAt_positiveCoordinateNormSq attachment hy).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hgAt hsymmAt
  have hcompApply :
      (NormedSpace.fromTangentSpace (g ((extChartAt I x).symm p)))
          ((mfderiv I 𝓘(ℝ) g ((extChartAt I x).symm p))
            ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm p)
              (radialMorseChartTangentField attachment.normalForm radius hradius p))) =
        fderiv ℝ (fun q => g ((extChartAt I x).symm q)) p
          (radialMorseChartField attachment.normalForm radius hradius p) := by
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, mfderiv_eq_fderiv]
    rfl
  have hchart :
      realMfderivAt I g y
          (transportedRadialMorseField attachment.normalForm radius hradius y) =
        fderiv ℝ (fun q => g ((extChartAt I x).symm q)) p
          (radialMorseChartField attachment.normalForm radius hradius p) := by
    rw [← hsymm] at hinverse ⊢
    rw [transportedRadialMorseField, VectorField.mpullback_apply, hinverse]
    rw [hright]
    simpa only [p, realMfderivAt, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      radialMorseChartTangentField, hsymm, Function.comp_apply,
      I.range_eq_univ, mfderivWithin_univ, ContinuousLinearEquiv.coe_apply] using hcompApply
  have heq : (fun q => g ((extChartAt I x).symm q)) =ᶠ[𝓝 p]
      fun q : E => ‖(coordinates q).2‖ ^ 2 := by
    filter_upwards [extChartAt_target_mem_nhds' hpTarget] with q hq
    simp only [g, positiveCoordinateNormSq]
    rw [(extChartAt I x).right_inv hq]
  rw [hchart, heq.fderiv_eq]
  simpa only [g, p, coordinates] using
    fderiv_positiveCoordinateNormSq_radialMorseChartField
      attachment.normalForm radius hradius hpSource

theorem manifoldOpenHandleBlock_subset_manifoldHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    manifoldOpenHandleBlock attachment ⊆ attachment.manifoldHandleBlock := by
  rintro y ⟨hySource, hyLocal⟩
  refine ⟨extChartAt I x y,
    (Set.image_mono openHandleBlock_subset_handleBlock) hyLocal, ?_⟩
  exact (extChartAt I x).left_inv hySource

theorem manifoldOpenHandleBlock_subset_interior_manifoldHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    manifoldOpenHandleBlock attachment ⊆ interior attachment.manifoldHandleBlock :=
  interior_maximal (manifoldOpenHandleBlock_subset_manifoldHandleBlock attachment)
    (isOpen_manifoldOpenHandleBlock attachment)

structure HandleCutoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (inner outer : LocalCellAttachmentAt I f x) where
  toFun : M → ℝ
  smooth : ContMDiff I 𝓘(ℝ) ∞ toFun
  eq_one : ∀ y ∈ inner.manifoldHandleBlock, toFun y = 1
  tsupport_subset : tsupport toFun ⊆ manifoldOpenHandleBlock outer
  nonneg : ∀ y, 0 ≤ toFun y
  le_one : ∀ y, toFun y ≤ 1

theorem center_mem_manifoldOpenHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    x ∈ manifoldOpenHandleBlock attachment := by
  let coordinates := attachment.normalForm.standardHandleCoordinates
  have hzeroModel : (0 : HandleSpace (morseIndex I f x)
      (Module.finrank ℝ E - morseIndex I f x)) ∈
      openHandleBlock (morseIndex I f x)
        (Module.finrank ℝ E - morseIndex I f x) attachment.radius := by
    constructor <;> simp [Metric.mem_ball, attachment.radius_pos]
  have hcenterCoordinates : coordinates (extChartAt I x x) = 0 := by
    change attachment.normalForm.standardProductCoordinateEquiv
      (attachment.normalForm.coordinates (extChartAt I x x)) = 0
    rw [attachment.normalForm.center_to_zero]
    exact map_zero attachment.normalForm.standardProductCoordinateEquiv
  have hcenterLocal : extChartAt I x x ∈ coordinates.symm ''
      openHandleBlock (morseIndex I f x)
        (Module.finrank ℝ E - morseIndex I f x) attachment.radius := by
    refine ⟨0, hzeroModel, ?_⟩
    rw [← hcenterCoordinates]
    exact coordinates.left_inv attachment.normalForm.center_mem_source
  exact ⟨mem_extChartAt_source x, hcenterLocal⟩

theorem center_mem_interior_manifoldHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    x ∈ interior attachment.manifoldHandleBlock :=
  interior_maximal (manifoldOpenHandleBlock_subset_manifoldHandleBlock attachment)
    (isOpen_manifoldOpenHandleBlock attachment)
    (center_mem_manifoldOpenHandleBlock attachment)

theorem isCompact_manifoldHandleBlock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (attachment : LocalCellAttachmentAt I f x) :
    IsCompact attachment.manifoldHandleBlock := by
  have hmodel := isCompact_handleBlock (morseIndex I f x)
    (Module.finrank ℝ E - morseIndex I f x) attachment.radius
  have hlocal : IsCompact
      (localHandleBlock attachment.normalForm attachment.radius) := by
    exact hmodel.image_of_continuousOn
      (attachment.normalForm.standardHandleCoordinates.continuousOn_symm.mono
        attachment.block_subset_target)
  exact hlocal.image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono attachment.localBlock_subset_chartTarget)

theorem exists_handleCutoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} {x : M} (inner outer : LocalCellAttachmentAt I f x)
    (hsubset : inner.manifoldHandleBlock ⊆ manifoldOpenHandleBlock outer) :
    Nonempty (HandleCutoff I inner outer) := by
  let U := manifoldOpenHandleBlock outer
  let K := inner.manifoldHandleBlock
  have hU : IsOpen U := isOpen_manifoldOpenHandleBlock outer
  have hK : IsClosed K := (isCompact_manifoldHandleBlock inner).isClosed
  have hdisjoint : Disjoint Uᶜ K := by
    rw [Set.disjoint_left]
    intro y hyU hyK
    exact hyU (hsubset hyK)
  obtain ⟨cutoff, hzero, hone, hrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I hU.isClosed_compl hK hdisjoint
      (n := (⊤ : ℕ∞))
  have honeK : ∀ y ∈ K, cutoff y = 1 := by
    intro y hy
    exact hone.self_of_nhdsSet y hy
  have htsupport : tsupport (cutoff : M → ℝ) ⊆ U := by
    intro y hySupport
    by_contra hyU
    have hzeroAt : (cutoff : M → ℝ) =ᶠ[𝓝 y] 0 :=
      hzero.filter_mono (nhds_le_nhdsSet hyU)
    have hzeroSet : {z : M | cutoff z = 0} ∈ 𝓝 y := by
      change ∀ᶠ z in 𝓝 y, cutoff z = 0
      filter_upwards [hzeroAt] with z hz
      simpa using hz
    obtain ⟨V, hVzero, hV, hyV⟩ := mem_nhds_iff.mp hzeroSet
    rw [tsupport, mem_closure_iff] at hySupport
    obtain ⟨z, hzV, hzSupport⟩ := hySupport V hV hyV
    exact hzSupport (hVzero hzV)
  exact ⟨{
    toFun := cutoff
    smooth := cutoff.contMDiff
    eq_one := honeK
    tsupport_subset := htsupport
    nonneg := fun y => (hrange y).1
    le_one := fun y => (hrange y).2
  }⟩

structure SimultaneousLocalAttachments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (data : CriticalValueFiltration I f) (c : data.CriticalValue) where
  cellRadius : ℝ
  radius : ℝ
  bufferRadius : ℝ
  cellRadius_pos : 0 < cellRadius
  radius_pos : 0 < radius
  bufferRadius_pos : 0 < bufferRadius
  cellRadius_lt_radius : cellRadius < radius
  radius_lt_bufferRadius : radius < bufferRadius
  cellAttachments : ∀ x : CriticalFiber I f data c, LocalCellAttachmentAt I f x.1
  attachments : ∀ x : CriticalFiber I f data c, LocalCellAttachmentAt I f x.1
  bufferAttachments : ∀ x : CriticalFiber I f data c, LocalCellAttachmentAt I f x.1
  cell_normalForm : ∀ x, (cellAttachments x).normalForm = (attachments x).normalForm
  buffer_normalForm : ∀ x, (bufferAttachments x).normalForm = (attachments x).normalForm
  cell_attachment_radius : ∀ x, (cellAttachments x).radius = cellRadius
  attachment_radius : ∀ x, (attachments x).radius = radius
  buffer_attachment_radius : ∀ x, (bufferAttachments x).radius = bufferRadius
  pairwiseBufferDisjoint : Pairwise fun x y : CriticalFiber I f data c =>
    Disjoint (bufferAttachments x).manifoldHandleBlock
      (bufferAttachments y).manifoldHandleBlock
  pairwiseDisjoint : Pairwise fun x y : CriticalFiber I f data c =>
    Disjoint (attachments x).manifoldHandleBlock (attachments y).manifoldHandleBlock
  cellBlock_subset_handleBlock : ∀ x,
    (cellAttachments x).manifoldHandleBlock ⊆ (attachments x).manifoldHandleBlock
  handleBlock_subset_bufferBlock : ∀ x,
    (attachments x).manifoldHandleBlock ⊆ (bufferAttachments x).manifoldHandleBlock
  crossingLower_lt_lowerLevel : data.crossingLower c < c.1 - radius ^ 2
  upperLevel_lt_crossingUpper : c.1 + radius ^ 2 < data.crossingUpper c
  crossingLower_lt_bufferLowerLevel : data.crossingLower c < c.1 - 4 * bufferRadius ^ 2
  bufferUpperLevel_lt_crossingUpper : c.1 + bufferRadius ^ 2 < data.crossingUpper c

namespace SimultaneousLocalAttachments

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

def lowerLevel (family : SimultaneousLocalAttachments I f data c) : ℝ :=
  c.1 - family.radius ^ 2

def upperLevel (family : SimultaneousLocalAttachments I f data c) : ℝ :=
  c.1 + family.radius ^ 2

def bufferLowerLevel (family : SimultaneousLocalAttachments I f data c) : ℝ :=
  c.1 - 4 * family.bufferRadius ^ 2

def bufferUpperLevel (family : SimultaneousLocalAttachments I f data c) : ℝ :=
  c.1 + family.bufferRadius ^ 2

def cellBlockUnion (family : SimultaneousLocalAttachments I f data c) : Set M :=
  ⋃ x : CriticalFiber I f data c, (family.cellAttachments x).manifoldHandleBlock

def handleBlockUnion (family : SimultaneousLocalAttachments I f data c) : Set M :=
  ⋃ x : CriticalFiber I f data c, (family.attachments x).manifoldHandleBlock

def bufferBlockUnion (family : SimultaneousLocalAttachments I f data c) : Set M :=
  ⋃ x : CriticalFiber I f data c, (family.bufferAttachments x).manifoldHandleBlock

def openCellBlockUnion (family : SimultaneousLocalAttachments I f data c) : Set M :=
  ⋃ x : CriticalFiber I f data c,
    interior (family.cellAttachments x).manifoldHandleBlock

def centralComplement (family : SimultaneousLocalAttachments I f data c) : Set M :=
  closedBand f family.bufferLowerLevel family.bufferUpperLevel \ family.openCellBlockUnion

theorem cellBlockUnion_subset_handleBlockUnion
    (family : SimultaneousLocalAttachments I f data c) :
    family.cellBlockUnion ⊆ family.handleBlockUnion := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
  exact Set.mem_iUnion.mpr ⟨x, family.cellBlock_subset_handleBlock x hx⟩

theorem handleBlockUnion_subset_bufferBlockUnion
    (family : SimultaneousLocalAttachments I f data c) :
    family.handleBlockUnion ⊆ family.bufferBlockUnion := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
  exact Set.mem_iUnion.mpr ⟨x, family.handleBlock_subset_bufferBlock x hx⟩

theorem cellBlock_subset_openBufferBlock
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    (family.cellAttachments x).manifoldHandleBlock ⊆
      manifoldOpenHandleBlock (family.bufferAttachments x) := by
  intro y hy
  have hySource := (family.cellAttachments x).manifoldBlock_subset_chartSource hy
  refine ⟨hySource, ?_⟩
  rcases hy with ⟨v, ⟨z, hz, hzv⟩, hyv⟩
  have hvChartTarget : v ∈ (extChartAt I x.1).target :=
    (family.cellAttachments x).localBlock_subset_chartTarget ⟨z, hz, hzv⟩
  have hext : extChartAt I x.1 y = v := by
    rw [← hyv]
    exact (extChartAt I x.1).right_inv hvChartTarget
  change extChartAt I x.1 y ∈
    (family.bufferAttachments x).normalForm.standardHandleCoordinates.symm ''
      openHandleBlock (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.bufferAttachments x).radius
  rw [hext]
  have hnormal : (family.bufferAttachments x).normalForm =
      (family.cellAttachments x).normalForm :=
    (family.buffer_normalForm x).trans (family.cell_normalForm x).symm
  rw [hnormal]
  refine ⟨z, ?_, hzv⟩
  constructor
  · rw [Metric.mem_ball, dist_zero_right]
    have hznegative : ‖z.1‖ ≤ 2 * (family.cellAttachments x).radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
    rw [family.cell_attachment_radius x] at hznegative
    rw [family.buffer_attachment_radius x]
    linarith [family.cellRadius_lt_radius, family.radius_lt_bufferRadius]
  · rw [Metric.mem_ball, dist_zero_right]
    have hzpositive : ‖z.2‖ ≤ (family.cellAttachments x).radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
    rw [family.cell_attachment_radius x] at hzpositive
    rw [family.buffer_attachment_radius x]
    linarith [family.cellRadius_lt_radius, family.radius_lt_bufferRadius]

theorem handleBlock_subset_openBufferBlock
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    (family.attachments x).manifoldHandleBlock ⊆
      manifoldOpenHandleBlock (family.bufferAttachments x) := by
  intro y hy
  have hySource := (family.attachments x).manifoldBlock_subset_chartSource hy
  refine ⟨hySource, ?_⟩
  rcases hy with ⟨v, ⟨z, hz, hzv⟩, hyv⟩
  have hvChartTarget : v ∈ (extChartAt I x.1).target :=
    (family.attachments x).localBlock_subset_chartTarget ⟨z, hz, hzv⟩
  have hext : extChartAt I x.1 y = v := by
    rw [← hyv]
    exact (extChartAt I x.1).right_inv hvChartTarget
  change extChartAt I x.1 y ∈
    (family.bufferAttachments x).normalForm.standardHandleCoordinates.symm ''
      openHandleBlock (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.bufferAttachments x).radius
  rw [hext, family.buffer_normalForm x]
  refine ⟨z, ?_, hzv⟩
  constructor
  · rw [Metric.mem_ball, dist_zero_right]
    have hznegative : ‖z.1‖ ≤ 2 * (family.attachments x).radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.1
    rw [family.attachment_radius x] at hznegative
    rw [family.buffer_attachment_radius x]
    linarith [family.radius_lt_bufferRadius]
  · rw [Metric.mem_ball, dist_zero_right]
    have hzpositive : ‖z.2‖ ≤ (family.attachments x).radius := by
      simpa [handleBlock, Metric.mem_closedBall, dist_zero_right] using hz.2
    rw [family.attachment_radius x] at hzpositive
    rw [family.buffer_attachment_radius x]
    linarith [family.radius_lt_bufferRadius]

theorem pairwiseOpenBufferDisjoint
    (family : SimultaneousLocalAttachments I f data c) :
    Pairwise fun x y : CriticalFiber I f data c =>
      Disjoint (manifoldOpenHandleBlock (family.bufferAttachments x))
        (manifoldOpenHandleBlock (family.bufferAttachments y)) := by
  intro x y hxy
  exact (family.pairwiseBufferDisjoint hxy).mono
    (manifoldOpenHandleBlock_subset_manifoldHandleBlock (family.bufferAttachments x))
    (manifoldOpenHandleBlock_subset_manifoldHandleBlock (family.bufferAttachments y))

theorem isOpen_openCellBlockUnion
    (family : SimultaneousLocalAttachments I f data c) :
    IsOpen family.openCellBlockUnion := by
  exact isOpen_iUnion fun _ => isOpen_interior

theorem criticalPoint_mem_openCellBlockUnion
    (family : SimultaneousLocalAttachments I f data c) {x : M}
    (hxcritical : IsCriticalPoint I f x)
    (hxband : x ∈ closedBand f family.bufferLowerLevel family.bufferUpperLevel) :
    x ∈ family.openCellBlockUnion := by
  have hxCrossing : data.crossingLower c ≤ f x ∧ f x ≤ data.crossingUpper c := by
    exact ⟨family.crossingLower_lt_bufferLowerLevel.le.trans hxband.1,
      hxband.2.trans family.bufferUpperLevel_lt_crossingUpper.le⟩
  have hxvalue : f x = c.1 :=
    (data.criticalPoint_mem_crossing_iff c hxcritical).mp hxCrossing
  let critical : CriticalFiber I f data c := ⟨x, hxcritical, hxvalue⟩
  exact Set.mem_iUnion.mpr ⟨critical, by
    simpa [critical] using
      center_mem_interior_manifoldHandleBlock (family.cellAttachments critical)⟩

theorem isCompact_centralComplement
    [IsManifold I ∞ M] [CompactSpace M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsCompact family.centralComplement := by
  exact (isClosed_Icc.preimage hf.smooth.continuous).isCompact.diff
    family.isOpen_openCellBlockUnion

theorem centralComplement_noncritical
    (family : SimultaneousLocalAttachments I f data c) {x : M}
    (hx : x ∈ family.centralComplement) : ¬IsCriticalPoint I f x := by
  intro hxcritical
  exact hx.2 (family.criticalPoint_mem_openCellBlockUnion hxcritical hx.1)

def centralDescentRegion
    [IsManifold I ∞ M] [CompactSpace M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    CompactNoncriticalRegion I f where
  carrier := family.centralComplement
  isCompact_carrier := family.isCompact_centralComplement hf
  noncritical := fun _ hx => family.centralComplement_noncritical hx

theorem exists_centralComplementDescentField
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    Nonempty (NormalizedDescentFieldOn I f (family.centralDescentRegion hf)) :=
  exists_normalizedDescentFieldOn hf (family.centralDescentRegion hf)

theorem isCompact_cellBlockUnion
    [IsManifold I ∞ M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsCompact family.cellBlockUnion := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  simpa [cellBlockUnion] using
    (Finset.isCompact_biUnion (Finset.univ : Finset (CriticalFiber I f data c))
      (fun x _ => isCompact_manifoldHandleBlock (family.cellAttachments x)))

theorem isCompact_handleBlockUnion
    [IsManifold I ∞ M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsCompact family.handleBlockUnion := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  simpa [handleBlockUnion] using
    (Finset.isCompact_biUnion (Finset.univ : Finset (CriticalFiber I f data c))
      (fun x _ => isCompact_manifoldHandleBlock (family.attachments x)))

theorem isCompact_bufferBlockUnion
    [IsManifold I ∞ M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsCompact family.bufferBlockUnion := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  simpa [bufferBlockUnion] using
    (Finset.isCompact_biUnion (Finset.univ : Finset (CriticalFiber I f data c))
      (fun x _ => isCompact_manifoldHandleBlock (family.bufferAttachments x)))

theorem pairwiseCellDisjoint (family : SimultaneousLocalAttachments I f data c) :
    Pairwise fun x y : CriticalFiber I f data c =>
      Disjoint (family.cellAttachments x).manifoldHandleBlock
        (family.cellAttachments y).manifoldHandleBlock := by
  intro x y hxy
  exact (family.pairwiseBufferDisjoint hxy).mono
    ((family.cellBlock_subset_handleBlock x).trans
      (family.handleBlock_subset_bufferBlock x))
    ((family.cellBlock_subset_handleBlock y).trans
      (family.handleBlock_subset_bufferBlock y))

theorem isClosed_cellBlockUnion
    [IsManifold I ∞ M] [T2Space M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsClosed family.cellBlockUnion :=
  (family.isCompact_cellBlockUnion hf).isClosed

theorem isClosed_handleBlockUnion
    [IsManifold I ∞ M] [T2Space M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsClosed family.handleBlockUnion :=
  (family.isCompact_handleBlockUnion hf).isClosed

theorem isClosed_bufferBlockUnion
    [IsManifold I ∞ M] [T2Space M] (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsClosed family.bufferBlockUnion :=
  (family.isCompact_bufferBlockUnion hf).isClosed

abbrev cellDimension (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : ℕ :=
  (family.attachments x).cellDimension

@[simp]
theorem cellDimension_eq_morseIndex
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.cellDimension x = morseIndex I f x.1 := rfl

theorem lowerLevel_lt_value (family : SimultaneousLocalAttachments I f data c) :
    family.lowerLevel < c.1 := by
  dsimp [lowerLevel]
  nlinarith [family.radius_pos]

theorem value_lt_upperLevel (family : SimultaneousLocalAttachments I f data c) :
    c.1 < family.upperLevel := by
  dsimp [upperLevel]
  nlinarith [family.radius_pos]

theorem bufferLowerLevel_lt_lowerLevel
    (family : SimultaneousLocalAttachments I f data c) :
    family.bufferLowerLevel < family.lowerLevel := by
  have hsq : family.radius ^ 2 < family.bufferRadius ^ 2 :=
    (sq_lt_sq₀ family.radius_pos.le family.bufferRadius_pos.le).mpr
      family.radius_lt_bufferRadius
  dsimp [bufferLowerLevel, lowerLevel]
  nlinarith [sq_nonneg family.bufferRadius]

theorem upperLevel_lt_bufferUpperLevel
    (family : SimultaneousLocalAttachments I f data c) :
    family.upperLevel < family.bufferUpperLevel := by
  have hsq : family.radius ^ 2 < family.bufferRadius ^ 2 :=
    (sq_lt_sq₀ family.radius_pos.le family.bufferRadius_pos.le).mpr
      family.radius_lt_bufferRadius
  dsimp [upperLevel, bufferUpperLevel]
  linarith

theorem bufferBlock_mem_crossingBand
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    y ∈ closedBand f (data.crossingLower c) (data.crossingUpper c) := by
  let y' : (family.bufferAttachments x).manifoldHandleBlock := ⟨y, hy⟩
  have hnormal := (family.bufferAttachments x).normal_form_on_manifold_block y'
  have hlower := standardQuadratic_ge_on_handleBlock
    (family.bufferAttachments x).radius_pos.le
    ((family.bufferAttachments x).manifoldPairHomeomorphism y').2
  have hupper := (family.bufferAttachments x).manifoldHandleBlock_upper_sublevel hy
  rw [x.2.2] at hnormal hupper
  have hlower' : c.1 - 4 * (family.bufferAttachments x).radius ^ 2 ≤ f y := by
    rw [hnormal]
    linarith
  constructor
  · calc
      data.crossingLower c ≤ c.1 - 4 * family.bufferRadius ^ 2 :=
        family.crossingLower_lt_bufferLowerLevel.le
      _ = c.1 - 4 * (family.bufferAttachments x).radius ^ 2 := by
        rw [family.buffer_attachment_radius x]
      _ ≤ f y := hlower'
  · calc
      f y ≤ c.1 + (family.bufferAttachments x).radius ^ 2 := hupper
      _ = c.1 + family.bufferRadius ^ 2 := by
        rw [family.buffer_attachment_radius x]
      _ ≤ data.crossingUpper c := family.bufferUpperLevel_lt_crossingUpper.le

theorem bufferBlock_mem_bufferBand
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    y ∈ closedBand f family.bufferLowerLevel family.bufferUpperLevel := by
  let y' : (family.bufferAttachments x).manifoldHandleBlock := ⟨y, hy⟩
  have hnormal := (family.bufferAttachments x).normal_form_on_manifold_block y'
  have hlower := standardQuadratic_ge_on_handleBlock
    (family.bufferAttachments x).radius_pos.le
    ((family.bufferAttachments x).manifoldPairHomeomorphism y').2
  have hupper := (family.bufferAttachments x).manifoldHandleBlock_upper_sublevel hy
  rw [x.2.2] at hnormal hupper
  have hlower' : c.1 - 4 * (family.bufferAttachments x).radius ^ 2 ≤ f y := by
    rw [hnormal]
    linarith
  constructor
  · dsimp [bufferLowerLevel]
    rw [← family.buffer_attachment_radius x]
    exact hlower'
  · dsimp [bufferUpperLevel]
    rw [← family.buffer_attachment_radius x]
    exact hupper

abbrev CentralComplementFlow
    [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f) (family : SimultaneousLocalAttachments I f data c) :=
  CompleteNormalizedDescentFlowOn I f (family.centralDescentRegion hf)

theorem exists_centralComplementFlow
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    Nonempty (CentralComplementFlow hf family) := by
  letI : Nonempty M := ⟨(Classical.choice (criticalFiber_nonempty data c)).1⟩
  exact exists_completeNormalizedDescentFlowOn hf (family.centralDescentRegion hf)

abbrev FamilyHandleCutoff
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :=
  HandleCutoff I (family.attachments x) (family.bufferAttachments x)

theorem exists_familyHandleCutoff
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    Nonempty (FamilyHandleCutoff family x) := by
  exact exists_handleCutoff (family.attachments x) (family.bufferAttachments x)
    (family.handleBlock_subset_openBufferBlock x)

noncomputable def localBufferedHandleCollapse
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x) :
    C(Set.Icc (0 : ℝ) 1 × (family.bufferAttachments x).manifoldHandleBlock,
      (family.bufferAttachments x).manifoldHandleBlock) where
  toFun ty := by
    let outer := family.bufferAttachments x
    let z := outer.manifoldPairHomeomorphism ty.2
    let effective : Set.Icc (0 : ℝ) 1 :=
      ⟨(ty.1 : ℝ) * cutoff.toFun ty.2.1,
        mul_nonneg ty.1.2.1 (cutoff.nonneg ty.2.1),
        by nlinarith [ty.1.2.1, ty.1.2.2, cutoff.nonneg ty.2.1,
          cutoff.le_one ty.2.1]⟩
    let collapsed :
        handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) outer.radius :=
      ⟨handlePairCollapse family.radius effective z.1,
        handlePairCollapse_mem_handleBlock_of_outer family.radius_pos z.2⟩
    exact outer.manifoldPairHomeomorphism.symm collapsed
  continuous_toFun := by
    let outer := family.bufferAttachments x
    have htime : Continuous
        (fun ty : Set.Icc (0 : ℝ) 1 × outer.manifoldHandleBlock =>
          (ty.1 : ℝ) * cutoff.toFun ty.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (cutoff.smooth.continuous.comp
          (continuous_subtype_val.comp continuous_snd))
    have hpoint : Continuous
        (fun ty : Set.Icc (0 : ℝ) 1 × outer.manifoldHandleBlock =>
          (outer.manifoldPairHomeomorphism ty.2).1) :=
      continuous_subtype_val.comp
        (outer.manifoldPairHomeomorphism.continuous.comp continuous_snd)
    have hcollapsed : Continuous
        (fun ty : Set.Icc (0 : ℝ) 1 × outer.manifoldHandleBlock =>
          handlePairCollapse family.radius
            ((ty.1 : ℝ) * cutoff.toFun ty.2.1)
            (outer.manifoldPairHomeomorphism ty.2).1) := by
      have h1 := htime.prodMk hpoint
      have h2 := (continuous_handlePairCollapse (index := morseIndex I f x.1)
        (coindex := Module.finrank ℝ E - morseIndex I f x.1) family.radius_pos).comp h1
      exact h2
    exact outer.manifoldPairHomeomorphism.continuous_symm.comp
      (hcollapsed.subtype_mk _)

noncomputable def localBufferedHandleCollapseFormula
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (ty : Set.Icc (0 : ℝ) 1 × M) : M :=
  let outer := family.bufferAttachments x
  (extChartAt I x.1).symm
    (outer.normalForm.standardHandleCoordinates.symm
      (handlePairCollapse family.radius ((ty.1 : ℝ) * cutoff.toFun ty.2)
        (outer.normalForm.standardHandleCoordinates (extChartAt I x.1 ty.2))))

theorem localBufferedHandleCollapseFormula_eq
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (ty : Set.Icc (0 : ℝ) 1 × M)
    (hy : ty.2 ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.localBufferedHandleCollapseFormula x cutoff ty =
      (family.localBufferedHandleCollapse x cutoff (ty.1, ⟨ty.2, hy⟩)).1 := by
  rfl

theorem continuousOn_localBufferedHandleCollapseFormula
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x) :
    ContinuousOn (family.localBufferedHandleCollapseFormula x cutoff)
      (Set.univ ×ˢ (family.bufferAttachments x).manifoldHandleBlock) := by
  let K := (family.bufferAttachments x).manifoldHandleBlock
  rw [continuousOn_iff_continuous_restrict]
  let lift : ↥(Set.univ ×ˢ K) → Set.Icc (0 : ℝ) 1 × ↥K :=
    fun ty => (ty.1.1, ⟨ty.1.2, ty.2.2⟩)
  have hlift : Continuous lift := by
    exact continuous_fst.comp continuous_subtype_val |>.prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  have hlocal : Continuous (fun ty : ↥(Set.univ ×ˢ K) =>
      (family.localBufferedHandleCollapse x cutoff (lift ty)).1) :=
    continuous_subtype_val.comp
      ((family.localBufferedHandleCollapse x cutoff).continuous.comp hlift)
  apply hlocal.congr
  intro ty
  exact family.localBufferedHandleCollapseFormula_eq x cutoff ty.1 ty.2.2

theorem localBufferedHandleCollapse_eq_self_of_cutoff_eq_zero_aux
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1)
    (y : (family.bufferAttachments x).manifoldHandleBlock)
    (hy : cutoff.toFun y.1 = 0) :
    family.localBufferedHandleCollapse x cutoff (t, y) = y := by
  apply (family.bufferAttachments x).manifoldPairHomeomorphism.injective
  apply Subtype.ext
  simp [localBufferedHandleCollapse, hy, handlePairCollapse, radialScale]

noncomputable def localBufferedHandleCollapseOnM
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (ty : Set.Icc (0 : ℝ) 1 × M) : M := by
  classical
  exact if ty.2 ∈ (family.bufferAttachments x).manifoldHandleBlock then
      family.localBufferedHandleCollapseFormula x cutoff ty
    else ty.2

theorem continuous_localBufferedHandleCollapseOnM
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x) :
    Continuous (family.localBufferedHandleCollapseOnM x cutoff) := by
  classical
  let K := (family.bufferAttachments x).manifoldHandleBlock
  let S : Set (Set.Icc (0 : ℝ) 1 × M) := {ty | ty.2 ∈ K}
  have hKclosed : IsClosed K := (isCompact_manifoldHandleBlock
    (family.bufferAttachments x)).isClosed
  have hSclosed : IsClosed S := hKclosed.preimage continuous_snd
  change Continuous (fun ty : Set.Icc (0 : ℝ) 1 × M =>
    if ty.2 ∈ K then family.localBufferedHandleCollapseFormula x cutoff ty else ty.2)
  refine continuous_if (p := fun ty : Set.Icc (0 : ℝ) 1 × M => ty.2 ∈ K) ?_ ?_ ?_
  · intro ty htyFrontier
    have htyClosure : ty ∈ closure S := frontier_subset_closure htyFrontier
    have htyS : ty ∈ S := by
      rwa [hSclosed.closure_eq] at htyClosure
    have hyK : ty.2 ∈ K := htyS
    have hyCutoff : cutoff.toFun ty.2 = 0 := by
      by_contra hyNonzero
      have hySupport : ty.2 ∈ Function.support cutoff.toFun := hyNonzero
      have hyOpenBuffer := cutoff.tsupport_subset (subset_closure hySupport)
      let U := manifoldOpenHandleBlock (family.bufferAttachments x)
      have hUopen : IsOpen U := isOpen_manifoldOpenHandleBlock _
      have hUS : {ty : Set.Icc (0 : ℝ) 1 × M | ty.2 ∈ U} ⊆ S := by
        intro tz htz
        change tz.2 ∈ K
        exact manifoldOpenHandleBlock_subset_manifoldHandleBlock _ htz
      have hpreOpen : IsOpen {ty : Set.Icc (0 : ℝ) 1 × M | ty.2 ∈ U} :=
        hUopen.preimage continuous_snd
      have htyPreimage : ty ∈ {tz : Set.Icc (0 : ℝ) 1 × M | tz.2 ∈ U} :=
        hyOpenBuffer
      have htyInterior : ty ∈ interior S :=
        interior_maximal hUS hpreOpen htyPreimage
      exact Set.disjoint_left.mp disjoint_interior_frontier htyInterior htyFrontier
    calc
      family.localBufferedHandleCollapseFormula x cutoff ty =
          (family.localBufferedHandleCollapse x cutoff (ty.1, ⟨ty.2, hyK⟩)).1 :=
        family.localBufferedHandleCollapseFormula_eq x cutoff ty hyK
      _ = ty.2 := congrArg Subtype.val
        (family.localBufferedHandleCollapse_eq_self_of_cutoff_eq_zero_aux
          x cutoff ty.1 ⟨ty.2, hyK⟩ hyCutoff)
  · rw [hSclosed.closure_eq]
    change ContinuousOn (family.localBufferedHandleCollapseFormula x cutoff)
      {ty : Set.Icc (0 : ℝ) 1 × M | ty.2 ∈ K}
    rw [show {ty : Set.Icc (0 : ℝ) 1 × M | ty.2 ∈ K} =
        Set.univ ×ˢ K by ext ty; simp]
    exact family.continuousOn_localBufferedHandleCollapseFormula x cutoff
  · exact continuous_snd.continuousOn

@[simp]
theorem localBufferedHandleCollapseOnM_zero
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (y : M) :
    family.localBufferedHandleCollapseOnM x cutoff (⟨0, by simp⟩, y) = y := by
  classical
  by_cases hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock
  · rw [localBufferedHandleCollapseOnM, if_pos hy,
      family.localBufferedHandleCollapseFormula_eq x cutoff _ hy]
    have heq : family.localBufferedHandleCollapse x cutoff
        (⟨0, by simp⟩, ⟨y, hy⟩) = ⟨y, hy⟩ := by
      apply (family.bufferAttachments x).manifoldPairHomeomorphism.injective
      apply Subtype.ext
      simp [localBufferedHandleCollapse, handlePairCollapse, radialScale]
    exact congrArg Subtype.val heq
  · rw [localBufferedHandleCollapseOnM, if_neg hy]

theorem localBufferedHandleCollapseOnM_eq_self_of_not_mem_buffer
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∉ (family.bufferAttachments x).manifoldHandleBlock) :
    family.localBufferedHandleCollapseOnM x cutoff (t, y) = y := by
  rw [localBufferedHandleCollapseOnM, if_neg hy]

theorem localBufferedHandleCollapseOnM_mem_buffer
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.localBufferedHandleCollapseOnM x cutoff (t, y) ∈
      (family.bufferAttachments x).manifoldHandleBlock := by
  classical
  rw [localBufferedHandleCollapseOnM, if_pos hy,
    family.localBufferedHandleCollapseFormula_eq x cutoff _ hy]
  exact (family.localBufferedHandleCollapse x cutoff (t, ⟨y, hy⟩)).2

theorem localBufferedHandleCollapseOnM_eq_self_of_mem_other_buffer
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    {x j : CriticalFiber I f data c} (hxj : x ≠ j)
    (cutoff : FamilyHandleCutoff family j)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.localBufferedHandleCollapseOnM j cutoff (t, y) = y := by
  apply family.localBufferedHandleCollapseOnM_eq_self_of_not_mem_buffer
  intro hyj
  exact Set.disjoint_left.mp (family.pairwiseBufferDisjoint hxj) hy hyj

@[simp]
theorem localBufferedHandleCollapse_zero
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (y : (family.bufferAttachments x).manifoldHandleBlock) :
    family.localBufferedHandleCollapse x cutoff (⟨0, by simp⟩, y) = y := by
  apply (family.bufferAttachments x).manifoldPairHomeomorphism.injective
  apply Subtype.ext
  simp [localBufferedHandleCollapse, handlePairCollapse, radialScale]

theorem localBufferedHandleCollapse_eq_self_of_cutoff_eq_zero
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1)
    (y : (family.bufferAttachments x).manifoldHandleBlock)
    (hy : cutoff.toFun y.1 = 0) :
    family.localBufferedHandleCollapse x cutoff (t, y) = y := by
  apply (family.bufferAttachments x).manifoldPairHomeomorphism.injective
  apply Subtype.ext
  simp [localBufferedHandleCollapse, hy, handlePairCollapse, radialScale]

theorem localBufferedHandleCollapse_endpoint_mem_core
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    {y : M} (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    ((family.bufferAttachments x).manifoldPairHomeomorphism
      (family.localBufferedHandleCollapse x cutoff
        (⟨1, by simp⟩, ⟨y, family.handleBlock_subset_bufferBlock x hy⟩))).1 ∈
      cellCoreDisk (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
  let inner := family.attachments x
  let outer := family.bufferAttachments x
  let yInner : inner.manifoldHandleBlock := ⟨y, hy⟩
  let yOuter : outer.manifoldHandleBlock :=
    ⟨y, family.handleBlock_subset_bufferBlock x hy⟩
  have hcoordinates : (outer.manifoldPairHomeomorphism yOuter).1 =
      (inner.manifoldPairHomeomorphism yInner).1 := by
    change outer.normalForm.standardHandleCoordinates (extChartAt I x.1 y) =
      inner.normalForm.standardHandleCoordinates (extChartAt I x.1 y)
    rw [family.buffer_normalForm x]
  have hinnerBlock : (outer.manifoldPairHomeomorphism yOuter).1 ∈
      handleBlock (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
    rw [hcoordinates, ← family.attachment_radius x]
    exact (inner.manifoldPairHomeomorphism yInner).2
  have hcutoff : cutoff.toFun y = 1 := cutoff.eq_one y hy
  let zInner : HandleBlockType (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1) family.radius :=
    ⟨(outer.manifoldPairHomeomorphism yOuter).1, hinnerBlock⟩
  have hcore := (standardHandlePairDeformation _ _ family.radius family.radius_pos).endpoint_mem_core zInner
  simpa [localBufferedHandleCollapse, yOuter, zInner, hcutoff, cellProjection] using hcore

theorem localBufferedHandleCollapse_preserves_lower
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1)
    (y : (family.bufferAttachments x).manifoldHandleBlock)
    (hyLower : f y.1 ≤ family.lowerLevel) :
    f (family.localBufferedHandleCollapse x cutoff (t, y)).1 ≤ family.lowerLevel := by
  let outer := family.bufferAttachments x
  let z := outer.manifoldPairHomeomorphism y
  have hzLower : z.1 ∈ bufferedLowerHandlePiece
      (morseIndex I f x.1) (Module.finrank ℝ E - morseIndex I f x.1)
      family.radius outer.radius := by
    refine ⟨z.2, ?_⟩
    have hnormal := outer.normal_form_on_manifold_block y
    rw [x.2.2] at hnormal
    change f y.1 ≤ c.1 - family.radius ^ 2 at hyLower
    dsimp [lowerSublevel, lowerLevel]
    linarith
  let effective : Set.Icc (0 : ℝ) 1 :=
    ⟨(t : ℝ) * cutoff.toFun y.1,
      mul_nonneg t.2.1 (cutoff.nonneg y.1),
      by nlinarith [t.2.1, t.2.2, cutoff.nonneg y.1, cutoff.le_one y.1]⟩
  have hcollapsed := handlePairCollapse_mem_bufferedLowerHandlePiece
    family.radius_pos (t := effective) hzLower
  have hnormal := outer.normal_form_on_manifold_block
    (family.localBufferedHandleCollapse x cutoff (t, y))
  have hcoordinates :
      (outer.manifoldPairHomeomorphism
        (family.localBufferedHandleCollapse x cutoff (t, y))).1 =
        handlePairCollapse family.radius effective z.1 := by
    simp [localBufferedHandleCollapse, outer, z, effective]
  rw [x.2.2, hcoordinates] at hnormal
  have hquadratic : standardQuadratic (handlePairCollapse family.radius effective z.1) ≤
      -(family.radius ^ 2) := hcollapsed.2
  change f (family.localBufferedHandleCollapse x cutoff (t, y)).1 ≤
    c.1 - family.radius ^ 2
  rw [hnormal]
  linarith

theorem localBufferedHandleCollapseOnM_preserves_lower
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (cutoff : FamilyHandleCutoff family x)
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hyLower : f y ≤ family.lowerLevel) :
    f (family.localBufferedHandleCollapseOnM x cutoff (t, y)) ≤ family.lowerLevel := by
  classical
  by_cases hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock
  · rw [localBufferedHandleCollapseOnM, if_pos hy,
      family.localBufferedHandleCollapseFormula_eq x cutoff _ hy]
    exact family.localBufferedHandleCollapse_preserves_lower x cutoff t ⟨y, hy⟩ hyLower
  · rw [family.localBufferedHandleCollapseOnM_eq_self_of_not_mem_buffer
      x cutoff t hy]
    exact hyLower

noncomputable def bufferedHandleCollapseList
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x) :
    List (CriticalFiber I f data c) → Set.Icc (0 : ℝ) 1 × M → M
  | [], ty => ty.2
  | x :: xs, ty => family.localBufferedHandleCollapseOnM x (cutoff x)
      (ty.1, family.bufferedHandleCollapseList cutoff xs ty)

noncomputable def bufferedHandleCollapseListMap
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x) :
    List (CriticalFiber I f data c) → C(Set.Icc (0 : ℝ) 1 × M, M)
  | [] => ⟨fun ty => ty.2, continuous_snd⟩
  | x :: xs => {
      toFun := fun ty => family.localBufferedHandleCollapseOnM x (cutoff x)
        (ty.1, family.bufferedHandleCollapseListMap cutoff xs ty)
      continuous_toFun := (family.continuous_localBufferedHandleCollapseOnM x (cutoff x)).comp
        (continuous_fst.prodMk (family.bufferedHandleCollapseListMap cutoff xs).continuous)
    }

@[simp]
theorem bufferedHandleCollapseListMap_apply
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (xs : List (CriticalFiber I f data c)) (ty : Set.Icc (0 : ℝ) 1 × M) :
    family.bufferedHandleCollapseListMap cutoff xs ty =
      family.bufferedHandleCollapseList cutoff xs ty := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change family.localBufferedHandleCollapseOnM x (cutoff x)
          (ty.1, family.bufferedHandleCollapseListMap cutoff xs ty) =
        family.localBufferedHandleCollapseOnM x (cutoff x)
          (ty.1, family.bufferedHandleCollapseList cutoff xs ty)
      rw [ih]

theorem continuous_bufferedHandleCollapseList
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (xs : List (CriticalFiber I f data c)) :
    Continuous (family.bufferedHandleCollapseList cutoff xs) := by
  apply (family.bufferedHandleCollapseListMap cutoff xs).continuous.congr
  intro ty
  exact family.bufferedHandleCollapseListMap_apply cutoff xs ty

@[simp]
theorem bufferedHandleCollapseList_zero
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (xs : List (CriticalFiber I f data c)) (y : M) :
    family.bufferedHandleCollapseList cutoff xs (⟨0, by simp⟩, y) = y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [bufferedHandleCollapseList, ih,
        family.localBufferedHandleCollapseOnM_zero x (cutoff x)]

theorem bufferedHandleCollapseList_preserves_lower
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (xs : List (CriticalFiber I f data c))
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hy : f y ≤ family.lowerLevel) :
    f (family.bufferedHandleCollapseList cutoff xs (t, y)) ≤ family.lowerLevel := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
      rw [bufferedHandleCollapseList]
      exact family.localBufferedHandleCollapseOnM_preserves_lower
        x (cutoff x) t ih

theorem bufferedHandleCollapseList_eq_self_of_not_mem_bufferBlockUnion
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (xs : List (CriticalFiber I f data c))
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hy : y ∉ family.bufferBlockUnion) :
    family.bufferedHandleCollapseList cutoff xs (t, y) = y := by
  have hyComponent (x : CriticalFiber I f data c) :
      y ∉ (family.bufferAttachments x).manifoldHandleBlock := by
    intro hyx
    exact hy (Set.mem_iUnion.mpr ⟨x, hyx⟩)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [bufferedHandleCollapseList, ih,
        family.localBufferedHandleCollapseOnM_eq_self_of_not_mem_buffer
          x (cutoff x) t (hyComponent x)]

theorem bufferedHandleCollapseList_eq_self_of_mem_buffer_of_not_mem
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (x : CriticalFiber I f data c)
    (xs : List (CriticalFiber I f data c)) (hx : x ∉ xs)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapseList cutoff xs (t, y) = y := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
      have hjx : j ≠ x := by
        intro hjx
        subst j
        exact hx (by simp)
      have hxTail : x ∉ xs := by
        intro hmem
        exact hx (by simp [hmem])
      rw [bufferedHandleCollapseList,
        ih hxTail,
        family.localBufferedHandleCollapseOnM_eq_self_of_mem_other_buffer
          hjx.symm (cutoff j) t hy]

theorem bufferedHandleCollapseList_eq_local_of_mem_buffer
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (x : CriticalFiber I f data c)
    (xs : List (CriticalFiber I f data c)) (hxs : xs.Nodup) (hx : x ∈ xs)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapseList cutoff xs (t, y) =
      family.localBufferedHandleCollapseOnM x (cutoff x) (t, y) := by
  induction xs with
  | nil => simp at hx
  | cons j xs ih =>
      have hjNotMem : j ∉ xs := (List.nodup_cons.mp hxs).1
      have hxsNodup : xs.Nodup := (List.nodup_cons.mp hxs).2
      rcases eq_or_ne j x with rfl | hjx
      · have hxTail : j ∉ xs := hjNotMem
        rw [bufferedHandleCollapseList,
          family.bufferedHandleCollapseList_eq_self_of_mem_buffer_of_not_mem
            cutoff j xs hxTail t hy]
      · have hxTail : x ∈ xs := (List.mem_cons.mp hx).resolve_left hjx.symm
        rw [bufferedHandleCollapseList, ih hxsNodup hxTail]
        exact family.localBufferedHandleCollapseOnM_eq_self_of_mem_other_buffer
          hjx.symm (cutoff j) t
            (family.localBufferedHandleCollapseOnM_mem_buffer x (cutoff x) t hy)

noncomputable def chosenFamilyHandleCutoff
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : FamilyHandleCutoff family x :=
  Classical.choice (family.exists_familyHandleCutoff x)

noncomputable def bufferedHandleCollapse
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    C(Set.Icc (0 : ℝ) 1 × M, M) := by
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  exact {
    toFun := family.bufferedHandleCollapseList family.chosenFamilyHandleCutoff
      Finset.univ.toList
    continuous_toFun := family.continuous_bufferedHandleCollapseList
      family.chosenFamilyHandleCutoff _
  }

@[simp]
theorem bufferedHandleCollapse_zero
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) (y : M) :
    family.bufferedHandleCollapse hf (⟨0, by simp⟩, y) = y := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  change family.bufferedHandleCollapseList
    family.chosenFamilyHandleCutoff
      Finset.univ.toList (⟨0, by simp⟩, y) = y
  exact family.bufferedHandleCollapseList_zero _ _ y

theorem bufferedHandleCollapse_preserves_lower
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hy : f y ≤ family.lowerLevel) :
    f (family.bufferedHandleCollapse hf (t, y)) ≤ family.lowerLevel := by
  classical
  exact family.bufferedHandleCollapseList_preserves_lower _ _ t hy

theorem bufferedHandleCollapse_eq_self_of_not_mem_bufferBlockUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hy : y ∉ family.bufferBlockUnion) :
    family.bufferedHandleCollapse hf (t, y) = y := by
  classical
  exact family.bufferedHandleCollapseList_eq_self_of_not_mem_bufferBlockUnion _ _ t hy

theorem bufferedHandleCollapse_eq_local_of_mem_buffer
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapse hf (t, y) =
      family.localBufferedHandleCollapseOnM x
        (family.chosenFamilyHandleCutoff x) (t, y) := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  change family.bufferedHandleCollapseList family.chosenFamilyHandleCutoff
      Finset.univ.toList (t, y) = _
  exact family.bufferedHandleCollapseList_eq_local_of_mem_buffer
    family.chosenFamilyHandleCutoff x Finset.univ.toList (Finset.nodup_toList _)
      (by simp) t hy

theorem bufferedHandleCollapse_mem_buffer
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.bufferAttachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapse hf (t, y) ∈
      (family.bufferAttachments x).manifoldHandleBlock := by
  rw [family.bufferedHandleCollapse_eq_local_of_mem_buffer hf x t hy]
  exact family.localBufferedHandleCollapseOnM_mem_buffer
    x (family.chosenFamilyHandleCutoff x) t hy

theorem bufferedHandleCollapse_coordinates_of_mem_handle
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    (family.bufferAttachments x).normalForm.standardHandleCoordinates
        (extChartAt I x.1 (family.bufferedHandleCollapse hf (t, y))) =
      handlePairCollapse family.radius t
        ((family.bufferAttachments x).normalForm.standardHandleCoordinates
          (extChartAt I x.1 y)) := by
  let hyBuffer := family.handleBlock_subset_bufferBlock x hy
  rw [family.bufferedHandleCollapse_eq_local_of_mem_buffer hf x t hyBuffer,
    localBufferedHandleCollapseOnM, if_pos hyBuffer,
    family.localBufferedHandleCollapseFormula_eq x
      (family.chosenFamilyHandleCutoff x) _ hyBuffer]
  change ((family.bufferAttachments x).manifoldPairHomeomorphism
    (family.localBufferedHandleCollapse x (family.chosenFamilyHandleCutoff x)
      (t, ⟨y, hyBuffer⟩))).1 = _
  simp [localBufferedHandleCollapse,
    (family.chosenFamilyHandleCutoff x).eq_one y hy]

theorem bufferedHandleCollapse_mem_handleBlock
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapse hf (t, y) ∈
      (family.attachments x).manifoldHandleBlock := by
  let inner := family.attachments x
  let outer := family.bufferAttachments x
  let q := family.bufferedHandleCollapse hf (t, y)
  have hyBuffer := family.handleBlock_subset_bufferBlock x hy
  have hqBuffer : q ∈ outer.manifoldHandleBlock :=
    family.bufferedHandleCollapse_mem_buffer hf x t hyBuffer
  let yInner : inner.manifoldHandleBlock := ⟨y, hy⟩
  have hyCoordinates :
      outer.normalForm.standardHandleCoordinates (extChartAt I x.1 y) ∈
        handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
    rw [family.buffer_normalForm x, ← family.attachment_radius x]
    exact (inner.manifoldPairHomeomorphism yInner).2
  have hqCoordinates :
      outer.normalForm.standardHandleCoordinates (extChartAt I x.1 q) ∈
        handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
    rw [family.bufferedHandleCollapse_coordinates_of_mem_handle hf x t hy]
    exact handlePairCollapse_mem_handleBlock family.radius_pos hyCoordinates
  have hqChartSource := outer.manifoldBlock_subset_chartSource hqBuffer
  have hqOuterLocal : extChartAt I x.1 q ∈
      localHandleBlock outer.normalForm outer.radius :=
    (outer.manifoldChartHomeomorphism ⟨q, hqBuffer⟩).2
  have hqOuterSource := outer.localBlock_subset_source hqOuterLocal
  have hqInnerSource : extChartAt I x.1 q ∈
      inner.normalForm.standardHandleCoordinates.source := by
    rw [← family.buffer_normalForm x]
    exact hqOuterSource
  have hqInnerCoordinates :
      inner.normalForm.standardHandleCoordinates (extChartAt I x.1 q) ∈
        handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) inner.radius := by
    rw [← family.buffer_normalForm x, family.attachment_radius x]
    exact hqCoordinates
  refine ⟨extChartAt I x.1 q, ?_, (extChartAt I x.1).left_inv hqChartSource⟩
  refine ⟨inner.normalForm.standardHandleCoordinates (extChartAt I x.1 q),
    hqInnerCoordinates, ?_⟩
  exact inner.normalForm.standardHandleCoordinates.left_inv hqInnerSource

theorem bufferedHandleCollapse_endpoint_coordinates_mem_core
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    (family.bufferAttachments x).normalForm.standardHandleCoordinates
        (extChartAt I x.1 (family.bufferedHandleCollapse hf (⟨1, by simp⟩, y))) ∈
      cellCoreDisk (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
  let hyBuffer := family.handleBlock_subset_bufferBlock x hy
  rw [family.bufferedHandleCollapse_eq_local_of_mem_buffer hf x _ hyBuffer,
    localBufferedHandleCollapseOnM, if_pos hyBuffer,
    family.localBufferedHandleCollapseFormula_eq x
      (family.chosenFamilyHandleCutoff x) _ hyBuffer]
  exact family.localBufferedHandleCollapse_endpoint_mem_core
    x (family.chosenFamilyHandleCutoff x) hy

noncomputable def bufferedHandleProjection
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) : C(M, M) where
  toFun y := family.bufferedHandleCollapse hf (⟨1, by simp⟩, y)
  continuous_toFun := (family.bufferedHandleCollapse hf).continuous.comp
    (continuous_const.prodMk continuous_id)

noncomputable def bufferedHandleCollapseHomotopy
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    ContinuousMap.Homotopy (ContinuousMap.id M)
      (family.bufferedHandleProjection hf) where
  toFun := family.bufferedHandleCollapse hf
  continuous_toFun := (family.bufferedHandleCollapse hf).continuous
  map_zero_left y := family.bufferedHandleCollapse_zero hf y
  map_one_left _ := rfl

def manifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : Set M :=
  {y | y ∈ (family.attachments x).manifoldHandleBlock ∧
    (family.attachments x).normalForm.standardHandleCoordinates
        (extChartAt I x.1 y) ∈
      cellCoreDisk (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) family.radius}

def manifoldCellCoreBoundary
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : Set M :=
  {y | y ∈ (family.attachments x).manifoldHandleBlock ∧
    (family.attachments x).normalForm.standardHandleCoordinates
        (extChartAt I x.1 y) ∈
      cellCoreBoundary (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) family.radius}

@[simp]
theorem mem_manifoldCellCoreDisk_iff
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (y : M) :
    y ∈ family.manifoldCellCoreDisk x ↔
      y ∈ (family.attachments x).manifoldHandleBlock ∧
        (family.attachments x).normalForm.standardHandleCoordinates
            (extChartAt I x.1 y) ∈
          cellCoreDisk (morseIndex I f x.1)
            (Module.finrank ℝ E - morseIndex I f x.1) family.radius :=
  Iff.rfl

@[simp]
theorem mem_manifoldCellCoreBoundary_iff
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (y : M) :
    y ∈ family.manifoldCellCoreBoundary x ↔
      y ∈ (family.attachments x).manifoldHandleBlock ∧
        (family.attachments x).normalForm.standardHandleCoordinates
            (extChartAt I x.1 y) ∈
          cellCoreBoundary (morseIndex I f x.1)
            (Module.finrank ℝ E - morseIndex I f x.1) family.radius :=
  Iff.rfl

theorem manifoldCellCoreBoundary_subset_manifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.manifoldCellCoreBoundary x ⊆ family.manifoldCellCoreDisk x := by
  rintro y ⟨hyHandle, hyBoundary⟩
  exact ⟨hyHandle, Metric.sphere_subset_closedBall hyBoundary.1, hyBoundary.2⟩

theorem manifoldCellCoreDisk_subset_handleBlock
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.manifoldCellCoreDisk x ⊆
      (family.attachments x).manifoldHandleBlock := fun _ hy => hy.1

theorem manifoldCellCoreBoundary_subset_handleBlock
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.manifoldCellCoreBoundary x ⊆
      (family.attachments x).manifoldHandleBlock := fun _ hy => hy.1

def cellUnion (family : SimultaneousLocalAttachments I f data c) : Set M :=
  {y | f y ≤ family.lowerLevel} ∪ ⋃ x, family.manifoldCellCoreDisk x

abbrev CellUnionType (family : SimultaneousLocalAttachments I f data c) :=
  ↥family.cellUnion

theorem bufferedHandleCollapse_endpoint_mem_manifoldCellCoreDisk
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    family.bufferedHandleCollapse hf (⟨1, by simp⟩, y) ∈
      family.manifoldCellCoreDisk x := by
  constructor
  · exact family.bufferedHandleCollapse_mem_handleBlock hf x _ hy
  · rw [← family.buffer_normalForm x]
    exact family.bufferedHandleCollapse_endpoint_coordinates_mem_core hf x hy

theorem bufferedHandleCollapse_eq_self_of_mem_manifoldCellCoreDisk
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ family.manifoldCellCoreDisk x) :
    family.bufferedHandleCollapse hf (t, y) = y := by
  let outer := family.bufferAttachments x
  let q := family.bufferedHandleCollapse hf (t, y)
  have hyHandle := family.manifoldCellCoreDisk_subset_handleBlock x hy
  have hqHandle := family.bufferedHandleCollapse_mem_handleBlock hf x t hyHandle
  have hyBuffer := family.handleBlock_subset_bufferBlock x hyHandle
  have hqBuffer := family.handleBlock_subset_bufferBlock x hqHandle
  have hyCoreOuter : outer.normalForm.standardHandleCoordinates
      (extChartAt I x.1 y) ∈
        cellCoreDisk (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
    rw [family.buffer_normalForm x]
    exact hy.2
  have hcoordinates : outer.normalForm.standardHandleCoordinates
      (extChartAt I x.1 q) =
        outer.normalForm.standardHandleCoordinates (extChartAt I x.1 y) := by
    rw [family.bufferedHandleCollapse_coordinates_of_mem_handle hf x t hyHandle,
      handlePairCollapse_eq_self_of_mem_cellCoreDisk family.radius_pos t hyCoreOuter]
  let yOuter : outer.manifoldHandleBlock := ⟨y, hyBuffer⟩
  let qOuter : outer.manifoldHandleBlock := ⟨q, hqBuffer⟩
  have hhome : outer.manifoldPairHomeomorphism qOuter =
      outer.manifoldPairHomeomorphism yOuter := by
    apply Subtype.ext
    exact hcoordinates
  exact congrArg Subtype.val (outer.manifoldPairHomeomorphism.injective hhome)

theorem bufferedHandleCollapse_mem_cellUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M} (hy : y ∈ family.cellUnion) :
    family.bufferedHandleCollapse hf (t, y) ∈ family.cellUnion := by
  rcases hy with hyLower | hyCore
  · exact Or.inl (family.bufferedHandleCollapse_preserves_lower hf t hyLower)
  · rcases Set.mem_iUnion.mp hyCore with ⟨x, hx⟩
    rw [family.bufferedHandleCollapse_eq_self_of_mem_manifoldCellCoreDisk hf x t hx]
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, hx⟩)

noncomputable def localRadialMorseField
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (y : M) : TangentSpace I y :=
  transportedRadialMorseField (family.bufferAttachments x).normalForm
    family.cellRadius family.cellRadius_pos y

theorem contMDiffOn_localRadialMorseField
    [IsManifold I ∞ M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, family.localRadialMorseField x y⟩ : TangentBundle I M))
      (manifoldOpenHandleBlock (family.bufferAttachments x)) := by
  exact contMDiffOn_transportedRadialMorseField (family.bufferAttachments x)
    family.cellRadius family.cellRadius_pos

theorem localRadialMorseField_descent_nonpos
    [I.Boundaryless] [IsManifold I ∞ M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ manifoldOpenHandleBlock (family.bufferAttachments x)) :
    realMfderivAt I f y (family.localRadialMorseField x y) ≤ 0 := by
  rw [localRadialMorseField,
    realMfderivAt_transportedRadialMorseField hf (family.bufferAttachments x)
      family.cellRadius family.cellRadius_pos hy]
  exact standardQuadraticSlope_radialMorseField_nonpos
    family.cellRadius family.cellRadius_pos _

noncomputable def handleCompatibleField
    [IsManifold I ∞ M] [CompactSpace M] [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (y : M) : TangentSpace I y :=
  central.field.toFun y + ∑ x : CriticalFiber I f data c,
    (cutoff x).toFun y • (family.localRadialMorseField x y - central.field.toFun y)

theorem handleCompatibleField_eq_central_of_not_mem_bufferBlockUnion
    [IsManifold I ∞ M] [CompactSpace M] [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    {y : M} (hy : y ∉ family.bufferBlockUnion) :
    handleCompatibleField hf family central cutoff y = central.field.toFun y := by
  classical
  have hcutoff (x : CriticalFiber I f data c) : (cutoff x).toFun y = 0 := by
    by_contra hxy
    apply hy
    refine Set.mem_iUnion.mpr ⟨x,
      manifoldOpenHandleBlock_subset_manifoldHandleBlock
        (family.bufferAttachments x) ?_⟩
    exact (cutoff x).tsupport_subset (subset_closure hxy)
  simp only [handleCompatibleField, hcutoff, zero_smul, Finset.sum_const_zero, add_zero]

theorem contMDiff_handleCompatibleField
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x) :
    ContMDiff I I.tangent ∞
      (fun y => (⟨y, handleCompatibleField hf family central cutoff y⟩ :
        TangentBundle I M)) := by
  classical
  have hcorrection (x : CriticalFiber I f data c) :
      ContMDiff I I.tangent ∞
        (fun y => (⟨y, (cutoff x).toFun y •
          (family.localRadialMorseField x y - central.field.toFun y)⟩ :
            TangentBundle I M)) := by
    let U := manifoldOpenHandleBlock (family.bufferAttachments x)
    refine ContMDiffOn.smul_section_of_tsupport
      ((cutoff x).smooth.contMDiffOn (s := U))
      (isOpen_manifoldOpenHandleBlock (family.bufferAttachments x))
      (cutoff x).tsupport_subset ?_
    exact (family.contMDiffOn_localRadialMorseField x).sub_section
      central.field.smooth.contMDiffOn
  have hsum : ContMDiff I I.tangent ∞
      (fun y => (⟨y, ∑ x : CriticalFiber I f data c,
        (cutoff x).toFun y •
          (family.localRadialMorseField x y - central.field.toFun y)⟩ :
            TangentBundle I M)) := by
    exact ContMDiff.sum_section fun x _ => hcorrection x
  exact central.field.smooth.add_section hsum

theorem familyHandleCutoff_eq_zero_of_mem_other_openBuffer
    [IsManifold I ∞ M] [CompactSpace M]
    (family : SimultaneousLocalAttachments I f data c)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    {x j : CriticalFiber I f data c} (hxj : x ≠ j) {y : M}
    (hy : y ∈ manifoldOpenHandleBlock (family.bufferAttachments x)) :
    (cutoff j).toFun y = 0 := by
  by_contra hzero
  have hySupport : y ∈ Function.support (cutoff j).toFun := hzero
  have hyBufferJ := (cutoff j).tsupport_subset (subset_closure hySupport)
  exact Set.disjoint_left.mp (family.pairwiseOpenBufferDisjoint hxj) hy hyBufferJ

theorem handleCompatibleField_eq_local_on_handle
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (x : CriticalFiber I f data c) {y : M}
    (hy : y ∈ (family.attachments x).manifoldHandleBlock) :
    handleCompatibleField hf family central cutoff y = family.localRadialMorseField x y := by
  classical
  have hyOpen := family.handleBlock_subset_openBufferBlock x hy
  rw [handleCompatibleField, Finset.sum_eq_single x]
  · rw [(cutoff x).eq_one y hy]
    simp
  · intro j _ hjx
    rw [familyHandleCutoff_eq_zero_of_mem_other_openBuffer family cutoff
      hjx.symm hyOpen]
    simp
  · simp

theorem localRadialMorseField_unit_descent_of_not_mem_handle
    [I.Boundaryless] [IsManifold I ∞ M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) {y : M}
    (hyBuffer : y ∈ manifoldOpenHandleBlock (family.bufferAttachments x))
    (hyHandle : y ∉ (family.attachments x).manifoldHandleBlock) :
    realMfderivAt I f y (family.localRadialMorseField x y) = -1 := by
  let p : E := extChartAt I x.1 y
  let z := (family.bufferAttachments x).normalForm.standardHandleCoordinates p
  have hpSource : p ∈
      (family.bufferAttachments x).normalForm.standardHandleCoordinates.source :=
    manifoldOpenHandleBlock_coordinate_mem_source (family.bufferAttachments x) hyBuffer
  have hzOutside : z ∉ openHandleBlock (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1) family.cellRadius := by
    intro hz
    have hnormal : (family.cellAttachments x).normalForm =
        (family.bufferAttachments x).normalForm :=
      (family.cell_normalForm x).trans (family.buffer_normalForm x).symm
    have hyCell : y ∈ (family.cellAttachments x).manifoldHandleBlock := by
      refine ⟨p, ?_, (extChartAt I x.1).left_inv hyBuffer.1⟩
      refine ⟨z, ?_, ?_⟩
      · rw [family.cell_attachment_radius x]
        exact openHandleBlock_subset_handleBlock hz
      · rw [hnormal]
        exact (family.bufferAttachments x).normalForm.standardHandleCoordinates.left_inv hpSource
    exact hyHandle (family.cellBlock_subset_handleBlock x hyCell)
  rw [localRadialMorseField,
    realMfderivAt_transportedRadialMorseField hf (family.bufferAttachments x)
      family.cellRadius family.cellRadius_pos hyBuffer]
  exact standardQuadraticSlope_radialMorseField_eq_neg_one
    family.cellRadius family.cellRadius_pos hzOutside

theorem handleCompatibleField_unit_descent
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    {y : M} (hyBand : y ∈ closedBand f family.bufferLowerLevel family.bufferUpperLevel)
    (hyHandle : y ∉ family.handleBlockUnion) :
    realMfderivAt I f y (handleCompatibleField hf family central cutoff y) = -1 := by
  classical
  have hyComponent (x : CriticalFiber I f data c) :
      y ∉ (family.attachments x).manifoldHandleBlock := by
    intro hy
    exact hyHandle (Set.mem_iUnion.mpr ⟨x, hy⟩)
  have hyCell : y ∉ family.openCellBlockUnion := by
    intro hy
    rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
    exact hyComponent x (family.cellBlock_subset_handleBlock x (interior_subset hx))
  have hcentral : realMfderivAt I f y (central.field.toFun y) = -1 :=
    central.field.descent y ⟨hyBand, hyCell⟩
  calc
    realMfderivAt I f y (handleCompatibleField hf family central cutoff y) =
        realMfderivAt I f y (central.field.toFun y) +
          ∑ x : CriticalFiber I f data c, (cutoff x).toFun y *
            (realMfderivAt I f y (family.localRadialMorseField x y) -
              realMfderivAt I f y (central.field.toFun y)) := by
      simp only [handleCompatibleField, map_add, map_sum, map_smul, map_sub, smul_eq_mul]
    _ = -1 := by
      rw [hcentral]
      suffices (∑ x : CriticalFiber I f data c, (cutoff x).toFun y *
          (realMfderivAt I f y (family.localRadialMorseField x y) - -1)) = 0 by
        rw [this]
        ring
      apply Finset.sum_eq_zero
      intro x _
      by_cases hcutoff : (cutoff x).toFun y = 0
      · simp [hcutoff]
      · have hySupport : y ∈ Function.support (cutoff x).toFun := hcutoff
        have hyBuffer := (cutoff x).tsupport_subset (subset_closure hySupport)
        rw [family.localRadialMorseField_unit_descent_of_not_mem_handle hf x
          hyBuffer (hyComponent x)]
        ring

theorem handleCompatibleField_descent_nonpos
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    {y : M} (hyBand : y ∈ closedBand f family.bufferLowerLevel family.bufferUpperLevel) :
    realMfderivAt I f y (handleCompatibleField hf family central cutoff y) ≤ 0 := by
  by_cases hyHandle : y ∈ family.handleBlockUnion
  · rcases Set.mem_iUnion.mp hyHandle with ⟨x, hx⟩
    rw [family.handleCompatibleField_eq_local_on_handle hf central cutoff x hx]
    exact family.localRadialMorseField_descent_nonpos hf x
      (family.handleBlock_subset_openBufferBlock x hx)
  · rw [family.handleCompatibleField_unit_descent hf central cutoff hyBand hyHandle]
    norm_num

theorem handleCompatibleField_descent_nonpos_global
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    [Fintype (CriticalFiber I f data c)]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x)
    (y : M) :
    realMfderivAt I f y (handleCompatibleField hf family central cutoff y) ≤ 0 := by
  classical
  by_cases hactive : ∃ x : CriticalFiber I f data c, (cutoff x).toFun y ≠ 0
  · obtain ⟨x, hx⟩ := hactive
    have hySupport : y ∈ Function.support (cutoff x).toFun := hx
    have hyBuffer := (cutoff x).tsupport_subset (subset_closure hySupport)
    rw [handleCompatibleField, Finset.sum_eq_single x]
    · simp only [map_add, map_smul, map_sub, smul_eq_mul]
      have hcentral := central.field.descent_nonpos y
      have hlocal := family.localRadialMorseField_descent_nonpos hf x hyBuffer
      have hnonneg := (cutoff x).nonneg y
      have hle := (cutoff x).le_one y
      nlinarith
    · intro j _ hjx
      rw [familyHandleCutoff_eq_zero_of_mem_other_openBuffer family cutoff
        hjx.symm hyBuffer]
      simp
    · simp
  · push Not at hactive
    rw [handleCompatibleField]
    simp only [hactive, zero_smul, Finset.sum_const_zero, add_zero]
    exact central.field.descent_nonpos y

structure HandleCompatibleDescentField
    [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) where
  toFun : ∀ y : M, TangentSpace I y
  smooth : ContMDiff I I.tangent ∞
    (fun y => (⟨y, toFun y⟩ : TangentBundle I M))
  descent_nonpos : ∀ y : M, realMfderivAt I f y (toFun y) ≤ 0
  unit_descent : ∀ {y : M},
    y ∈ closedBand f family.bufferLowerLevel family.bufferUpperLevel →
      y ∉ family.handleBlockUnion →
        realMfderivAt I f y (toFun y) = -1
  eq_local_on_handle : ∀ (x : CriticalFiber I f data c) {y : M},
    y ∈ (family.attachments x).manifoldHandleBlock →
      toFun y = family.localRadialMorseField x y

theorem exists_handleCompatibleDescentField
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    Nonempty (HandleCompatibleDescentField hf family) := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  obtain ⟨central⟩ := family.exists_centralComplementFlow hf
  let cutoff : ∀ x : CriticalFiber I f data c, FamilyHandleCutoff family x :=
    fun x => Classical.choice (family.exists_familyHandleCutoff x)
  exact ⟨{
    toFun := handleCompatibleField hf family central cutoff
    smooth := contMDiff_handleCompatibleField hf family central cutoff
    descent_nonpos := family.handleCompatibleField_descent_nonpos_global hf central cutoff
    unit_descent := family.handleCompatibleField_unit_descent hf central cutoff
    eq_local_on_handle := family.handleCompatibleField_eq_local_on_handle hf central cutoff
  }⟩

structure CompleteHandleCompatibleFlow
    [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) where
  field : HandleCompatibleDescentField hf family
  flow : CompleteIntegralFlow I field.toFun

theorem exists_completeHandleCompatibleFlow
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    Nonempty (CompleteHandleCompatibleFlow hf family) := by
  letI : Nonempty M := ⟨(Classical.choice (criticalFiber_nonempty data c)).1⟩
  obtain ⟨field⟩ := family.exists_handleCompatibleDescentField hf
  obtain ⟨flow⟩ := exists_completeIntegralFlow field.toFun field.smooth
  exact ⟨⟨field, flow⟩⟩

def centralHandleUnion
    (family : SimultaneousLocalAttachments I f data c) : Set M :=
  {y | f y ≤ family.lowerLevel} ∪ family.handleBlockUnion

theorem isClosed_centralHandleUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsClosed family.centralHandleUnion :=
  (isClosed_Iic.preimage hf.smooth.continuous).union
    (family.isClosed_handleBlockUnion hf)

theorem cellUnion_subset_centralHandleUnion
    (family : SimultaneousLocalAttachments I f data c) :
    family.cellUnion ⊆ family.centralHandleUnion := by
  rintro y (hyLower | hyCore)
  · exact Or.inl hyLower
  · rcases Set.mem_iUnion.mp hyCore with ⟨x, hx⟩
    exact Or.inr (Set.mem_iUnion.mpr
      ⟨x, family.manifoldCellCoreDisk_subset_handleBlock x hx⟩)

theorem bufferedHandleCollapse_mem_centralHandleUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (t : Set.Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ family.centralHandleUnion) :
    family.bufferedHandleCollapse hf (t, y) ∈ family.centralHandleUnion := by
  rcases hy with hyLower | hyHandle
  · exact Or.inl (family.bufferedHandleCollapse_preserves_lower hf t hyLower)
  · rcases Set.mem_iUnion.mp hyHandle with ⟨x, hx⟩
    exact Or.inr (Set.mem_iUnion.mpr
      ⟨x, family.bufferedHandleCollapse_mem_handleBlock hf x t hx⟩)

theorem bufferedHandleProjection_mem_cellUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    {y : M} (hy : y ∈ family.centralHandleUnion) :
    family.bufferedHandleProjection hf y ∈ family.cellUnion := by
  rcases hy with hyLower | hyHandle
  · exact Or.inl (family.bufferedHandleCollapse_preserves_lower hf _ hyLower)
  · rcases Set.mem_iUnion.mp hyHandle with ⟨x, hx⟩
    exact Or.inr (Set.mem_iUnion.mpr
      ⟨x, family.bufferedHandleCollapse_endpoint_mem_manifoldCellCoreDisk hf x hx⟩)

theorem completeHandleCompatibleFlow_value_antitone
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family) (q : M) :
    Antitone (fun t => f (complete.flow.toFlow t q)) :=
  antitone_value_along_completeIntegralFlow hf complete.field.toFun complete.flow
    complete.field.descent_nonpos q

theorem centralHandleUnion_mem_nhdsGT
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family)
    (q : M) {t : ℝ} (ht : complete.flow.toFlow t q ∈ family.centralHandleUnion) :
    {s | complete.flow.toFlow s q ∈ family.centralHandleUnion} ∈ 𝓝[>] t := by
  let curve : ℝ → M := fun s => complete.flow.toFlow s q
  have hcurveContinuous : Continuous curve := (complete.flow.integral q).continuous
  rcases ht with htLower | htHandle
  · have hantitone := family.completeHandleCompatibleFlow_value_antitone hf complete q
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Or.inl ((hantitone hs.le).trans htLower)
  · rcases Set.mem_iUnion.mp htHandle with ⟨x, hx⟩
    by_cases htLower : f (curve t) ≤ family.lowerLevel
    · have hantitone := family.completeHandleCompatibleFlow_value_antitone hf complete q
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Or.inl ((hantitone hs.le).trans htLower)
    · let inner := family.attachments x
      let outer := family.bufferAttachments x
      have hyOpen : curve t ∈ manifoldOpenHandleBlock outer :=
        family.handleBlock_subset_openBufferBlock x hx
      let y' : inner.manifoldHandleBlock := ⟨curve t, hx⟩
      let z := (inner.manifoldPairHomeomorphism y').1
      have hzBlock : z ∈ handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) inner.radius :=
        (inner.manifoldPairHomeomorphism y').2
      have hzNegative : ‖z.1‖ ≤ 2 * family.radius := by
        have hz := hzBlock.1
        rw [Metric.mem_closedBall, dist_zero_right, family.attachment_radius x] at hz
        exact hz
      have hzPositive : ‖z.2‖ ≤ family.radius := by
        have hz := hzBlock.2
        rw [Metric.mem_closedBall, dist_zero_right, family.attachment_radius x] at hz
        exact hz
      have hzNegativeLt : ‖z.1‖ < 2 * family.radius := by
        by_contra hlt
        have heq : ‖z.1‖ = 2 * family.radius :=
          le_antisymm hzNegative (le_of_not_gt hlt)
        have hzLower : z ∈ lowerHandlePiece (morseIndex I f x.1)
            (Module.finrank ℝ E - morseIndex I f x.1) inner.radius := by
          constructor
          · exact hzBlock
          · apply negativeFace_mem_lowerSublevel inner.radius_pos.le
            · simpa only [inner, family.attachment_radius x] using heq
            · simpa only [inner, family.attachment_radius x] using hzPositive
        have hyLower := (inner.manifoldPairHomeomorphism_mem_lower_iff y').mp hzLower
        apply htLower
        simpa only [centralHandleUnion, Set.mem_setOf_eq, x.2.2, inner,
          family.attachment_radius x, lowerLevel] using hyLower.2
      have hnegativeValue : negativeCoordinateNormSq outer (curve t) = ‖z.1‖ ^ 2 := by
        change ‖(outer.normalForm.standardHandleCoordinates
          (extChartAt I x.1 (curve t))).1‖ ^ 2 = ‖z.1‖ ^ 2
        rw [family.buffer_normalForm x]
        rfl
      have hpositiveValue : positiveCoordinateNormSq outer (curve t) = ‖z.2‖ ^ 2 := by
        change ‖(outer.normalForm.standardHandleCoordinates
          (extChartAt I x.1 (curve t))).2‖ ^ 2 = ‖z.2‖ ^ 2
        rw [family.buffer_normalForm x]
        rfl
      have hnegativeAt : negativeCoordinateNormSq outer (curve t) <
          (2 * family.radius) ^ 2 := by
        rw [hnegativeValue]
        exact (sq_lt_sq₀ (norm_nonneg z.1) (mul_nonneg (by norm_num)
          family.radius_pos.le)).mpr hzNegativeLt
      have hbufferEvent : {s | curve s ∈ manifoldOpenHandleBlock outer} ∈ 𝓝 t :=
        hcurveContinuous.continuousAt.preimage_mem_nhds
          ((isOpen_manifoldOpenHandleBlock outer).mem_nhds hyOpen)
      have hnegativeEvent : {s | negativeCoordinateNormSq outer (curve s) <
          (2 * family.radius) ^ 2} ∈ 𝓝 t := by
        exact ((contMDiffAt_negativeCoordinateNormSq outer hyOpen).continuousAt.comp
          hcurveContinuous.continuousAt).preimage_mem_nhds
            (Iio_mem_nhds hnegativeAt)
      have hpositiveEvent : {s | positiveCoordinateNormSq outer (curve s) <
          family.radius ^ 2} ∈ 𝓝[>] t := by
        rcases hzPositive.lt_or_eq with hzPositiveLt | hzPositiveEq
        · have hpositiveAt : positiveCoordinateNormSq outer (curve t) <
              family.radius ^ 2 := by
            rw [hpositiveValue]
            exact (sq_lt_sq₀ (norm_nonneg z.2) family.radius_pos.le).mpr hzPositiveLt
          exact mem_nhdsWithin_of_mem_nhds (((contMDiffAt_positiveCoordinateNormSq outer hyOpen).continuousAt.comp
            hcurveContinuous.continuousAt).preimage_mem_nhds (Iio_mem_nhds hpositiveAt))
        · have hyPositiveFace :
              ‖(outer.normalForm.standardHandleCoordinates
                (extChartAt I x.1 (curve t))).2‖ = family.radius := by
            rw [family.buffer_normalForm x]
            exact hzPositiveEq
          have hderiv := hasDerivAt_along_completeIntegralFlow_of_mdifferentiableAt
            complete.field.toFun complete.flow q t
            ((contMDiffAt_positiveCoordinateNormSq outer hyOpen).mdifferentiableAt (by simp))
          rw [complete.field.eq_local_on_handle x hx, localRadialMorseField,
            realMfderivAt_positiveCoordinateNormSq_transportedRadialMorseField
              outer family.cellRadius family.cellRadius_pos hyOpen] at hderiv
          have hinward := radialMorseField_positiveFace_inward family.cellRadius_pos
            family.cellRadius_lt_radius hyPositiveFace
          have hslope : 2 *
              ⟪(outer.normalForm.standardHandleCoordinates
                  (extChartAt I x.1 (curve t))).2,
                (radialMorseField family.cellRadius family.cellRadius_pos
                  (outer.normalForm.standardHandleCoordinates
                    (extChartAt I x.1 (curve t)))).2⟫_ℝ < 0 :=
            mul_neg_of_pos_of_neg (by norm_num) hinward
          have hdecrease := eventually_lt_right_of_hasDerivAt_neg hderiv hslope
          filter_upwards [hdecrease] with s hs
          rw [hpositiveValue, hzPositiveEq] at hs
          exact hs
      filter_upwards [mem_nhdsWithin_of_mem_nhds hbufferEvent,
        mem_nhdsWithin_of_mem_nhds hnegativeEvent, hpositiveEvent] with s hsBuffer hsNegative hsPositive
      let p : E := extChartAt I x.1 (curve s)
      let zs := inner.normalForm.standardHandleCoordinates p
      have hpSourceOuter : p ∈ outer.normalForm.standardHandleCoordinates.source :=
        manifoldOpenHandleBlock_coordinate_mem_source outer hsBuffer
      have hpSourceInner : p ∈ inner.normalForm.standardHandleCoordinates.source := by
        rw [← family.buffer_normalForm x]
        exact hpSourceOuter
      have hsNegativeNorm : ‖zs.1‖ < 2 * family.radius := by
        change ‖(outer.normalForm.standardHandleCoordinates p).1‖ ^ 2 <
          (2 * family.radius) ^ 2 at hsNegative
        rw [family.buffer_normalForm x] at hsNegative
        exact (sq_lt_sq₀ (norm_nonneg zs.1)
          (mul_nonneg (by norm_num) family.radius_pos.le)).mp hsNegative
      have hsPositiveNorm : ‖zs.2‖ < family.radius := by
        change ‖(outer.normalForm.standardHandleCoordinates p).2‖ ^ 2 <
          family.radius ^ 2 at hsPositive
        rw [family.buffer_normalForm x] at hsPositive
        exact (sq_lt_sq₀ (norm_nonneg zs.2) family.radius_pos.le).mp hsPositive
      have hzsBlock : zs ∈ handleBlock (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) inner.radius := by
        constructor
        · rw [Metric.mem_closedBall, dist_zero_right, family.attachment_radius x]
          exact hsNegativeNorm.le
        · rw [Metric.mem_closedBall, dist_zero_right, family.attachment_radius x]
          exact hsPositiveNorm.le
      have hsInner : curve s ∈ inner.manifoldHandleBlock := by
        refine ⟨p, ⟨zs, hzsBlock, ?_⟩, ?_⟩
        · exact inner.normalForm.standardHandleCoordinates.left_inv hpSourceInner
        · exact (extChartAt I x.1).left_inv hsBuffer.1
      exact Or.inr (Set.mem_iUnion.mpr ⟨x, hsInner⟩)

theorem centralHandleUnion_forwardInvariant
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family) :
    IsForwardInvariant complete.flow.toFlow family.centralHandleUnion := by
  intro t ht q hq
  let S : Set ℝ := {s | complete.flow.toFlow s q ∈ family.centralHandleUnion}
  have hclosed : IsClosed (S ∩ Icc 0 t) := by
    apply IsClosed.inter _ isClosed_Icc
    exact family.isClosed_centralHandleUnion hf |>.preimage
      (complete.flow.integral q).continuous
  have hzero : 0 ∈ S := by
    change complete.flow.toFlow 0 q ∈ family.centralHandleUnion
    rw [complete.flow.toFlow.map_zero_apply]
    exact hq
  have hsubset : Icc (0 : ℝ) t ⊆ S :=
    hclosed.Icc_subset_of_forall_mem_nhdsWithin hzero (by
      intro s hs
      exact family.centralHandleUnion_mem_nhdsGT hf complete q hs.1)
  exact hsubset ⟨ht, le_rfl⟩

theorem exact_descent_of_completeHandleCompatibleFlow
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family)
    (q : M) {T : ℝ} (_hT : 0 ≤ T)
    (hunit : ∀ s ∈ Icc 0 T,
      realMfderivAt I f (complete.flow.toFlow s q)
        (complete.field.toFun (complete.flow.toFlow s q)) = -1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    f (complete.flow.toFlow t q) = f q - t := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let g : ℝ → ℝ := fun s => f (complete.flow.toFlow s q)
  have hgDifferentiable : Differentiable ℝ g := fun s =>
    (hasDerivAt_along_completeIntegralFlow hf complete.field.toFun complete.flow q s).differentiableAt
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope g htpos
    hgDifferentiable.continuous.continuousOn hgDifferentiable.differentiableOn
  have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hderiv := hasDerivAt_along_completeIntegralFlow hf complete.field.toFun
    complete.flow q s
  rw [hderiv.deriv, hunit s hsIcc] at hslope
  dsimp [g] at hslope
  rw [complete.flow.toFlow.map_zero_apply, sub_zero] at hslope
  field_simp [ht0] at hslope
  linarith

theorem stoppedFlow_mem_centralHandleUnion
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family)
    (q : M) (hqUpper : f q ≤ family.upperLevel) :
    complete.flow.toFlow (stoppingTime f family.lowerLevel q) q ∈
      family.centralHandleUnion := by
  by_cases hqLower : f q ≤ family.lowerLevel
  · rw [stoppingTime_eq_zero_of_le hqLower, complete.flow.toFlow.map_zero_apply]
    exact Or.inl hqLower
  · let T : ℝ := f q - family.lowerLevel
    have hTpos : 0 < T := sub_pos.mpr (lt_of_not_ge hqLower)
    have hstop : stoppingTime f family.lowerLevel q = T :=
      stoppingTime_eq_sub_of_le (le_of_lt (lt_of_not_ge hqLower))
    rw [hstop]
    by_contra hendpoint
    have havoid (s : ℝ) (hs : s ∈ Icc 0 T) :
        complete.flow.toFlow s q ∉ family.centralHandleUnion := by
      intro hsUnion
      have hremain : 0 ≤ T - s := sub_nonneg.mpr hs.2
      have hforward := family.centralHandleUnion_forwardInvariant hf complete hremain hsUnion
      apply hendpoint
      simpa only [← complete.flow.toFlow.map_add, sub_add_cancel] using hforward
    have hantitone := family.completeHandleCompatibleFlow_value_antitone hf complete q
    have hunit (s : ℝ) (hs : s ∈ Icc 0 T) :
        realMfderivAt I f (complete.flow.toFlow s q)
          (complete.field.toFun (complete.flow.toFlow s q)) = -1 := by
      have hsAvoid := havoid s hs
      have hsLower : family.lowerLevel < f (complete.flow.toFlow s q) := by
        exact lt_of_not_ge fun h => hsAvoid (Or.inl h)
      have hsUpper : f (complete.flow.toFlow s q) ≤ family.upperLevel := by
        have hle : f (complete.flow.toFlow s q) ≤ f q := by
          simpa only [complete.flow.toFlow.map_zero_apply] using hantitone hs.1
        exact hle.trans hqUpper
      have hsBand : complete.flow.toFlow s q ∈
          closedBand f family.bufferLowerLevel family.bufferUpperLevel :=
        ⟨family.bufferLowerLevel_lt_lowerLevel.le.trans hsLower.le,
          hsUpper.trans family.upperLevel_lt_bufferUpperLevel.le⟩
      apply complete.field.unit_descent hsBand
      intro hsHandle
      exact hsAvoid (Or.inr hsHandle)
    have hdescent := family.exact_descent_of_completeHandleCompatibleFlow hf complete q
      hTpos.le hunit (t := T) ⟨hTpos.le, le_rfl⟩
    apply hendpoint
    left
    change f (complete.flow.toFlow T q) ≤ family.lowerLevel
    rw [hdescent]
    dsimp [T]
    linarith

abbrev CentralHandleUnionType
    (family : SimultaneousLocalAttachments I f data c) :=
  ↥family.centralHandleUnion

noncomputable def centralHandleUnionToCellUnion
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CentralHandleUnionType, family.CellUnionType) where
  toFun y := ⟨family.bufferedHandleProjection hf y.1,
    family.bufferedHandleProjection_mem_cellUnion hf y.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((family.bufferedHandleProjection hf).continuous.comp continuous_subtype_val) _

def cellUnionToCentralHandleUnion
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellUnionType, family.CentralHandleUnionType) where
  toFun y := ⟨y.1, family.cellUnion_subset_centralHandleUnion y.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

@[simp]
theorem centralHandleUnionToCellUnion_apply
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (y : family.CentralHandleUnionType) :
    (family.centralHandleUnionToCellUnion hf y).1 =
      family.bufferedHandleProjection hf y.1 := rfl

@[simp]
theorem cellUnionToCentralHandleUnion_apply
    (family : SimultaneousLocalAttachments I f data c)
    (y : family.CellUnionType) :
    (family.cellUnionToCentralHandleUnion y).1 = y.1 := rfl

noncomputable def centralHandleUnionCellUnionHomotopy
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    ContinuousMap.Homotopy (ContinuousMap.id family.CentralHandleUnionType)
      (family.cellUnionToCentralHandleUnion.comp
        (family.centralHandleUnionToCellUnion hf)) where
  toFun ty := ⟨family.bufferedHandleCollapse hf (ty.1, ty.2.1),
    family.bufferedHandleCollapse_mem_centralHandleUnion hf ty.1 ty.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (family.bufferedHandleCollapse hf).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left y := by
    apply Subtype.ext
    exact family.bufferedHandleCollapse_zero hf y.1
  map_one_left _ := rfl

noncomputable def cellUnionBufferedHomotopy
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    ContinuousMap.Homotopy (ContinuousMap.id family.CellUnionType)
      ((family.centralHandleUnionToCellUnion hf).comp
        family.cellUnionToCentralHandleUnion) where
  toFun ty := ⟨family.bufferedHandleCollapse hf (ty.1, ty.2.1),
    family.bufferedHandleCollapse_mem_cellUnion hf ty.1 ty.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (family.bufferedHandleCollapse hf).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left y := by
    apply Subtype.ext
    exact family.bufferedHandleCollapse_zero hf y.1
  map_one_left _ := rfl

@[simp]
theorem centralHandleUnionCellUnionHomotopy_apply
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (ty : Set.Icc (0 : ℝ) 1 × family.CentralHandleUnionType) :
    (family.centralHandleUnionCellUnionHomotopy hf ty).1 =
      family.bufferedHandleCollapse hf (ty.1, ty.2.1) := rfl

@[simp]
theorem cellUnionBufferedHomotopy_apply
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (ty : Set.Icc (0 : ℝ) 1 × family.CellUnionType) :
    (family.cellUnionBufferedHomotopy hf ty).1 =
      family.bufferedHandleCollapse hf (ty.1, ty.2.1) := rfl

noncomputable def centralHandleUnionCellUnionEquivalence
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    family.CentralHandleUnionType ≃ₕ family.CellUnionType where
  toFun := family.centralHandleUnionToCellUnion hf
  invFun := family.cellUnionToCentralHandleUnion
  left_inv := ⟨(family.centralHandleUnionCellUnionHomotopy hf).symm⟩
  right_inv := ⟨(family.cellUnionBufferedHomotopy hf).symm⟩

theorem centralHandleUnion_subset_upperSublevel
    (family : SimultaneousLocalAttachments I f data c) :
    family.centralHandleUnion ⊆ {y | f y ≤ family.upperLevel} := by
  rintro y (hyLower | hyHandle)
  · exact hyLower.trans (family.lowerLevel_lt_value.le.trans family.value_lt_upperLevel.le)
  · rcases Set.mem_iUnion.mp hyHandle with ⟨x, hx⟩
    have hupper := (family.attachments x).manifoldHandleBlock_upper_sublevel hx
    simpa only [x.2.2, family.attachment_radius x, upperLevel] using hupper

def centralHandleUnionInclusion
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CentralHandleUnionType, SublevelType f family.upperLevel) where
  toFun y := ⟨y.1, family.centralHandleUnion_subset_upperSublevel y.2⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

def centralHandleRetraction
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family) :
    C(SublevelType f family.upperLevel, family.CentralHandleUnionType) where
  toFun q := ⟨complete.flow.toFlow (stoppingTime f family.lowerLevel q.1) q.1,
    family.stoppedFlow_mem_centralHandleUnion hf complete q.1 q.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact complete.flow.toFlow.continuous
      ((continuous_stoppingTime hf.smooth.continuous family.lowerLevel).comp
        continuous_subtype_val) continuous_subtype_val

def centralHandleUpperHomotopy
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family) :
    ContinuousMap.Homotopy (ContinuousMap.id (SublevelType f family.upperLevel))
      (family.centralHandleUnionInclusion.comp
        (family.centralHandleRetraction hf complete)) where
  toFun tq := ⟨complete.flow.toFlow
      ((tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1) tq.2.1, by
    have htime : 0 ≤ (tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1 :=
      mul_nonneg tq.1.2.1 (stoppingTime_nonneg f family.lowerLevel tq.2.1)
    have hantitone := family.completeHandleCompatibleFlow_value_antitone hf complete tq.2.1
    have hle : f (complete.flow.toFlow
        ((tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1) tq.2.1) ≤ f tq.2.1 := by
      simpa only [complete.flow.toFlow.map_zero_apply] using hantitone htime
    exact hle.trans tq.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hpoint : Continuous
        (fun tq : Set.Icc (0 : ℝ) 1 × SublevelType f family.upperLevel => tq.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have htime : Continuous
        (fun tq : Set.Icc (0 : ℝ) 1 × SublevelType f family.upperLevel =>
          (tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_stoppingTime hf.smooth.continuous family.lowerLevel).comp hpoint)
    exact complete.flow.toFlow.continuous htime hpoint
  map_zero_left q := by
    apply Subtype.ext
    simp
  map_one_left q := by
    apply Subtype.ext
    change complete.flow.toFlow (1 * stoppingTime f family.lowerLevel q.1) q.1 =
      complete.flow.toFlow (stoppingTime f family.lowerLevel q.1) q.1
    rw [one_mul]

def centralHandleUnionHomotopy
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (complete : CompleteHandleCompatibleFlow hf family) :
    ContinuousMap.Homotopy (ContinuousMap.id family.CentralHandleUnionType)
      ((family.centralHandleRetraction hf complete).comp
        family.centralHandleUnionInclusion) where
  toFun tq := ⟨complete.flow.toFlow
      ((tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1) tq.2.1, by
    apply family.centralHandleUnion_forwardInvariant hf complete
    · exact mul_nonneg tq.1.2.1 (stoppingTime_nonneg f family.lowerLevel tq.2.1)
    · exact tq.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hpoint : Continuous
        (fun tq : Set.Icc (0 : ℝ) 1 × family.CentralHandleUnionType => tq.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have htime : Continuous
        (fun tq : Set.Icc (0 : ℝ) 1 × family.CentralHandleUnionType =>
          (tq.1 : ℝ) * stoppingTime f family.lowerLevel tq.2.1) :=
      (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_stoppingTime hf.smooth.continuous family.lowerLevel).comp hpoint)
    exact complete.flow.toFlow.continuous htime hpoint
  map_zero_left q := by
    apply Subtype.ext
    simp
  map_one_left q := by
    apply Subtype.ext
    change complete.flow.toFlow (1 * stoppingTime f family.lowerLevel q.1) q.1 =
      complete.flow.toFlow (stoppingTime f family.lowerLevel q.1) q.1
    rw [one_mul]

noncomputable def centralHandleUnionEquivalence
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    family.CentralHandleUnionType ≃ₕ SublevelType f family.upperLevel := by
  let complete := Classical.choice (family.exists_completeHandleCompatibleFlow hf)
  exact {
    toFun := family.centralHandleUnionInclusion
    invFun := family.centralHandleRetraction hf complete
    left_inv := ⟨(family.centralHandleUnionHomotopy hf complete).symm⟩
    right_inv := ⟨(family.centralHandleUpperHomotopy hf complete).symm⟩
  }

theorem exact_descent_while_avoiding_openCellBlock
    [IsManifold I ∞ M] [CompactSpace M]
    (hf : IsMorseFunction I f) (family : SimultaneousLocalAttachments I f data c)
    (central : CentralComplementFlow hf family)
    (x : M) (hxl : family.lowerLevel ≤ f x) (hxu : f x ≤ family.upperLevel)
    (havoid : ∀ s,
      s ∈ Icc 0 (f x - family.lowerLevel) →
      f (central.flow.toFlow s x) ∈ Icc family.bufferLowerLevel family.bufferUpperLevel →
        central.flow.toFlow s x ∉ family.openCellBlockUnion)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ f x - family.lowerLevel) :
    f (central.flow.toFlow t x) = f x - t := by
  apply exact_descent_of_completeIntegralFlowOn hf
    family.bufferLowerLevel_lt_lowerLevel family.upperLevel_lt_bufferUpperLevel
    (family.centralDescentRegion hf) central.field central.flow x hxl hxu
  · intro s hsInterval hs
    exact ⟨hs, havoid s hsInterval hs⟩
  · exact ht0
  · exact htT

end SimultaneousLocalAttachments

theorem exists_simultaneousLocalAttachments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    Nonempty (SimultaneousLocalAttachments I f data c) := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  letI : Nonempty (CriticalFiber I f data c) := criticalFiber_nonempty data c
  obtain ⟨initial, hinitialDisjoint⟩ :=
    exists_pairwiseDisjoint_localAttachments hf data c
  let minRadius : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun x => (initial x).radius)
  have hminRadius : 0 < minRadius := by
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun x _ => (initial x).radius_pos
  let margin : ℝ := min (c.1 - data.crossingLower c) (data.crossingUpper c - c.1)
  have hmargin : 0 < margin := by
    exact lt_min (sub_pos.mpr (data.crossingLower_lt_value c))
      (sub_pos.mpr (data.value_lt_crossingUpper c))
  let scale : ℝ := min minRadius (Real.sqrt margin)
  have hscale : 0 < scale := lt_min hminRadius (Real.sqrt_pos.2 hmargin)
  let cellRadius : ℝ := scale / 16
  let radius : ℝ := scale / 8
  let bufferRadius : ℝ := scale / 4
  have hcellRadius : 0 < cellRadius := by dsimp [cellRadius]; positivity
  have hradius : 0 < radius := by dsimp [radius]; positivity
  have hbufferRadius : 0 < bufferRadius := by dsimp [bufferRadius]; positivity
  have hcellRadius_lt_radius : cellRadius < radius := by
    dsimp [cellRadius, radius]
    linarith
  have hradius_lt_bufferRadius : radius < bufferRadius := by
    dsimp [radius, bufferRadius]
    linarith
  have hbufferRadius_lt_scale : bufferRadius < scale := by
    dsimp [bufferRadius]
    linarith
  have hbufferRadius_le_minRadius : bufferRadius ≤ minRadius :=
    hbufferRadius_lt_scale.le.trans (min_le_left _ _)
  have hbufferRadius_le (x : CriticalFiber I f data c) :
      bufferRadius ≤ (initial x).radius :=
    hbufferRadius_le_minRadius.trans (Finset.inf'_le (fun x => (initial x).radius)
      (Finset.mem_univ x))
  have hradius_le (x : CriticalFiber I f data c) : radius ≤ (initial x).radius :=
    hradius_lt_bufferRadius.le.trans (hbufferRadius_le x)
  have hcellRadius_le (x : CriticalFiber I f data c) :
      cellRadius ≤ (initial x).radius :=
    hcellRadius_lt_radius.le.trans (hradius_le x)
  let cellAttachments := fun x : CriticalFiber I f data c =>
    restrictRadius (initial x) cellRadius hcellRadius (hcellRadius_le x)
  let attachments := fun x : CriticalFiber I f data c =>
    restrictRadius (initial x) radius hradius (hradius_le x)
  let bufferAttachments := fun x : CriticalFiber I f data c =>
    restrictRadius (initial x) bufferRadius hbufferRadius (hbufferRadius_le x)
  have hpairwiseBuffer : Pairwise fun x y : CriticalFiber I f data c =>
      Disjoint (bufferAttachments x).manifoldHandleBlock
        (bufferAttachments y).manifoldHandleBlock := by
    intro x y hxy
    exact (hinitialDisjoint hxy).mono
      (manifoldHandleBlock_restrictRadius_subset (initial x) bufferRadius
        hbufferRadius (hbufferRadius_le x))
      (manifoldHandleBlock_restrictRadius_subset (initial y) bufferRadius
        hbufferRadius (hbufferRadius_le y))
  have hpairwise : Pairwise fun x y : CriticalFiber I f data c =>
      Disjoint (attachments x).manifoldHandleBlock (attachments y).manifoldHandleBlock := by
    intro x y hxy
    exact (hinitialDisjoint hxy).mono
      (manifoldHandleBlock_restrictRadius_subset (initial x) radius hradius (hradius_le x))
      (manifoldHandleBlock_restrictRadius_subset (initial y) radius hradius (hradius_le y))
  have hbufferRadius_sqrt : bufferRadius < Real.sqrt margin :=
    hbufferRadius_lt_scale.trans_le (min_le_right _ _)
  have hbufferRadius_sq : bufferRadius ^ 2 < margin := by
    rw [← Real.sq_sqrt hmargin.le]
    exact (sq_lt_sq₀ hbufferRadius.le (Real.sqrt_nonneg margin)).mpr
      hbufferRadius_sqrt
  have hfour_bufferRadius_sq : 4 * bufferRadius ^ 2 < margin := by
    have hscale_sqrt : scale ≤ Real.sqrt margin := min_le_right _ _
    have hscale_sq : scale ^ 2 ≤ margin := by
      rw [← Real.sq_sqrt hmargin.le]
      exact (sq_le_sq₀ hscale.le (Real.sqrt_nonneg margin)).mpr hscale_sqrt
    dsimp [bufferRadius]
    nlinarith
  have hradius_sq : radius ^ 2 < margin :=
    (sq_lt_sq₀ hradius.le hbufferRadius.le).mpr hradius_lt_bufferRadius |>.trans
      hbufferRadius_sq
  refine ⟨{
    cellRadius := cellRadius
    radius := radius
    bufferRadius := bufferRadius
    cellRadius_pos := hcellRadius
    radius_pos := hradius
    bufferRadius_pos := hbufferRadius
    cellRadius_lt_radius := hcellRadius_lt_radius
    radius_lt_bufferRadius := hradius_lt_bufferRadius
    cellAttachments := cellAttachments
    attachments := attachments
    bufferAttachments := bufferAttachments
    cell_normalForm := fun _ => rfl
    buffer_normalForm := fun _ => rfl
    cell_attachment_radius := fun _ => rfl
    attachment_radius := fun _ => rfl
    buffer_attachment_radius := fun _ => rfl
    pairwiseBufferDisjoint := hpairwiseBuffer
    pairwiseDisjoint := hpairwise
    cellBlock_subset_handleBlock := fun x => by
      rintro y ⟨v, ⟨z, hz, hv⟩, hy⟩
      exact ⟨v, ⟨z, handleBlock_mono hcellRadius_lt_radius.le hz, hv⟩, hy⟩
    handleBlock_subset_bufferBlock := fun x => by
      rintro y ⟨v, ⟨z, hz, hv⟩, hy⟩
      exact ⟨v, ⟨z, handleBlock_mono hradius_lt_bufferRadius.le hz, hv⟩, hy⟩
    crossingLower_lt_lowerLevel := by
      have := hradius_sq.trans_le (min_le_left _ _)
      linarith
    upperLevel_lt_crossingUpper := by
      have := hradius_sq.trans_le (min_le_right _ _)
      linarith
    crossingLower_lt_bufferLowerLevel := by
      have := hfour_bufferRadius_sq.trans_le (min_le_left _ _)
      linarith
    bufferUpperLevel_lt_crossingUpper := by
      have := hbufferRadius_sq.trans_le (min_le_right _ _)
      linarith
  }⟩

namespace SimultaneousLocalAttachments

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

abbrev CriticalCellBoundary (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :=
  ↥(cellCoreBoundary (morseIndex I f x.1)
    (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius)

abbrev CriticalCell (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :=
  ↥(cellCoreDisk (morseIndex I f x.1)
    (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius)

abbrev CellBoundarySpace (family : SimultaneousLocalAttachments I f data c) :=
  Σ x : CriticalFiber I f data c, family.CriticalCellBoundary x

abbrev CellSpace (family : SimultaneousLocalAttachments I f data c) :=
  Σ x : CriticalFiber I f data c, family.CriticalCell x

theorem cellCoreBoundary_subset_cellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    cellCoreBoundary (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius ⊆
      cellCoreDisk (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius := by
  rintro z ⟨hznegative, hzpositive⟩
  exact ⟨Metric.sphere_subset_closedBall hznegative, hzpositive⟩

theorem cellCoreDisk_subset_handleBlock
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    cellCoreDisk (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius ⊆
      handleBlock (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius := by
  rintro z ⟨hznegative, hzpositive⟩
  constructor
  · exact Metric.closedBall_subset_closedBall
      (by linarith [(family.attachments x).radius_pos]) hznegative
  · have hzero : z.2 = 0 := by simpa using hzpositive
    simpa [hzero] using (family.attachments x).radius_pos.le

theorem cellCoreBoundary_subset_lowerHandlePiece
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    cellCoreBoundary (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius ⊆
      lowerHandlePiece (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius := by
  intro z hz
  refine ⟨family.cellCoreDisk_subset_handleBlock x
    (family.cellCoreBoundary_subset_cellCoreDisk x hz), ?_⟩
  rcases hz with ⟨hznegative, hzpositive⟩
  have hnorm : ‖z.1‖ = (family.attachments x).radius := by
    simpa [Metric.mem_sphere, dist_zero_right] using hznegative
  have hzero : z.2 = 0 := by simpa using hzpositive
  simp [lowerSublevel, standardQuadratic, hnorm, hzero]

def boundaryAsCell (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.CriticalCellBoundary x → family.CriticalCell x :=
  fun z => ⟨z.1, family.cellCoreBoundary_subset_cellCoreDisk x z.2⟩

theorem continuous_boundaryAsCell (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : Continuous (family.boundaryAsCell x) := by
  exact continuous_subtype_val.subtype_mk _

noncomputable def boundaryToCells
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellBoundarySpace, family.CellSpace) where
  toFun z := ⟨z.1, family.boundaryAsCell z.1 z.2⟩
  continuous_toFun := continuous_sigma fun x =>
    continuous_sigmaMk.comp (family.continuous_boundaryAsCell x)

noncomputable def cellPoint (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCell x) : M :=
  ((family.attachments x).manifoldPairHomeomorphism.symm
    ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩).1

theorem continuous_cellPoint (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : Continuous (family.cellPoint x) := by
  exact continuous_subtype_val.comp ((family.attachments x).manifoldPairHomeomorphism.continuous_symm.comp
    (continuous_subtype_val.subtype_mk _))

theorem cellPoint_mem_manifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCell x) :
    family.cellPoint x z ∈ family.manifoldCellCoreDisk x := by
  let w : handleBlock (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius :=
    ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩
  let y := (family.attachments x).manifoldPairHomeomorphism.symm w
  have hyCoordinates :
      (family.attachments x).normalForm.standardHandleCoordinates
          (extChartAt I x.1 y.1) = z.1 := by
    change ((family.attachments x).manifoldPairHomeomorphism y).1 = z.1
    exact congrArg Subtype.val
      ((family.attachments x).manifoldPairHomeomorphism.apply_symm_apply w)
  change y.1 ∈ family.manifoldCellCoreDisk x
  refine ⟨y.2, ?_⟩
  rw [hyCoordinates]
  simpa [family.attachment_radius x] using z.2

noncomputable def criticalCellHomeomorphManifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.CriticalCell x ≃ₜ family.manifoldCellCoreDisk x where
  toFun z := ⟨family.cellPoint x z, family.cellPoint_mem_manifoldCellCoreDisk x z⟩
  invFun y :=
    ⟨((family.attachments x).manifoldPairHomeomorphism
      ⟨y.1, y.2.1⟩).1, by
        simpa [family.attachment_radius x] using y.2.2⟩
  left_inv z := by
    apply Subtype.ext
    change ((family.attachments x).manifoldPairHomeomorphism
      ((family.attachments x).manifoldPairHomeomorphism.symm
        ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩)).1 = z.1
    exact congrArg Subtype.val
      ((family.attachments x).manifoldPairHomeomorphism.apply_symm_apply
        ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩)
  right_inv y := by
    apply Subtype.ext
    change ((family.attachments x).manifoldPairHomeomorphism.symm
      ((family.attachments x).manifoldPairHomeomorphism
        ⟨y.1, y.2.1⟩)).1 = y.1
    exact congrArg Subtype.val
      ((family.attachments x).manifoldPairHomeomorphism.symm_apply_apply
        ⟨y.1, y.2.1⟩)
  continuous_toFun := Continuous.subtype_mk (family.continuous_cellPoint x) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((family.attachments x).manifoldPairHomeomorphism.continuous.comp
        (continuous_subtype_val.subtype_mk _))

theorem manifoldCellCoreDisk_eq_range_cellPoint
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.manifoldCellCoreDisk x = Set.range (family.cellPoint x) := by
  ext y
  constructor
  · intro hy
    let y' : family.manifoldCellCoreDisk x := ⟨y, hy⟩
    exact ⟨(family.criticalCellHomeomorphManifoldCellCoreDisk x).symm y',
      congrArg Subtype.val
        ((family.criticalCellHomeomorphManifoldCellCoreDisk x).apply_symm_apply y')⟩
  · rintro ⟨z, rfl⟩
    exact family.cellPoint_mem_manifoldCellCoreDisk x z

theorem cellPoint_mem_manifoldCellCoreBoundary_iff
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCell x) :
    family.cellPoint x z ∈ family.manifoldCellCoreBoundary x ↔
      z.1 ∈ cellCoreBoundary (morseIndex I f x.1)
        (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius := by
  let w : handleBlock (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius :=
    ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩
  let y := (family.attachments x).manifoldPairHomeomorphism.symm w
  have hyCoordinates :
      (family.attachments x).normalForm.standardHandleCoordinates
          (extChartAt I x.1 y.1) = z.1 := by
    change ((family.attachments x).manifoldPairHomeomorphism y).1 = z.1
    exact congrArg Subtype.val
      ((family.attachments x).manifoldPairHomeomorphism.apply_symm_apply w)
  change y.1 ∈ family.manifoldCellCoreBoundary x ↔ _
  rw [mem_manifoldCellCoreBoundary_iff, hyCoordinates]
  simp only [y.property, true_and]
  constructor <;> intro h
  · simpa only [family.attachment_radius x] using h
  · simpa only [family.attachment_radius x] using h

theorem isCompact_manifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    IsCompact (family.manifoldCellCoreDisk x) := by
  rw [family.manifoldCellCoreDisk_eq_range_cellPoint x]
  letI : CompactSpace (family.CriticalCell x) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_closedBall 0 (family.attachments x).radius).prod isCompact_singleton)
  exact isCompact_range (family.continuous_cellPoint x)

theorem pairwiseDisjoint_manifoldCellCoreDisk
    (family : SimultaneousLocalAttachments I f data c) :
    Pairwise fun x y : CriticalFiber I f data c =>
      Disjoint (family.manifoldCellCoreDisk x) (family.manifoldCellCoreDisk y) := by
  intro x y hxy
  exact (family.pairwiseDisjoint hxy).mono
    (family.manifoldCellCoreDisk_subset_handleBlock x)
    (family.manifoldCellCoreDisk_subset_handleBlock y)

theorem manifoldCellCoreDisk_inter_lowerSublevel
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    family.manifoldCellCoreDisk x ∩ {y | f y ≤ family.lowerLevel} =
      family.manifoldCellCoreBoundary x := by
  ext y
  constructor
  · rintro ⟨⟨hyHandle, hyCore⟩, hyLower⟩
    let y' : (family.attachments x).manifoldHandleBlock := ⟨y, hyHandle⟩
    have hyFormula := (family.attachments x).normal_form_on_manifold_block y'
    have hyCore' :
        ((family.attachments x).manifoldPairHomeomorphism y').1 ∈
          cellCoreDisk (morseIndex I f x.1)
            (Module.finrank ℝ E - morseIndex I f x.1) family.radius := by
      simpa using hyCore
    have hyNegative : ‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ ≤
        family.radius := by
      simpa [cellCoreDisk, Metric.mem_closedBall, dist_zero_right] using hyCore'.1
    have hyPositive : ((family.attachments x).manifoldPairHomeomorphism y').1.2 = 0 := by
      simpa [cellCoreDisk] using hyCore'.2
    have hyNorm : ‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ =
        family.radius := by
      rw [x.2.2] at hyFormula
      simp only [lowerLevel, Set.mem_setOf_eq] at hyLower
      have hyFormula' : f y = c.1 +
          standardQuadratic ((family.attachments x).manifoldPairHomeomorphism y').1 := by
        simpa [y'] using hyFormula
      have hyQuadratic :
          standardQuadratic ((family.attachments x).manifoldPairHomeomorphism y').1 =
            -‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ ^ 2 := by
        rw [standardQuadratic, hyPositive]
        simp
      rw [hyQuadratic] at hyFormula'
      by_contra hyNe
      have hyLt : ‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ <
          family.radius := lt_of_le_of_ne hyNegative hyNe
      have hySquareLt :
          ‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ ^ 2 <
            family.radius ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) family.radius_pos.le).2 hyLt
      linarith
    refine ⟨hyHandle, ?_⟩
    constructor
    · simpa [Metric.mem_sphere, dist_zero_right, family.attachment_radius x]
    · simpa [cellCoreBoundary] using hyCore.2
  · intro hyBoundary
    refine ⟨family.manifoldCellCoreBoundary_subset_manifoldCellCoreDisk x hyBoundary, ?_⟩
    let y' : (family.attachments x).manifoldHandleBlock := ⟨y, hyBoundary.1⟩
    have hyFormula := (family.attachments x).normal_form_on_manifold_block y'
    have hyNegative : ‖((family.attachments x).manifoldPairHomeomorphism y').1.1‖ =
        family.radius := by
      simpa [Metric.mem_sphere, dist_zero_right, family.attachment_radius x]
        using hyBoundary.2.1
    have hyPositive : ((family.attachments x).manifoldPairHomeomorphism y').1.2 = 0 := by
      simpa [cellCoreBoundary] using hyBoundary.2.2
    rw [x.2.2] at hyFormula
    simp only [lowerLevel, Set.mem_setOf_eq]
    have hyFormula' : f y = c.1 +
        standardQuadratic ((family.attachments x).manifoldPairHomeomorphism y').1 := by
      simpa [y'] using hyFormula
    have hyQuadratic :
        standardQuadratic ((family.attachments x).manifoldPairHomeomorphism y').1 =
          -family.radius ^ 2 := by
      rw [standardQuadratic, hyNegative, hyPositive]
      simp
    rw [hyQuadratic] at hyFormula'
    linarith

theorem cellPoint_mem_upperLevel (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCell x) :
    f (family.cellPoint x z) ≤ family.upperLevel := by
  let y : (family.attachments x).manifoldHandleBlock :=
    (family.attachments x).manifoldPairHomeomorphism.symm
      ⟨z.1, family.cellCoreDisk_subset_handleBlock x z.2⟩
  have hy := (family.attachments x).manifoldHandleBlock_upper_sublevel y.2
  rw [x.2.2, family.attachment_radius x] at hy
  exact hy

theorem cellPoint_mem_lowerLevel_of_boundary
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCellBoundary x) :
    f (family.cellPoint x (family.boundaryAsCell x z)) ≤ family.lowerLevel := by
  let y : (family.attachments x).manifoldHandleBlock :=
    (family.attachments x).manifoldPairHomeomorphism.symm
      ⟨z.1, family.cellCoreDisk_subset_handleBlock x
        (family.cellCoreBoundary_subset_cellCoreDisk x z.2)⟩
  have hcoordinates :
      ((family.attachments x).manifoldPairHomeomorphism y).1 ∈
        lowerHandlePiece (morseIndex I f x.1)
          (Module.finrank ℝ E - morseIndex I f x.1) (family.attachments x).radius := by
    simpa [y] using family.cellCoreBoundary_subset_lowerHandlePiece x z.2
  have hy := ((family.attachments x).manifoldPairHomeomorphism_mem_lower_iff y).mp
    hcoordinates
  have hbound := hy.2
  rw [x.2.2, family.attachment_radius x] at hbound
  simpa [lowerLevel, cellPoint, boundaryAsCell, y] using hbound

noncomputable def attachingMap (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellBoundarySpace, SublevelType f family.lowerLevel) where
  toFun z := ⟨family.cellPoint z.1 (family.boundaryAsCell z.1 z.2),
    family.cellPoint_mem_lowerLevel_of_boundary z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_sigma fun x =>
      (family.continuous_cellPoint x).comp (family.continuous_boundaryAsCell x)

noncomputable def cellsToUpperSublevel
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellSpace, SublevelType f family.upperLevel) where
  toFun z := ⟨family.cellPoint z.1 z.2, family.cellPoint_mem_upperLevel z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_sigma family.continuous_cellPoint

abbrev BoundaryObject (family : SimultaneousLocalAttachments I f data c) :=
  TopCat.of family.CellBoundarySpace

abbrev CellObject (family : SimultaneousLocalAttachments I f data c) :=
  TopCat.of family.CellSpace

abbrev LowerSublevelObject (family : SimultaneousLocalAttachments I f data c) :=
  TopCat.of (SublevelType f family.lowerLevel)

abbrev UpperSublevelObject (family : SimultaneousLocalAttachments I f data c) :=
  TopCat.of (SublevelType f family.upperLevel)

noncomputable def boundaryInclusion (family : SimultaneousLocalAttachments I f data c) :
    family.BoundaryObject ⟶ family.CellObject :=
  TopCat.ofHom family.boundaryToCells

noncomputable def attachingMorphism (family : SimultaneousLocalAttachments I f data c) :
    family.BoundaryObject ⟶ family.LowerSublevelObject :=
  TopCat.ofHom family.attachingMap

noncomputable def cellsToUpperMorphism
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellObject ⟶ family.UpperSublevelObject :=
  TopCat.ofHom family.cellsToUpperSublevel

noncomputable def lowerToUpperMorphism
    (family : SimultaneousLocalAttachments I f data c) :
    family.LowerSublevelObject ⟶ family.UpperSublevelObject :=
  TopCat.ofHom (sublevelInclusion f
    ((family.lowerLevel_lt_value.trans family.value_lt_upperLevel).le))

theorem cellAttachment_condition (family : SimultaneousLocalAttachments I f data c) :
    family.attachingMorphism ≫ family.lowerToUpperMorphism =
      family.boundaryInclusion ≫ family.cellsToUpperMorphism := by
  ext z
  rfl

abbrev CellAttachmentSpace (family : SimultaneousLocalAttachments I f data c) :=
  pushout family.attachingMorphism family.boundaryInclusion

noncomputable def cellAttachmentComparison
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellAttachmentSpace ⟶ family.UpperSublevelObject :=
  pushout.desc family.lowerToUpperMorphism family.cellsToUpperMorphism
    family.cellAttachment_condition

noncomputable def lowerToCellUnion
    (family : SimultaneousLocalAttachments I f data c) :
    C(SublevelType f family.lowerLevel, family.CellUnionType) where
  toFun y := ⟨y.1, Or.inl y.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

noncomputable def cellsToCellUnion
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellSpace, family.CellUnionType) where
  toFun z := ⟨family.cellPoint z.1 z.2, Or.inr (Set.mem_iUnion.mpr
    ⟨z.1, family.cellPoint_mem_manifoldCellCoreDisk z.1 z.2⟩)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_sigma family.continuous_cellPoint

theorem cellAttachmentToCellUnion_condition
    (family : SimultaneousLocalAttachments I f data c) :
    family.attachingMorphism ≫ TopCat.ofHom family.lowerToCellUnion =
      family.boundaryInclusion ≫ TopCat.ofHom family.cellsToCellUnion := by
  ext z
  rfl

noncomputable def cellAttachmentToCellUnion
    (family : SimultaneousLocalAttachments I f data c) :
    C(family.CellAttachmentSpace, family.CellUnionType) :=
  (pushout.desc (TopCat.ofHom family.lowerToCellUnion)
    (TopCat.ofHom family.cellsToCellUnion)
    family.cellAttachmentToCellUnion_condition).hom

@[simp]
theorem cellAttachmentToCellUnion_pushoutInl
    (family : SimultaneousLocalAttachments I f data c)
    (y : SublevelType f family.lowerLevel) :
    family.cellAttachmentToCellUnion
        (pushout.inl family.attachingMorphism family.boundaryInclusion y) =
      family.lowerToCellUnion y := by
  have h := pushout.inl_desc (TopCat.ofHom family.lowerToCellUnion)
    (TopCat.ofHom family.cellsToCellUnion)
    family.cellAttachmentToCellUnion_condition
  exact ConcreteCategory.congr_hom h y

@[simp]
theorem cellAttachmentToCellUnion_pushoutInr
    (family : SimultaneousLocalAttachments I f data c)
    (z : family.CellSpace) :
    family.cellAttachmentToCellUnion
        (pushout.inr family.attachingMorphism family.boundaryInclusion z) =
      family.cellsToCellUnion z := by
  have h := pushout.inr_desc (TopCat.ofHom family.lowerToCellUnion)
    (TopCat.ofHom family.cellsToCellUnion)
    family.cellAttachmentToCellUnion_condition
  exact ConcreteCategory.congr_hom h z

theorem pushoutInl_attachingMap_eq_pushoutInr_boundaryAsCell
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) (z : family.CriticalCellBoundary x) :
    pushout.inl family.attachingMorphism family.boundaryInclusion
        (family.attachingMap ⟨x, z⟩) =
      pushout.inr family.attachingMorphism family.boundaryInclusion
        ⟨x, family.boundaryAsCell x z⟩ := by
  have h : family.attachingMorphism ≫
        pushout.inl family.attachingMorphism family.boundaryInclusion =
      family.boundaryInclusion ≫
        pushout.inr family.attachingMorphism family.boundaryInclusion :=
    pushout.condition
  have hpoint := ConcreteCategory.congr_hom h ⟨x, z⟩
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpoint
  exact hpoint

theorem cellPoint_injective
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    Function.Injective (family.cellPoint x) := by
  intro z w hzw
  apply (family.criticalCellHomeomorphManifoldCellCoreDisk x).injective
  apply Subtype.ext
  exact hzw

theorem cellsToCellUnion_injective
    (family : SimultaneousLocalAttachments I f data c) :
    Function.Injective family.cellsToCellUnion := by
  rintro ⟨x, z⟩ ⟨y, w⟩ h
  have hpoint : family.cellPoint x z = family.cellPoint y w :=
    congrArg Subtype.val h
  by_cases hxy : x = y
  · subst y
    have hzw : z = w := family.cellPoint_injective x hpoint
    subst w
    rfl
  · have hxCore := family.cellPoint_mem_manifoldCellCoreDisk x z
    have hyCore : family.cellPoint x z ∈ family.manifoldCellCoreDisk y := by
      rw [hpoint]
      exact family.cellPoint_mem_manifoldCellCoreDisk y w
    exact False.elim
      (Set.disjoint_left.mp (family.pairwiseDisjoint_manifoldCellCoreDisk hxy)
        hxCore hyCore)

theorem pushoutInl_eq_pushoutInr_of_lower_eq_cellPoint
    (family : SimultaneousLocalAttachments I f data c)
    (y : SublevelType f family.lowerLevel) (z : family.CellSpace)
    (h : y.1 = family.cellPoint z.1 z.2) :
    pushout.inl family.attachingMorphism family.boundaryInclusion y =
      pushout.inr family.attachingMorphism family.boundaryInclusion z := by
  have hboundary : family.cellPoint z.1 z.2 ∈
      family.manifoldCellCoreBoundary z.1 := by
    rw [← family.manifoldCellCoreDisk_inter_lowerSublevel z.1]
    exact ⟨family.cellPoint_mem_manifoldCellCoreDisk z.1 z.2, h ▸ y.2⟩
  have hzBoundary :=
    (family.cellPoint_mem_manifoldCellCoreBoundary_iff z.1 z.2).mp hboundary
  let boundary : family.CriticalCellBoundary z.1 := ⟨z.2.1, hzBoundary⟩
  have hy : y = family.attachingMap ⟨z.1, boundary⟩ := by
    apply Subtype.ext
    exact h
  have hz : (⟨z.1, family.boundaryAsCell z.1 boundary⟩ : family.CellSpace) = z := by
    cases z with
    | mk x z =>
        apply Sigma.ext rfl
        exact HEq.rfl
  rw [hy, family.pushoutInl_attachingMap_eq_pushoutInr_boundaryAsCell z.1 boundary, hz]

theorem cellAttachmentToCellUnion_bijective
    (family : SimultaneousLocalAttachments I f data c) :
    Function.Bijective family.cellAttachmentToCellUnion := by
  have hpushout : IsPushout
      ((forget TopCat).map family.attachingMorphism)
      ((forget TopCat).map family.boundaryInclusion)
      ((forget TopCat).map
        (pushout.inl family.attachingMorphism family.boundaryInclusion))
      ((forget TopCat).map
        (pushout.inr family.attachingMorphism family.boundaryInclusion)) :=
    (IsPushout.of_hasPushout family.attachingMorphism family.boundaryInclusion).map
      (forget TopCat)
  have decompose (p : family.CellAttachmentSpace) :
      (∃ y : SublevelType f family.lowerLevel,
        pushout.inl family.attachingMorphism family.boundaryInclusion y = p) ∨
      ∃ z : family.CellSpace,
        pushout.inr family.attachingMorphism family.boundaryInclusion z = p := by
    rcases CategoryTheory.Limits.Types.eq_or_eq_of_isPushout hpushout p with
      ⟨y, hy⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨z, hz⟩
  constructor
  · intro p q hpq
    obtain (⟨y, rfl⟩ | ⟨z, rfl⟩) := decompose p
    · obtain (⟨y₂, rfl⟩ | ⟨z, rfl⟩) :=
        decompose q
      · apply congrArg (pushout.inl family.attachingMorphism family.boundaryInclusion)
        apply Subtype.ext
        have hpq' : family.lowerToCellUnion y = family.lowerToCellUnion y₂ := by
          simpa only [family.cellAttachmentToCellUnion_pushoutInl] using hpq
        exact congrArg (fun a : family.CellUnionType => a.1) hpq'
      · have hpq' : family.lowerToCellUnion y = family.cellsToCellUnion z := by
          simpa only [family.cellAttachmentToCellUnion_pushoutInl,
            family.cellAttachmentToCellUnion_pushoutInr] using hpq
        exact family.pushoutInl_eq_pushoutInr_of_lower_eq_cellPoint y z
          (congrArg Subtype.val hpq')
    · obtain (⟨y, rfl⟩ | ⟨z', rfl⟩) :=
        decompose q
      · have hpq' : family.cellsToCellUnion z = family.lowerToCellUnion y := by
          simpa only [family.cellAttachmentToCellUnion_pushoutInl,
            family.cellAttachmentToCellUnion_pushoutInr] using hpq
        exact (family.pushoutInl_eq_pushoutInr_of_lower_eq_cellPoint y z
          (congrArg Subtype.val hpq').symm).symm
      · apply congrArg (pushout.inr family.attachingMorphism family.boundaryInclusion)
        apply family.cellsToCellUnion_injective
        simpa only [family.cellAttachmentToCellUnion_pushoutInr] using hpq
  · intro y
    rcases y.2 with hyLower | hyCore
    · exact ⟨pushout.inl family.attachingMorphism family.boundaryInclusion
        ⟨y.1, hyLower⟩, by
          apply Subtype.ext
          rw [family.cellAttachmentToCellUnion_pushoutInl]
          rfl⟩
    · obtain ⟨x, hxCore⟩ := Set.mem_iUnion.mp hyCore
      rw [family.manifoldCellCoreDisk_eq_range_cellPoint x] at hxCore
      obtain ⟨z, hz⟩ := hxCore
      exact ⟨pushout.inr family.attachingMorphism family.boundaryInclusion ⟨x, z⟩, by
        apply Subtype.ext
        rw [family.cellAttachmentToCellUnion_pushoutInr]
        exact hz⟩

noncomputable def cellAttachmentEquivCellUnion
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellAttachmentSpace ≃ family.CellUnionType :=
  Equiv.ofBijective family.cellAttachmentToCellUnion
    family.cellAttachmentToCellUnion_bijective

@[simp]
theorem cellAttachmentEquivCellUnion_apply
    (family : SimultaneousLocalAttachments I f data c)
    (p : family.CellAttachmentSpace) :
    family.cellAttachmentEquivCellUnion p = family.cellAttachmentToCellUnion p :=
  rfl

@[simp]
theorem cellAttachmentEquivCellUnion_symm_lower
    (family : SimultaneousLocalAttachments I f data c)
    (y : SublevelType f family.lowerLevel) :
    family.cellAttachmentEquivCellUnion.symm (family.lowerToCellUnion y) =
      pushout.inl family.attachingMorphism family.boundaryInclusion y := by
  rw [Equiv.symm_apply_eq]
  exact (family.cellAttachmentToCellUnion_pushoutInl y).symm

@[simp]
theorem cellAttachmentEquivCellUnion_symm_cell
    (family : SimultaneousLocalAttachments I f data c)
    (z : family.CellSpace) :
    family.cellAttachmentEquivCellUnion.symm (family.cellsToCellUnion z) =
      pushout.inr family.attachingMorphism family.boundaryInclusion z := by
  rw [Equiv.symm_apply_eq]
  exact (family.cellAttachmentToCellUnion_pushoutInr z).symm

def cellUnionLowerPart
    (family : SimultaneousLocalAttachments I f data c) :
    Set family.CellUnionType :=
  {y | f y.1 ≤ family.lowerLevel}

def cellUnionCorePart
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) : Set family.CellUnionType :=
  {y | y.1 ∈ family.manifoldCellCoreDisk x}

theorem isClosed_cellUnionLowerPart
    [IsManifold I ∞ M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    IsClosed family.cellUnionLowerPart :=
  isClosed_le (hf.smooth.continuous.comp continuous_subtype_val) continuous_const

theorem isClosed_cellUnionCorePart
    [T2Space M]
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    IsClosed (family.cellUnionCorePart x) :=
  (family.isCompact_manifoldCellCoreDisk x).isClosed.preimage continuous_subtype_val

theorem cellUnionLowerPart_union_iUnion_corePart
    (family : SimultaneousLocalAttachments I f data c) :
    family.cellUnionLowerPart ∪ ⋃ x, family.cellUnionCorePart x = Set.univ := by
  ext y
  simp only [cellUnionLowerPart, cellUnionCorePart, Set.mem_union,
    Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_univ, iff_true]
  have hy := y.2
  simp only [cellUnion, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion] at hy
  exact hy

theorem continuousOn_cellAttachmentEquivCellUnion_symm_lower
    (family : SimultaneousLocalAttachments I f data c) :
    ContinuousOn family.cellAttachmentEquivCellUnion.symm
      family.cellUnionLowerPart := by
  rw [continuousOn_iff_continuous_restrict]
  let toLower : family.cellUnionLowerPart → SublevelType f family.lowerLevel :=
    fun y => ⟨y.1.1, y.2⟩
  have htoLower : Continuous toLower :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hcontinuous : Continuous fun y : family.cellUnionLowerPart =>
      pushout.inl family.attachingMorphism family.boundaryInclusion (toLower y) :=
    (pushout.inl family.attachingMorphism family.boundaryInclusion).hom.continuous.comp
      htoLower
  apply hcontinuous.congr
  intro y
  exact (family.cellAttachmentEquivCellUnion_symm_lower (toLower y)).symm

theorem continuousOn_cellAttachmentEquivCellUnion_symm_core
    (family : SimultaneousLocalAttachments I f data c)
    (x : CriticalFiber I f data c) :
    ContinuousOn family.cellAttachmentEquivCellUnion.symm
      (family.cellUnionCorePart x) := by
  rw [continuousOn_iff_continuous_restrict]
  let toCore : family.cellUnionCorePart x → family.manifoldCellCoreDisk x :=
    fun y => ⟨y.1.1, y.2⟩
  let toCell : family.cellUnionCorePart x → family.CriticalCell x :=
    fun y => (family.criticalCellHomeomorphManifoldCellCoreDisk x).symm (toCore y)
  have htoCore : Continuous toCore :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have htoCell : Continuous toCell :=
    (family.criticalCellHomeomorphManifoldCellCoreDisk x).symm.continuous.comp htoCore
  have htoCells : Continuous fun y : family.cellUnionCorePart x =>
      (⟨x, toCell y⟩ : family.CellSpace) :=
    continuous_sigmaMk.comp htoCell
  have hcontinuous : Continuous fun y : family.cellUnionCorePart x =>
      pushout.inr family.attachingMorphism family.boundaryInclusion
        (⟨x, toCell y⟩ : family.CellSpace) :=
    (pushout.inr family.attachingMorphism family.boundaryInclusion).hom.continuous.comp
      htoCells
  apply hcontinuous.congr
  intro y
  symm
  have hy : family.cellsToCellUnion (⟨x, toCell y⟩ : family.CellSpace) = y.1 := by
    apply Subtype.ext
    have happ := congrArg Subtype.val
      ((family.criticalCellHomeomorphManifoldCellCoreDisk x).apply_symm_apply (toCore y))
    change family.cellPoint x (toCell y) = y.1.1 at happ
    exact happ
  change family.cellAttachmentEquivCellUnion.symm y.1 =
    pushout.inr family.attachingMorphism family.boundaryInclusion
      (⟨x, toCell y⟩ : family.CellSpace)
  rw [← hy]
  exact family.cellAttachmentEquivCellUnion_symm_cell
    (⟨x, toCell y⟩ : family.CellSpace)

theorem continuous_cellAttachmentEquivCellUnion_symm
    [IsManifold I ∞ M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    Continuous family.cellAttachmentEquivCellUnion.symm := by
  classical
  letI : Fintype (CriticalFiber I f data c) := criticalFiberFintype hf data c
  have hcores : ∀ s : Finset (CriticalFiber I f data c),
      IsClosed (⋃ x ∈ s, family.cellUnionCorePart x) ∧
        ContinuousOn family.cellAttachmentEquivCellUnion.symm
          (⋃ x ∈ s, family.cellUnionCorePart x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
        rw [Finset.set_biUnion_insert x s family.cellUnionCorePart]
        exact ⟨(family.isClosed_cellUnionCorePart x).union ih.1,
          (family.continuousOn_cellAttachmentEquivCellUnion_symm_core x).union_of_isClosed
            ih.2 (family.isClosed_cellUnionCorePart x) ih.1⟩
  rw [← continuousOn_univ,
    ← family.cellUnionLowerPart_union_iUnion_corePart]
  have hall := hcores Finset.univ
  simpa using
    (family.continuousOn_cellAttachmentEquivCellUnion_symm_lower.union_of_isClosed
      hall.2 (family.isClosed_cellUnionLowerPart hf) hall.1)

noncomputable def cellAttachmentSpaceHomeomorphCellUnion
    [IsManifold I ∞ M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellAttachmentSpace ≃ₜ family.CellUnionType where
  toEquiv := family.cellAttachmentEquivCellUnion
  continuous_toFun := family.cellAttachmentToCellUnion.continuous
  continuous_invFun := family.continuous_cellAttachmentEquivCellUnion_symm hf

@[simp]
theorem cellAttachmentSpaceHomeomorphCellUnion_pushoutInl
    [IsManifold I ∞ M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (y : SublevelType f family.lowerLevel) :
    family.cellAttachmentSpaceHomeomorphCellUnion hf
        (pushout.inl family.attachingMorphism family.boundaryInclusion y) =
      family.lowerToCellUnion y :=
  family.cellAttachmentToCellUnion_pushoutInl y

@[simp]
theorem cellAttachmentSpaceHomeomorphCellUnion_pushoutInr
    [IsManifold I ∞ M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (z : family.CellSpace) :
    family.cellAttachmentSpaceHomeomorphCellUnion hf
        (pushout.inr family.attachingMorphism family.boundaryInclusion z) =
      family.cellsToCellUnion z :=
  family.cellAttachmentToCellUnion_pushoutInr z

@[reassoc (attr := simp)]
theorem pushoutInl_cellAttachmentComparison
    (family : SimultaneousLocalAttachments I f data c) :
    pushout.inl family.attachingMorphism family.boundaryInclusion ≫
        family.cellAttachmentComparison =
      family.lowerToUpperMorphism :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem pushoutInr_cellAttachmentComparison
    (family : SimultaneousLocalAttachments I f data c) :
    pushout.inr family.attachingMorphism family.boundaryInclusion ≫
        family.cellAttachmentComparison =
      family.cellsToUpperMorphism :=
  pushout.inr_desc _ _ _

noncomputable def cellAttachmentComparisonHomotopyEquiv
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    family.CellAttachmentSpace ≃ₕ SublevelType f family.upperLevel :=
  (family.cellAttachmentSpaceHomeomorphCellUnion hf).toHomotopyEquiv |>.trans
    (family.centralHandleUnionCellUnionEquivalence hf).symm |>.trans
      (family.centralHandleUnionEquivalence hf)

@[simp]
theorem cellAttachmentComparisonHomotopyEquiv_pushoutInl
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (y : SublevelType f family.lowerLevel) :
    family.cellAttachmentComparisonHomotopyEquiv hf
        (pushout.inl family.attachingMorphism family.boundaryInclusion y) =
      family.lowerToUpperMorphism y := by
  apply Subtype.ext
  change ((family.cellAttachmentSpaceHomeomorphCellUnion hf)
    (pushout.inl family.attachingMorphism family.boundaryInclusion y)).1 = y.1
  rw [family.cellAttachmentSpaceHomeomorphCellUnion_pushoutInl]
  rfl

@[simp]
theorem cellAttachmentComparisonHomotopyEquiv_pushoutInr
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c)
    (z : family.CellSpace) :
    family.cellAttachmentComparisonHomotopyEquiv hf
        (pushout.inr family.attachingMorphism family.boundaryInclusion z) =
      family.cellsToUpperMorphism z := by
  apply Subtype.ext
  change ((family.cellAttachmentSpaceHomeomorphCellUnion hf)
    (pushout.inr family.attachingMorphism family.boundaryInclusion z)).1 =
      family.cellPoint z.1 z.2
  rw [family.cellAttachmentSpaceHomeomorphCellUnion_pushoutInr]
  rfl

theorem cellAttachmentComparisonHomotopyEquiv_toFun
    [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction I f)
    (family : SimultaneousLocalAttachments I f data c) :
    (family.cellAttachmentComparisonHomotopyEquiv hf).toFun =
      family.cellAttachmentComparison.hom := by
  have hTop : TopCat.ofHom (family.cellAttachmentComparisonHomotopyEquiv hf).toFun =
      family.cellAttachmentComparison := by
    apply pushout.hom_ext
    · apply ConcreteCategory.hom_ext
      intro y
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change family.cellAttachmentComparisonHomotopyEquiv hf
          (pushout.inl family.attachingMorphism family.boundaryInclusion y) =
        family.cellAttachmentComparison
          (pushout.inl family.attachingMorphism family.boundaryInclusion y)
      rw [family.cellAttachmentComparisonHomotopyEquiv_pushoutInl]
      have h := ConcreteCategory.congr_hom
        (family.pushoutInl_cellAttachmentComparison) y
      rw [ConcreteCategory.comp_apply] at h
      exact h.symm
    · apply ConcreteCategory.hom_ext
      intro z
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change family.cellAttachmentComparisonHomotopyEquiv hf
          (pushout.inr family.attachingMorphism family.boundaryInclusion z) =
        family.cellAttachmentComparison
          (pushout.inr family.attachingMorphism family.boundaryInclusion z)
      rw [family.cellAttachmentComparisonHomotopyEquiv_pushoutInr]
      have h := ConcreteCategory.congr_hom
        (family.pushoutInr_cellAttachmentComparison) z
      rw [ConcreteCategory.comp_apply] at h
      exact h.symm
  exact congrArg TopCat.Hom.hom hTop

theorem criticalFreeInterval_lowerFlank
    (family : SimultaneousLocalAttachments I f data c) :
    data.CriticalFreeInterval (data.crossingLower c) family.lowerLevel := by
  intro d hd
  have hdUpper : d.1 ≤ data.crossingUpper c :=
    hd.2.trans (family.lowerLevel_lt_value.le.trans (data.value_lt_crossingUpper c).le)
  have hdc : d = c := (data.mem_crossing_iff c d).mp ⟨hd.1, hdUpper⟩
  have hvalue := congrArg Subtype.val hdc
  exact (not_le_of_gt family.lowerLevel_lt_value) (hvalue ▸ hd.2)

theorem criticalFreeInterval_upperFlank
    (family : SimultaneousLocalAttachments I f data c) :
    data.CriticalFreeInterval family.upperLevel (data.crossingUpper c) := by
  intro d hd
  have hdLower : data.crossingLower c ≤ d.1 :=
    (data.crossingLower_lt_value c).le.trans
      (family.value_lt_upperLevel.le.trans hd.1)
  have hdc : d = c := (data.mem_crossing_iff c d).mp ⟨hdLower, hd.2⟩
  have hvalue := congrArg Subtype.val hdc
  exact (not_le_of_gt family.value_lt_upperLevel) (hvalue ▸ hd.1)

end SimultaneousLocalAttachments

structure CrossingCellAttachment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (data : CriticalValueFiltration I f) (c : data.CriticalValue) where
  family : SimultaneousLocalAttachments I f data c
  fiberFintype : Fintype (CriticalFiber I f data c)
  lowerFlankEquivalence :
    SublevelType f (data.crossingLower c) ≃ₕ SublevelType f family.lowerLevel
  lowerFlankEquivalence_toFun :
    lowerFlankEquivalence.toFun =
      sublevelInclusion f family.crossingLower_lt_lowerLevel.le
  upperFlankEquivalence :
    SublevelType f family.upperLevel ≃ₕ SublevelType f (data.crossingUpper c)
  upperFlankEquivalence_toFun :
    upperFlankEquivalence.toFun =
      sublevelInclusion f family.upperLevel_lt_crossingUpper.le
  comparisonEquivalence :
    family.CellAttachmentSpace ≃ₕ SublevelType f family.upperLevel
  comparisonEquivalence_toFun :
    comparisonEquivalence.toFun = family.cellAttachmentComparison.hom

namespace CrossingCellAttachment

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {c : data.CriticalValue}

abbrev CellBoundarySpace (attachment : CrossingCellAttachment I f data c) :=
  attachment.family.CellBoundarySpace

abbrev CellSpace (attachment : CrossingCellAttachment I f data c) :=
  attachment.family.CellSpace

abbrev AttachmentSpace (attachment : CrossingCellAttachment I f data c) :=
  attachment.family.CellAttachmentSpace

noncomputable def comparison (attachment : CrossingCellAttachment I f data c) :
    attachment.AttachmentSpace ⟶ attachment.family.UpperSublevelObject :=
  attachment.family.cellAttachmentComparison

noncomputable def crossingUpperEquivalence
    (attachment : CrossingCellAttachment I f data c) :
    attachment.AttachmentSpace ≃ₕ SublevelType f (data.crossingUpper c) :=
  attachment.comparisonEquivalence.trans attachment.upperFlankEquivalence

theorem crossingUpperEquivalence_toFun
    (attachment : CrossingCellAttachment I f data c) :
    attachment.crossingUpperEquivalence.toFun =
      attachment.upperFlankEquivalence.toFun.comp attachment.comparison.hom := by
  change attachment.upperFlankEquivalence.toFun.comp
      attachment.comparisonEquivalence.toFun =
    attachment.upperFlankEquivalence.toFun.comp
      attachment.family.cellAttachmentComparison.hom
  rw [attachment.comparisonEquivalence_toFun]

theorem crossingCellAttachment_diagram
    (attachment : CrossingCellAttachment I f data c) :
    attachment.lowerFlankEquivalence.toFun =
        sublevelInclusion f attachment.family.crossingLower_lt_lowerLevel.le ∧
      pushout.inl attachment.family.attachingMorphism
          attachment.family.boundaryInclusion ≫ attachment.comparison =
        attachment.family.lowerToUpperMorphism ∧
      pushout.inr attachment.family.attachingMorphism
          attachment.family.boundaryInclusion ≫ attachment.comparison =
        attachment.family.cellsToUpperMorphism ∧
      attachment.comparisonEquivalence.toFun = attachment.comparison.hom ∧
      attachment.crossingUpperEquivalence.toFun =
        attachment.upperFlankEquivalence.toFun.comp attachment.comparison.hom := by
  exact ⟨attachment.lowerFlankEquivalence_toFun,
    attachment.family.pushoutInl_cellAttachmentComparison,
    attachment.family.pushoutInr_cellAttachmentComparison,
    attachment.comparisonEquivalence_toFun,
    attachment.crossingUpperEquivalence_toFun⟩

def cellDimension (attachment : CrossingCellAttachment I f data c)
    (x : CriticalFiber I f data c) : ℕ :=
  attachment.family.cellDimension x

@[simp]
theorem cellDimension_eq_morseIndex (attachment : CrossingCellAttachment I f data c)
    (x : CriticalFiber I f data c) :
    attachment.cellDimension x = morseIndex I f x.1 := rfl

def localPairDeformation (attachment : CrossingCellAttachment I f data c)
    (x : CriticalFiber I f data c) :
    StandardHandlePairDeformation (morseIndex I f x.1)
      (Module.finrank ℝ E - morseIndex I f x.1)
      (attachment.family.attachments x).radius :=
  standardHandlePairDeformation _ _ _ (attachment.family.attachments x).radius_pos

end CrossingCellAttachment

theorem attachCellsAtCriticalValue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    Nonempty (CrossingCellAttachment I f data c) := by
  classical
  obtain ⟨family⟩ := exists_simultaneousLocalAttachments hf data c
  let lowerBand : CriticalFreeBand I f (data.crossingLower c) family.lowerLevel :=
    criticalFreeBand_of_semanticCriticalFree hf data family.crossingLower_lt_lowerLevel
      family.criticalFreeInterval_lowerFlank
  let upperBand : CriticalFreeBand I f family.upperLevel (data.crossingUpper c) :=
    criticalFreeBand_of_semanticCriticalFree hf data family.upperLevel_lt_crossingUpper
      family.criticalFreeInterval_upperFlank
  exact ⟨{
    family := family
    fiberFintype := criticalFiberFintype hf data c
    lowerFlankEquivalence := sublevelHomotopyEquivOfCriticalFree hf lowerBand
    lowerFlankEquivalence_toFun := rfl
    upperFlankEquivalence := sublevelHomotopyEquivOfCriticalFree hf upperBand
    upperFlankEquivalence_toFun := rfl
    comparisonEquivalence := family.cellAttachmentComparisonHomotopyEquiv hf
    comparisonEquivalence_toFun := family.cellAttachmentComparisonHomotopyEquiv_toFun hf
  }⟩

end MorseAttachment

end

end Submission
