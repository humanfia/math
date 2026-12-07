-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/TrialIntegral.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.MatrixInsertion
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.CutoffColumn
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.PhysicalTrace

/-! # The source insertion of the cutoff column in frame volume -/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.MonopoleVortices Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
open Submission.Obl.Weinstein__smallCurvaturePrimitive Submission.Obl.Weinstein__framedPrimitivePairing
open Set Metric Filter MeasureTheory Real NavierStokesR3.Comparison
open scoped Manifold ContDiff Topology

-- Adapted from this LOT tree, o022/x0046, GaussianMass.lean at 88e5eb5.
/-- Cutting off a density which equals one to first order at the center
preserves its linear error bound, including outside the coordinate patch. -/
theorem cutoff_density_error {V : Type*} [NormedAddCommGroup V] (χ d : V → ℝ) (s : Set V)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (hone : ∀ x ∈ ball (0:V) R, χ x = 1) (hs : ∀ x, χ x ≠ 0 → x ∈ s)
    (hd : ∀ x ∈ s, |d x - 1| ≤ C*‖x‖) (x : V) :
    |(χ x)^2*d x - 1| ≤ (C+R⁻¹)*‖x‖ := by
  have hχ₀ : 0 ≤ (χ x)^2 := sq_nonneg _
  have hχ₁ : (χ x)^2 ≤ 1 := pow_le_one₀ (hχ x).1 (hχ x).2
  have hcut : |(χ x)^2 - 1| ≤ R⁻¹*‖x‖ := by
    by_cases h : x ∈ ball 0 R
    · rw [hone _ h]; simp; positivity
    · have hnorm : R ≤ ‖x‖ := le_of_not_gt (fun hx => h (mem_ball_zero_iff.mpr hx))
      rw [abs_of_nonpos (sub_nonpos.mpr hχ₁)]
      exact (show -((χ x)^2 - 1) ≤ 1 by linarith).trans
        ((one_le_inv_mul₀ hR).mpr hnorm)
  have hweight : |(χ x)^2*(d x-1)| ≤ C*‖x‖ := by
    by_cases h : χ x = 0
    · simp [h]; positivity
    · rw [abs_mul, abs_of_nonneg hχ₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) hχ₁).trans (hd x (hs x h))
  rw [show (χ x)^2*d x - 1 = (χ x)^2*(d x-1) + ((χ x)^2-1) by ring, add_mul]
  exact (abs_add_le ..).trans (add_le_add hweight hcut)

theorem continuous_matrixInsertion : Continuous (fun q : SpinEnd × (Fin 3 → ℝ) =>
    matrixInsertion q.1 q.2) := by
  apply continuous_finsetSum
  intro j _
  simp only [← spinPair_value, ← cliffPotentialMap_apply]
  exact (spinPair.continuous.comp (continuous_fst.clm_apply
    ((cliffPotentialMap.continuous.comp continuous_snd).clm_apply continuous_const))).clm_apply
      (continuous_fst.clm_apply continuous_const)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [BorelSpace M] [T2Space M] [CompactSpace M] in
private theorem cutoffDensity_continuous (i : Fin c.size) (κ : ContDiffBump (0:HeatSpace))
    (p : BoxSpace) (hs : MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box) :
    Continuous (fun z => (κ z)^2 * normalDensity c g.frame i p z) := by
  let q := chartPlace g.frame (c.chart i) p
  have hq : Continuous q := continuous_const.add (centerFrameMap g.frame (c.chart i) p).continuous
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport ⇑κ
  · have hd := ((frame_boxDensity_continuousOn g.frame (c.smooth i)).mono
      (show box ⊆ closedBall 0 2 from box_in_double)).continuousAt (box_open.mem_nhds (hs hz))
    exact (κ.continuous.continuousAt.pow 2).mul ((hd.comp hq.continuousAt).div_const _)
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with z' hz'
    change κ z' = 0 at hz'
    simp [hz']

/-- The target integral of the true geometric trial matrix in one chart has a
relative error bounded uniformly over all admissible centers and curvatures. -/
theorem cutoff_matrix_integral (κ : ContDiffBump (0:HeatSpace)) :
    ∃ C ≥ (0:ℝ), ∀ (i : Fin c.size) (p : BoxSpace), p ∈ box →
      MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box →
      ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (b : Fin 3 → ℝ) {t : ℝ}, 0 < t →
      let B := 8*t * ∑ j, b j * g.frame.magnetic F (c.chart i p) j
      let α := (8*Real.pi*t)^(-(3/2 : ℝ))
      |(∫ y, matrixInsertion (cutoffKernel g.frame (c.chart i) P F κ t p y) b ∂g.vol) - B*α| ≤
        |B| * (C*sqrt t*α) := by
  obtain ⟨C₀,hC₀,htrace⟩ := physical_column_insertion_integral g.frame
  obtain ⟨D,hD,hd⟩ := normalDensity_error c g.frame
  obtain ⟨N,hN,hn⟩ := finite_box_jet_bound (fun i => centerFrameMap g.frame (c.chart i))
    (fun i _ h => centerFrameMap_smoothAt g.frame (c.smooth i) h)
  let L := D*N + κ.rIn⁻¹
  have hL : 0 ≤ L := by dsimp [L]; have := κ.rIn_pos; positivity
  refine ⟨C₀*L,mul_nonneg hC₀.le hL,?_⟩
  intro i p hp hs P F b t ht B α
  let f := g.frame
  let e := c.chart i
  let q := chartPlace f e p
  let K := cutoffKernel f e P F κ t p
  let h := fun y => matrixInsertion (K y) b
  let w := fun z => (κ z)^2 * normalDensity c f i p z
  let v := fun z => w z * ∑ j, realPair
    (physicalColumn f e P F p (spinCliffImag b (realSpinAxis j)) t z)
    (physicalColumn f e P F p (realSpinAxis j) t z)
  have hK : Continuous K := (cutoffKernel_smooth f (c.smooth i) P F κ ht hp hs).continuous
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__hessianSpectralWindows.framed_volume_finite g
  have hi : Integrable h g.vol :=
    (continuous_matrixInsertion.comp (hK.prodMk continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hout (y : M) (hy : y ∉ e '' box) : h y = 0 := by
    have hzero : K y = 0 := indicator_of_notMem hy _
    simp [h,hzero,matrixInsertion,realPair]
  have he := physical_normal_integral g i hp hi hout
  have hv (z : HeatSpace) (hz : q z ∈ box) :
      normalDensity c f i p z • h (e (q z)) = v z := by
    have hcol (u : Spinor) : K (e (q z)) u = κ z • physicalColumn f e P F p u t z := by
      change extendBox e (boxSpinKernel f e P F κ t p) (e (q z)) u = _
      rw [extendBox_eq (c.smooth i) _ hz]
      exact boxSpinKernel_centered f (c.smooth i) P F κ t hp z u
    simp only [h,matrixInsertion,hcol,← spinPair_value,map_smul,smul_apply,smul_eq_mul,
      ← Finset.mul_sum,v,w]
    ring
  have vout (z : HeatSpace) (hz : z ∉ q ⁻¹' box) : v z = 0 := by
    have hκ := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ⇑κ from fun h => hz (hs h))
    simp [v,w,hκ]
  have heq : (∫ y, h y ∂g.vol) = ∫ z, v z := by
    rw [← he, ← setIntegral_eq_integral_of_forall_compl_eq_zero vout]
    exact setIntegral_congr_fun (box_open.preimage
      (continuous_const.add (centerFrameMap f e p).continuous)).measurableSet hv
  have hdev z : |w z - 1| ≤ L * ‖z‖ := by
    apply cutoff_density_error κ (normalDensity c f i p) (q ⁻¹' box) κ.rIn_pos
      (mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans hN)) (fun _ => ⟨κ.nonneg,κ.le_one⟩)
      (fun z hz => κ.one_of_mem_closedBall (ball_subset_closedBall hz))
      (fun z hz => hs (subset_tsupport _ (Function.mem_support.mpr hz)))
    intro z hz
    apply (hd i p hp z hz).trans
    gcongr
    exact (hn i p hp).1
  exact heq ▸ htrace e P F p b ht hL w (cutoffDensity_continuous g i κ p hs).aestronglyMeasurable hdev

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
