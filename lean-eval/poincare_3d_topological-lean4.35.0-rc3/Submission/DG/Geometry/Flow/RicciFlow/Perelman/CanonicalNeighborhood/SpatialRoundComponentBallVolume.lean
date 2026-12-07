-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Volume/Bishop/LocalBallRatio.lean, DifferentialGeometry/Geometry/Metric/Sphere/Round/BallVolumeBound.lean, DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SimplyConnectedSpaceForm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentVolume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentBallVolume.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Volume.Bishop.CompactBall
import Submission.DG.Geometry.Comparison.Volume.Segment.Count
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Metric.Distance.Ball
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Geometry.Metric.Sphere.Round.Metric
import Submission.DG.Analysis.Integration.Measure.Parametric.AreaFormula
import Submission.DG.Analysis.Integration.Measure.Riemannian.Euclidean
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricComparison
import Submission.DG.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import Submission.DG.Topology.Covering.SimplyConnected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundCanonicalWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.VolumeTransport
import Submission.DG.Geometry.Comparison.BonnetMyers.RicciPointwise
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/LocalBallRatio.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianBallOf_bishop_gromov_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcpt : IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
    have hset : Metric.closedEBall p (ENNReal.ofReal R) =
        {x : M | riemannianEDistOf (I := I) g p x ≤ ENNReal.ofReal R} := by
      ext x
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
      rfl
    rw [hset]
    exact hcomplete.closedEBall_isCompact p R
  have hrel := bishop_gromov_of_isCompact_closedEBall g hEnorm p hq hr hrR hcpt
    (fun y v hy => hRic y hy v)
  simpa only [riemannianBallOf, riemannianEDistOf] using hrel

theorem riemannianBallOf_volume_ratio_ge_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v) :
    ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) *
        (r / (2 * R)) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  set n : ℕ := Module.finrank ℝ E with hndef
  set d : ℕ := n - 1 with hddef
  have hn : d + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
  have hR : 0 < R := hr.trans_le hrR
  have hrel := riemannianBallOf_bishop_gromov_of_ricci_lower g hcomplete p hq hr hrR hRic
  set Vr := hyperbolicRadialVolume q d r with hVr
  have hVr_pos : 0 < Vr := (pow_pos (half_pos hr) _).trans_le (hyperbolicRadialVolume_ge d hq hr)
  have hratio := hyperbolicRadialVolume_ratio_le d hq hr hrR
  rw [hn] at hratio
  set c : ℝ := Real.exp (-(q * (d : ℝ) * R)) * (r / (2 * R)) ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  have hkey : c * (Real.exp (q * (d : ℝ) * R) * (R / (r / 2)) ^ n) = 1 := by
    rw [hc, Real.exp_neg]
    have h1 : (r / (2 * R)) ^ n * (R / (r / 2)) ^ n = 1 := by
      rw [← mul_pow]
      have : r / (2 * R) * (R / (r / 2)) = 1 := by field_simp
      rw [this, one_pow]
    have h2 : (Real.exp (q * (d : ℝ) * R))⁻¹ * Real.exp (q * (d : ℝ) * R) = 1 :=
      inv_mul_cancel₀ (Real.exp_pos _).ne'
    calc (Real.exp (q * (d : ℝ) * R))⁻¹ * (r / (2 * R)) ^ n *
          (Real.exp (q * (d : ℝ) * R) * (R / (r / 2)) ^ n)
        = ((Real.exp (q * (d : ℝ) * R))⁻¹ * Real.exp (q * (d : ℝ) * R)) *
          ((r / (2 * R)) ^ n * (R / (r / 2)) ^ n) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hVR : ENNReal.ofReal (hyperbolicRadialVolume q d R) ≤
      ENNReal.ofReal (Real.exp (q * (d : ℝ) * R) * (R / (r / 2)) ^ n * Vr) :=
    ENNReal.ofReal_le_ofReal hratio
  have hV0 : ENNReal.ofReal Vr ≠ 0 := (ENNReal.ofReal_pos.mpr hVr_pos).ne'
  have hVt : ENNReal.ofReal Vr ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hV0 hVt).mp
  calc ENNReal.ofReal c * riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal Vr
      = ENNReal.ofReal c * (riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal Vr) := by rw [mul_assoc]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (hyperbolicRadialVolume q d R) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r)) := mul_le_mul' le_rfl hrel
    _ ≤ ENNReal.ofReal c *
        (ENNReal.ofReal (Real.exp (q * (d : ℝ) * R) * (R / (r / 2)) ^ n * Vr) *
          riemannianVolumeMeasure I M g (riemannianBallOf g p r)) :=
        mul_le_mul' le_rfl (mul_le_mul' hVR le_rfl)
    _ = riemannianVolumeMeasure I M g (riemannianBallOf g p r) * ENNReal.ofReal Vr := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0, ← mul_assoc, hkey, one_mul, mul_comm]

theorem riemannianBallOf_volume_ratio_ge_of_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      0 ≤ ricciTensor (I := I) g y v v) :
    ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  set n : ℕ := Module.finrank ℝ E with hndef
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hR : 0 < R := hr.trans_le hrR
  have hrel := riemannianBallOf_bishop_gromov_of_ricci_lower g hcomplete p (q := 0) le_rfl hr hrR
    (fun y hy v => by simpa using hRic y hy v)
  have hmodel (s : ℝ) (hs : 0 ≤ s) :
      ENNReal.ofReal (hyperbolicRadialVolume 0 (n - 1) s) =
        ENNReal.ofReal (s ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
    have hnR : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub hnpos]
      norm_num
    rw [hyperbolicRadialVolume_zero, Nat.sub_add_cancel hnpos, hnR, div_eq_mul_inv,
      ENNReal.ofReal_mul (pow_nonneg hs n)]
  rw [hmodel r hr.le, hmodel R hR.le] at hrel
  have hp : ENNReal.ofReal ((n : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hnpos))).ne'
  have hcross : riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) ≤
      ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
    apply (ENNReal.mul_le_mul_iff_left hp ENNReal.ofReal_ne_top).mp
    calc riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) *
          ENNReal.ofReal ((n : ℝ)⁻¹)
        = riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
          (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹)) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) *
          riemannianVolumeMeasure I M g (riemannianBallOf g p r) := hrel
      _ = ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) *
          ENNReal.ofReal ((n : ℝ)⁻¹) := by ring
  have hRn0 : ENNReal.ofReal (R ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
  apply (ENNReal.mul_le_mul_iff_right hRn0 ENNReal.ofReal_ne_top).mp
  calc ENNReal.ofReal (R ^ n) * (ENNReal.ofReal ((r / R) ^ n) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p R))
      = riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (R ^ n * (r / R) ^ n) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hR.le n)]
        ring
    _ = riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) := by
        rw [← mul_pow, mul_div_cancel₀ r hR.ne']
    _ ≤ ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) := hcross

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/LocalBallRatio.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Round/BallVolumeBound.lean ======
section


set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Integral.Measure (paramDensity paramGramMatrix paramGramMatrix_apply
  modelHaar riemannianVolumeMeasure)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology Matrix

namespace DifferentialGeometry.Geometry

section MatrixDet

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigenvalues_le_of_rayleigh
    {A : Matrix ι ι Real} {a : Real} (hA : A.IsHermitian)
    (hray : ∀ v : EuclideanSpace Real ι, ‖v‖ = 1 →
      RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v)) ≤ a) :
    ∀ i, hA.eigenvalues i ≤ a := by
  intro i
  rw [hA.eigenvalues_eq i]
  exact hray (hA.eigenvectorBasis i) (hA.eigenvectorBasis.norm_eq_one i)

private lemma det_le_one_of_rayleigh
    {A : Matrix ι ι Real} (hA : A.PosSemidef)
    (hray : ∀ v : EuclideanSpace Real ι, ‖v‖ = 1 →
      RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v)) ≤ 1) :
    A.det ≤ 1 := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact_mod_cast hA.eigenvalues_nonneg i
  · exact_mod_cast eigenvalues_le_of_rayleigh hA.isHermitian hray i

private lemma det_le_one_of_dotProduct
    {A : Matrix ι ι Real} (hA : A.PosSemidef)
    (hray : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x) :
    A.det ≤ 1 := by
  refine det_le_one_of_rayleigh hA (fun v hv ↦ ?_)
  have hnorm : (⇑v : ι → Real) ⬝ᵥ ⇑v = 1 := by
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (𝕜 := Real) v v
    rw [star_trivial] at h1
    have h2 : (⇑v : ι → Real) ⬝ᵥ ⇑v = ‖v‖ ^ 2 := by
      rw [← h1]
      exact real_inner_self_eq_norm_sq v
    rw [h2, hv, one_pow]
  simp only [star_trivial, RCLike.re_to_real]
  exact (hray ⇑v).trans hnorm.le

private lemma det_le_of_quad_le
    {A B : Matrix ι ι Real} (hA : A.PosSemidef) (hB : B.PosDef)
    (hAB : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  classical
  have quad_symm : ∀ (S : Matrix ι ι Real), Sᵀ = S → ∀ x z : ι → Real,
      x ⬝ᵥ (S *ᵥ z) = (S *ᵥ x) ⬝ᵥ z := by
    intro S hS x z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]
  set P := CFC.sqrt B with hP_def
  have hP_nonneg : (0 : Matrix ι ι Real) ≤ P := by
    rw [hP_def]
    exact CFC.sqrt_nonneg B
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hP_nonneg
  have hP_herm : Pᴴ = P := hP_psd.isHermitian
  have hPsymm : Pᵀ = P := by
    ext i j
    simpa [Matrix.transpose_apply, star_trivial] using hP_psd.isHermitian.apply i j
  have hPP : P * P = B := by
    rw [hP_def]
    exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)
  have hdetB_pos : 0 < B.det := hB.det_pos
  have hdetPP : P.det * P.det = B.det := by rw [← Matrix.det_mul, hPP]
  have hdetP_ne : P.det ≠ 0 := fun h0 ↦
    hdetB_pos.ne' (by rw [← hdetPP, h0, zero_mul])
  have hdetP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdetP_ne
  have hPinv_r : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdetP_unit
  have hPinv_l : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdetP_unit
  have hPinvsymm : (P⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPsymm]
  have hC_psd : (P⁻¹ * A * P⁻¹).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same P⁻¹
    rwa [Matrix.conjTranspose_nonsing_inv, hP_herm] at h
  have hC_ray : ∀ x : ι → Real,
      x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) ≤ x ⬝ᵥ x := by
    intro x
    have hPw : P *ᵥ (P⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hPinv_r, Matrix.one_mulVec]
    have e1 : x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) =
        (P⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (P⁻¹ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact quad_symm P⁻¹ hPinvsymm x (A *ᵥ (P⁻¹ *ᵥ x))
    have e3 : (P⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (P⁻¹ *ᵥ x)) = x ⬝ᵥ x := by
      rw [← hPP, ← Matrix.mulVec_mulVec,
        quad_symm P hPsymm (P⁻¹ *ᵥ x) (P *ᵥ (P⁻¹ *ᵥ x)), hPw]
    calc
      x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) =
          (P⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (P⁻¹ *ᵥ x)) := e1
      _ ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (P⁻¹ *ᵥ x)) := hAB (P⁻¹ *ᵥ x)
      _ = x ⬝ᵥ x := e3
  have hdetC : (P⁻¹ * A * P⁻¹).det ≤ 1 :=
    det_le_one_of_dotProduct hC_psd hC_ray
  have hACM : P * (P⁻¹ * A * P⁻¹) * P = A := by
    rw [show P * (P⁻¹ * A * P⁻¹) * P =
      (P * P⁻¹) * A * (P⁻¹ * P) by simp only [mul_assoc]]
    rw [hPinv_r, hPinv_l, one_mul, mul_one]
  have hdetA : A.det = B.det * (P⁻¹ * A * P⁻¹).det := by
    have hcongr := congrArg Matrix.det hACM
    rw [Matrix.det_mul, Matrix.det_mul] at hcongr
    rw [← hcongr, ← hdetPP]
    ring
  rw [hdetA]
  exact mul_le_of_le_one_right hdetB_pos.le hdetC

end MatrixDet

variable {n : ℕ}

private instance ballVolumeBoundFact (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private local instance ballVolumeBoundMeasurable (n : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance ballVolumeBoundBorel (n : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

private def graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (R y : EuclideanSpace ℝ (Fin (n + 1))) + Real.sqrt (1 - ‖y‖ ^ 2) • v

private theorem graphMap_mem_sphere {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : graphMap R y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have h0 : ⟪(R y : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  have hnorm : ‖(R y : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖y‖ := by
    rw [Submodule.norm_coe, R.norm_map]
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have horth : ⟪(R y : EuclideanSpace ℝ (Fin (n + 1))), Real.sqrt (1 - ‖y‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (R y : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt (1 - ‖y‖ ^ 2) • v) horth
  have h3 : ‖graphMap R y‖ ^ 2 = 1 := by
    rw [graphMap, sq, h2, hnorm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hv, mul_one, Real.mul_self_sqrt h1]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (graphMap R y)]

private theorem contDiffAt_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) : ContDiffAt ℝ ∞ (graphMap R) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hR : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) => (R z : EuclideanSpace ℝ (Fin (n + 1)))) y :=
    ((Submodule.subtypeL (ℝ ∙ v)ᗮ).contDiff.comp R.contDiff).contDiffAt
  have hsq : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2) y :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) => Real.sqrt (1 - ‖z‖ ^ 2)) y :=
    (contDiffAt_const.sub hsq).sqrt (by positivity)
  exact hR.add (hsqrt.smul contDiffAt_const)

private def graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun y => by
    classical
    exact if hy : ‖y‖ < 1 then ⟨graphMap R y, graphMap_mem_sphere hv R hy⟩
      else ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

private theorem coe_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) :
    (graphParam hv R y : EuclideanSpace ℝ (Fin (n + 1))) = graphMap R y := by
  rw [graphParam, dite_eq_left hy]

private def graphDomain (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨ball 0 1, isOpen_ball⟩

private theorem contMDiffAt_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ graphDomain n) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ (graphParam hv R) y := by
  have hmem : ∀ z : graphDomain n, ‖(z : EuclideanSpace ℝ (Fin n))‖ < 1 :=
    fun z => mem_ball_zero_iff.mp z.2
  have hamb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun z : graphDomain n => graphMap R (z : EuclideanSpace ℝ (Fin n))) := by
    intro z
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (U := graphDomain n)
      (f := graphMap R)).mpr (contDiffAt_graphMap R (hmem z)).contMDiffAt
  have hcod := ContMDiff.codRestrict_sphere (n := n) hamb
    (fun z => graphMap_mem_sphere hv R (hmem z))
  have heq : (fun z : graphDomain n => graphParam hv R (z : EuclideanSpace ℝ (Fin n))) =
      Set.codRestrict (fun z : graphDomain n => graphMap R (z : EuclideanSpace ℝ (Fin n))) _
        (fun z => graphMap_mem_sphere hv R (hmem z)) := by
    funext z
    exact Subtype.ext (coe_graphParam hv R (hmem z))
  have hsub : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun z : graphDomain n => graphParam hv R (z : EuclideanSpace ℝ (Fin n))) ⟨y, hy⟩ := by
    rw [heq]
    exact hcod ⟨y, hy⟩
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓡 n)
    (U := graphDomain n) (f := graphParam hv R) (x := ⟨y, hy⟩)).mp hsub

private theorem contMDiffOn_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) 1 (graphParam hv R) (ball 0 1) :=
  fun _ hy => ((contMDiffAt_graphParam hv R hy).contMDiffWithinAt).of_le (by simp)

private def graphProj {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto

private theorem graphProj_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : EuclideanSpace ℝ (Fin n)) :
    graphProj R (graphMap R y) = y := by
  simp [graphProj, graphMap]

private theorem norm_graphProj_le {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖graphProj R w‖ ≤ ‖w‖ := by
  change ‖R.symm ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto w)‖ ≤ ‖w‖
  rw [LinearIsometryEquiv.norm_map]
  exact (ℝ ∙ v)ᗮ.norm_orthogonalProjectionOnto_apply_le w

private theorem norm_le_norm_fderiv_graphMap {v : EuclideanSpace ℝ (Fin (n + 1))}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ ‖fderiv ℝ (graphMap R) y z‖ := by
  have hG : HasFDerivAt (graphMap R) (fderiv ℝ (graphMap R) y) y :=
    ((contDiffAt_graphMap R hy).differentiableAt (by simp)).hasFDerivAt
  have hcomp := (graphProj R).hasFDerivAt.comp y hG
  have hid : HasFDerivAt (graphProj R ∘ graphMap R)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    have hfun : graphProj R ∘ graphMap R = id := funext (graphProj_graphMap R)
    rw [hfun]
    exact hasFDerivAt_id y
  have huniq := hcomp.unique hid
  have hz : graphProj R (fderiv ℝ (graphMap R) y z) = z := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L z)
      huniq
    simpa using this
  calc ‖z‖ = ‖graphProj R (fderiv ℝ (graphMap R) y z)‖ := by rw [hz]
    _ ≤ ‖fderiv ℝ (graphMap R) y z‖ := norm_graphProj_le R _

private theorem dIncl_mfderiv_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ < 1) (z : EuclideanSpace ℝ (Fin n)) :
    dIncl (n := n) (graphParam hv R y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) =
      fderiv ℝ (graphMap R) y z := by
  have hyU : y ∈ graphDomain n := mem_ball_zero_iff.mpr hy
  have hdiffΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y :=
    (contMDiffAt_graphParam hv R hyU).mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hdiffι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      (graphParam hv R y) :=
    (contMDiff_coe_sphere (n := n)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I' := 𝓡 n)
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (f := graphParam hv R)
    (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))))
    y hdiffι hdiffΨ z
  have hcoe : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) ∘ graphParam hv R =ᶠ[𝓝 y] graphMap R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact coe_graphParam hv R (mem_ball_zero_iff.mp hw)
  rw [mfderiv_eq_fderiv, hcoe.fderiv_eq] at hcomp
  have hkey : dIncl (n := n) (graphParam hv R y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) =
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        (graphParam hv R y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (graphParam hv R) y z) := by
    with_unfolding_all rfl
  exact hkey.trans hcomp.symm

private theorem paramGramMatrix_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    paramGramMatrix (I := 𝓡 n) (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
        (graphParam hv R) y =
      Matrix.gram ℝ (fun i => fderiv ℝ (graphMap R) y
        (Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n)) i)) := by
  ext i j
  rw [paramGramMatrix_apply, roundMetric_inner, dIncl_mfderiv_graphParam hv R hy,
    dIncl_mfderiv_graphParam hv R hy, Matrix.gram_apply]

private theorem sqrt_det_gram_le_paramDensity_graphParam {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    Real.sqrt (Matrix.gram ℝ (Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n)))).det ≤
      paramDensity (I := 𝓡 n) (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
        (graphParam hv R) y := by
  classical
  rw [DifferentialGeometry.Integral.Measure.paramDensity_apply, paramGramMatrix_graphParam hv R hy]
  apply Real.sqrt_le_sqrt
  set b := Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n))
  set L := fderiv ℝ (graphMap R) y
  have hL : ∀ u, ‖u‖ ≤ ‖L u‖ := norm_le_norm_fderiv_graphMap R hy
  have hinj : LinearMap.ker (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
    have hu' : L u = 0 := hu
    have := hL u
    rw [hu', norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hli : LinearIndependent ℝ (fun i => L (b i)) :=
    b.linearIndependent.map' (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      hinj
  refine det_le_of_quad_le (Matrix.posSemidef_gram ℝ b)
    (Matrix.posDef_gram_of_linearIndependent hli) fun x => ?_
  have h1 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) b x x
  have h2 := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i => L (b i)) x x
  simp only [star_trivial] at h1 h2
  rw [h1, h2]
  have hsum : ∑ i, x i • L (b i) = L (∑ i, x i • b i) := by
    simp only [map_sum, map_smul]
  rw [hsum, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2

private theorem graphParam_injOn {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    Set.InjOn (graphParam hv R) (ball 0 1) := by
  intro y hy y' hy' h
  have hcoe := congrArg (fun w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    graphProj R (w : EuclideanSpace ℝ (Fin (n + 1)))) h
  simpa only [coe_graphParam hv R (mem_ball_zero_iff.mp hy),
    coe_graphParam hv R (mem_ball_zero_iff.mp hy'), graphProj_graphMap] using hcoe

private theorem volume_ball_le_of_graph {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  set b := Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n))
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) •
        modelHaar (E := EuclideanSpace ℝ (Fin n)) := by
    have h :=
      DifferentialGeometry.Integral.Measure.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume b
    rw [← h, modelHaar, withDensity_const]
    rfl
  rw [hvol, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
  calc ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) ∂modelHaar (E := EuclideanSpace ℝ (Fin n))
      ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal (paramDensity (I := 𝓡 n)
            (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) (graphParam hv R) y)
          ∂modelHaar (E := EuclideanSpace ℝ (Fin n)) :=
        setLIntegral_mono' measurableSet_ball fun y hy =>
          ENNReal.ofReal_le_ofReal
            (sqrt_det_gram_le_paramDensity_graphParam hv R (mem_ball_zero_iff.mp hy))
    _ = riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n))
          (graphParam hv R '' ball 0 1) :=
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_eq
          (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) isOpen_ball
          measurableSet_ball Subset.rfl (contMDiffOn_graphParam hv R)
          (graphParam_injOn hv R)).symm
    _ ≤ _ := measure_mono (subset_univ _)

private theorem volume_ball_le_riemannianVolumeMeasure_roundMetric (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  let R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    ((stdOrthonormalBasis ℝ ((ℝ ∙ v)ᗮ)).reindex
      (finCongr (Submodule.finrank_orthogonal_span_singleton hv0))).repr.symm
  exact volume_ball_le_of_graph hv R

theorem ofReal_sqrt_pi_pow_div_gamma_le_riemannianVolumeMeasure_roundMetric_univ
    (n : ℕ) [NeZero n] :
    ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)) ≤
      riemannianVolumeMeasure (I := 𝓡 n) (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)) univ := by
  have h := volume_ball_le_riemannianVolumeMeasure_roundMetric n
  have hpos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hpos
  rw [InnerProductSpace.volume_ball, finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow,
    one_mul] at h
  exact h

theorem ofReal_four_pi_div_three_le_riemannianVolumeMeasure_roundMetric_univ :
    ENNReal.ofReal (4 * Real.pi / 3) ≤
      riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) univ := by
  have h := ofReal_sqrt_pi_pow_div_gamma_le_riemannianVolumeMeasure_roundMetric_univ 3
  have hG : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    have h1 : ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 * Real.pi / 3 := by
    have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hcube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, hsq]
    rw [hcube]
    field_simp
  rw [hG, hpi] at h
  exact h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Round/BallVolumeBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SimplyConnectedSpaceForm.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry
namespace Geometry

open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private instance simplyConnectedSpaceFormFinFact (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

theorem exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    [CompactSpace M] [SimplyConnectedSpace M] [I.Boundaryless]
    {n : ℕ} (hn : 1 < n) (hdim : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    ∃ Φ : M ≃ₘ⟮I, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ (x : M) (v w : TangentSpace I x),
        (roundMetric (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).inner (Φ x)
            (mfderiv I (𝓡 n) Φ x v) (mfderiv I (𝓡 n) Φ x w) =
          c * g.inner x v w := by
  obtain ⟨cover, hlocal, -, hcovering, hmetric⟩ :=
    exists_round_sphere_cover_of_constant_positive_sectional_curvature
      (I := I) (M := M) hn inferInstance inferInstance inferInstance hdim g c hc hsec
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  let _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  let e := hcovering.diffeomorphSc hlocal
  refine ⟨e.symm, fun x v w => ?_⟩
  have hcomp (u : TangentSpace I x) :
      mfderiv (𝓡 n) I cover (e.symm x) (mfderiv I (𝓡 n) e.symm x u) = u := by
    have hce : cover ∘ e.symm = id := by
      funext y
      exact e.apply_symm_apply y
    have h := mfderiv_comp_apply (I := I) (I' := 𝓡 n) (I'' := I) (f := e.symm) (g := cover) x
      (e.contMDiff.mdifferentiableAt (by simp)) (e.symm.contMDiff.mdifferentiableAt (by simp)) u
    rw [hce, mfderiv_id] at h
    exact h.symm
  have hx : cover (e.symm x) = x := e.apply_symm_apply x
  have h := hmetric (e.symm x) (mfderiv I (𝓡 n) e.symm x v) (mfderiv I (𝓡 n) e.symm x w)
  rw [scaleMetric_inner, hcomp v, hcomp w, hx] at h
  exact h.symm

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Quotient/SimplyConnectedSpaceForm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentVolume.lean ======
section


set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_isometry_roundSphereThree_of_constantCurvature
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold I3 ∞ Z]
    [T2Space Z] [CompactSpace Z] [SimplyConnectedSpace Z]
    (h : SmoothRiemannianMetric I3 Z)
    (hcc : ∀ z (v w : TangentSpace I3 z),
      metricRm04At h z (fun i : Fin 4 => ![v, w, w, v] i) =
        (1 / 6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w) ^ 2)) :
    ∃ Φ : Z ≃ₘ⟮I3, I3⟯ RoundSphereThree, ∀ z (v w : TangentSpace I3 z),
      roundSphereThreeMetric.inner (Φ z) (mfderiv I3 I3 Φ z v) (mfderiv I3 I3 Φ z w) =
        h.inner z v w := by
  have hsec : ∀ x : Z, ∀ X Y : TangentSpace I3 x,
      metricRm04StandardAt (I := I3) (M := Z) h x X Y Y X =
        (1 / 6 : ℝ) * (h.inner x X X * h.inner x Y Y - h.inner x X Y * h.inner x X Y) := by
    intro x X Y
    have hvec : vec4 X Y Y X = (fun i : Fin 4 => ![X, Y, Y, X] i) := by
      funext i
      fin_cases i <;> simp [vec4]
    rw [metricRm04StandardAt_apply, hvec, hcc, sq]
  obtain ⟨Φ, hΦ⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
    (I := I3) (M := Z) (n := 3) (by norm_num) (by simp [ThreeSpace]) h (1 / 6) (by norm_num) hsec
  refine ⟨Φ, fun z v w => ?_⟩
  change 6 * (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner (Φ z)
      (mfderiv I3 I3 Φ z v) (mfderiv I3 I3 Φ z w) = h.inner z v w
  rw [hΦ z v w]
  ring

theorem ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_roundSphereThree_univ :
    ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) ≤
      riemannianVolumeMeasure I3 RoundSphereThree roundSphereThreeMetric univ := by
  have hround := ofReal_four_pi_div_three_le_riemannianVolumeMeasure_roundMetric_univ
  have hscale := volume_scale_apply (I := I3) (M := RoundSphereThree) 6 (by norm_num)
    (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) univ
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hscale
  have hpow : ENNReal.ofReal (Real.sqrt 6) ^ 3 = ENNReal.ofReal (6 * Real.sqrt 6) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 6)]
    congr 1
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [pow_succ, hsq]
  have hconst : 8 * Real.sqrt 6 * Real.pi = 6 * Real.sqrt 6 * (4 * Real.pi / 3) := by ring
  change ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) ≤
    riemannianVolumeMeasure I3 RoundSphereThree
      (scaleMetric (I := I3) 6 (by norm_num)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))) univ
  rw [hscale, hpow, hconst, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl hround

theorem ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_univ_of_constantCurvature
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold I3 ∞ Z]
    [T2Space Z] [CompactSpace Z] [SimplyConnectedSpace Z]
    (h : SmoothRiemannianMetric I3 Z)
    (hcc : ∀ z (v w : TangentSpace I3 z),
      metricRm04At h z (fun i : Fin 4 => ![v, w, w, v] i) =
        (1 / 6 : ℝ) * (h.inner z v v * h.inner z w w - (h.inner z v w) ^ 2)) :
    ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) ≤ riemannianVolumeMeasure I3 Z h univ := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_roundSphereThree_of_constantCurvature h hcc
  have hsand := riemannianVolumeMeasure_image_sandwich h roundSphereThreeMetric
    Φ.toPartialDiffeomorph isOpen_univ (subset_univ _) isCompact_univ (subset_univ _)
    one_pos one_pos
    (fun y _ v => by
      rw [one_mul]
      exact (hΦ y v v).symm.le)
    (fun y _ v => by
      rw [one_mul]
      exact (hΦ y v v).le)
  have himage : (Φ.toPartialDiffeomorph : Z → RoundSphereThree) '' univ = univ :=
    image_univ_of_surjective Φ.surjective
  have hupper := hsand.2
  rw [himage] at hupper
  have hone : ENNReal.ofReal (Real.sqrt (1 ^ Module.finrank ℝ ThreeSpace)) = 1 := by
    simp
  rw [hone, one_mul] at hupper
  exact ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_roundSphereThree_univ.trans
    hupper

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem SpatialRoundComponent.volume_lower_of_simplyConnected
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {x : M} {U : Set M}
    (D : SpatialRoundComponent g eps x U) [SimplyConnectedSpace U] :
    ENNReal.ofReal (4 * Real.sqrt 3 * Real.pi /
        (metricScalarAt g x * Real.sqrt (metricScalarAt g x))) ≤
      riemannianVolumeMeasure I3 M g U := by
  let _ := D.topology
  let _ := D.charted
  let _ := D.smooth
  let _ := D.t2
  let _ := D.compact
  set Q := metricScalarAt g x
  have hQ : 0 < Q := D.Q_pos
  let e : D.Z ≃ₜ U :=
    ((Homeomorph.Set.univ D.Z).symm.trans (Homeomorph.setCongr D.source_eq.symm)).trans
      (D.map.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr D.target_eq))
  let _ : SimplyConnectedSpace D.Z := e.toHomotopyEquiv.simplyConnectedSpace
  have hvolZ :=
    ofReal_eight_sqrt_six_mul_pi_le_riemannianVolumeMeasure_univ_of_constantCurvature
      D.metric D.constant_curvature
  have hsand := riemannianVolumeMeasure_image_sandwich D.metric g D.map isOpen_univ
    (by rw [D.source_eq]) isCompact_univ (subset_univ _)
    (by positivity : (0 : ℝ) < 2 * Q) (by positivity : (0 : ℝ) < 2 / Q)
    (fun y _ v => by
      have hb := (D.metric_bounds y v).1
      nlinarith)
    (fun y _ v => by
      have hb := (D.metric_bounds y v).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
      nlinarith)
  have himage : (D.map : D.Z → M) '' univ = U := by
    have h1 : (D.map : D.Z → M) '' univ = (D.map : D.Z → M) '' D.map.source := by
      rw [D.source_eq]
    exact h1.trans (D.map.toPartialEquiv.image_source_eq_target.trans D.target_eq)
  have hlower := hsand.1
  rw [himage] at hlower
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hlower
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hsqrt : Real.sqrt ((2 * Q) ^ 3) = 2 * Real.sqrt 2 * (Q * Real.sqrt Q) := by
    have hnn : 0 ≤ 2 * Real.sqrt 2 * (Q * Real.sqrt Q) := by positivity
    rw [show (2 * Q) ^ 3 = (2 * Real.sqrt 2 * (Q * Real.sqrt Q)) ^ 2 by
      have hexp : (2 * Real.sqrt 2 * (Q * Real.sqrt Q)) ^ 2 =
          4 * Real.sqrt 2 ^ 2 * Q ^ 2 * Real.sqrt Q ^ 2 := by ring
      rw [hexp, hs2, hsQ]
      ring]
    exact Real.sqrt_sq hnn
  have hsix : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hQs : 0 < Q * Real.sqrt Q := mul_pos hQ (Real.sqrt_pos.mpr hQ)
  have hprod : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) *
      ENNReal.ofReal (4 * Real.sqrt 3 * Real.pi / (Q * Real.sqrt Q)) =
      ENNReal.ofReal (8 * Real.sqrt 6 * Real.pi) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsqrt, hsix]
    congr 1
    field_simp
    ring
  have hB0 : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) ≠ 0 := by
    rw [hsqrt]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hchain : ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) *
      ENNReal.ofReal (4 * Real.sqrt 3 * Real.pi / (Q * Real.sqrt Q)) ≤
      ENNReal.ofReal (Real.sqrt ((2 * Q) ^ 3)) * riemannianVolumeMeasure I3 M g U := by
    rw [hprod]
    exact hvolZ.trans hlower
  exact (ENNReal.mul_le_mul_iff_right hB0 ENNReal.ofReal_ne_top).mp hchain

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentBallVolume.lean ======
section


set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp⟩

theorem sqrt_scalarAt_mul_le_three_of_rm_le {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M] [T2Space M] (g : SmoothRiemannianMetric I3 M)
    (x : M)
    {r : ℝ} (hcurv : r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) :
    Real.sqrt (metricScalarAt g x) * r ≤ 3 := by
  rcases lt_or_ge r 0 with hr | hr
  · nlinarith [Real.sqrt_nonneg (metricScalarAt g x)]
  set N := normSq0S g x 4 (metricRm04At g x) with hNdef
  have hN : 0 ≤ N := normSq0S_nonneg _ _ _ _
  have hscalar : metricScalarAt g x ≤ 9 * Real.sqrt N := by
    have hh := (le_abs_self (metricScalarAt g x)).trans (scalar_abs_le_rm g x)
    change metricScalarAt g x ≤ (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * _ at hh
    norm_num [ThreeSpace] at hh
    exact hh
  have hsN : Real.sqrt N * r ^ 2 ≤ 1 := by
    have hsq : (r ^ 2 * Real.sqrt N) ^ 2 ≤ 1 := by
      rw [mul_pow, ← pow_mul, Real.sq_sqrt hN]
      exact hcurv
    have hnn : 0 ≤ r ^ 2 * Real.sqrt N := by positivity
    nlinarith
  rcases le_or_gt (metricScalarAt g x) 0 with hQ | hQ
  · rw [Real.sqrt_eq_zero'.mpr hQ, zero_mul]
    norm_num
  have hQr : (Real.sqrt (metricScalarAt g x) * r) ^ 2 ≤ 3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
    nlinarith [sq_nonneg r]
  exact abs_le_of_sq_le_sq' hQr (by norm_num) |>.2

theorem exists_ball_volume_of_spatialRoundComponent (C1 C2 : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {x : P.Carrier} {eps : ℝ}
      (W : SpatialCanonicalWitness g eps C1 C2 x), W.domain.carrier = connectedComponent x →
      SpatialRoundComponent g eps x W.domain.carrier →
      SimplyConnectedSpace (connectedComponent x) → ∀ r : ℝ, 0 < r →
      r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1 →
      ENNReal.ofReal (κ * r ^ 3) ≤
        riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g x r) := by
  set A := max C1 1 with hAdef
  set B := max C2 1 with hBdef
  have hA : 1 ≤ A := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨Real.exp (-(18 * A * Real.sqrt B)) * (4 * Real.sqrt 3 * Real.pi) / (216 * A ^ 3),
    by positivity, ?_⟩
  intro P g x eps W whole D hsc r hr hcurv
  set Q := metricScalarAt g x with hQdef
  have hQ : 0 < Q := W.Q_pos
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsQsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  set L := 3 * A / Real.sqrt Q with hLdef
  have hL : 0 < L := by positivity
  have hrL : r ≤ L := by
    have h3 := sqrt_scalarAt_mul_le_three_of_rm_le g x hcurv
    rw [hLdef, le_div_iff₀ hsQ]
    nlinarith
  have hball : riemannianBallOf g x L ⊆ W.domain.carrier := by
    rw [whole]
    exact DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen
      (I := I3) g x L
  have hdomain : W.domain.carrier ⊆ riemannianBallOf g x L := by
    refine W.inside_ball.trans (riemannianBallOf_mono g x ?_)
    have hrad : W.radius ≤ A / Real.sqrt Q :=
      W.radius_upper.trans (div_le_div_of_nonneg_right (le_max_left _ _) hsQ.le)
    have hApos : 0 ≤ A / Real.sqrt Q := by positivity
    rw [hLdef, mul_div_assoc]
    linarith
  set q := 3 * Real.sqrt (B * Q) with hqdef
  have hq : 0 ≤ q := by positivity
  have hRic : ∀ y ∈ riemannianBallOf g x L, ∀ v : TangentSpace I3 y,
      -(((Module.finrank ℝ ThreeSpace - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I3) g y v v := by
    intro y hy v
    have hrm : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ B * Q :=
      (W.rm_bound y (hball hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le)
    have hlow := Geometry.Riemannian.BonnetMyers.ricciLowerAt_of_rm (I := I3) g hrm v
    have hinner : 0 ≤ g.inner y v v := by
      rcases eq_or_ne v 0 with hv | hv
      · subst v
        simp
      · exact (g.pos y v hv).le
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
    rw [hdim] at hlow ⊢
    have hq2 : q ^ 2 = 9 * (B * Q) := by
      rw [hqdef, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have hcoef : -(((3 - 1 : ℕ) : ℝ) * q ^ 2) ≤ -(((3 : ℕ) : ℝ) ^ 2 * (B * Q)) := by
      rw [hq2]
      norm_num
      nlinarith [mul_pos (zero_lt_one.trans_le hB) hQ]
    exact (mul_le_mul_of_nonneg_right hcoef hinner).trans hlow
  have hmain :=
    Geometry.Riemannian.VolumeComparison.riemannianBallOf_volume_ratio_ge_of_ricci_lower g
      (RiemannianMetricComplete.of_compact g) x hq hr hrL hRic
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp
  rw [hdim] at hmain
  have hU : ENNReal.ofReal (4 * Real.sqrt 3 * Real.pi / (Q * Real.sqrt Q)) ≤
      riemannianVolumeMeasure I3 P.Carrier g (riemannianBallOf g x L) := by
    rw [← whole] at hsc
    exact (D.volume_lower_of_simplyConnected).trans (measure_mono hdomain)
  have hexp : q * ((3 - 1 : ℕ) : ℝ) * L = 18 * A * Real.sqrt B := by
    rw [hqdef, hLdef, Real.sqrt_mul (by positivity)]
    field_simp
    norm_num
  rw [hexp] at hmain
  have hcoef : Real.exp (-(18 * A * Real.sqrt B)) * (4 * Real.sqrt 3 * Real.pi) /
        (216 * A ^ 3) * r ^ 3 =
      Real.exp (-(18 * A * Real.sqrt B)) * (r / (2 * L)) ^ 3 *
        (4 * Real.sqrt 3 * Real.pi / (Q * Real.sqrt Q)) := by
    rw [hLdef]
    have hQ3 : Q * Real.sqrt Q = Real.sqrt Q ^ 3 := by rw [pow_succ, hsQsq]
    rw [hQ3]
    field_simp
    ring
  rw [hcoef, ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul' le_rfl hU).trans hmain

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/SpatialRoundComponentBallVolume.lean ======
