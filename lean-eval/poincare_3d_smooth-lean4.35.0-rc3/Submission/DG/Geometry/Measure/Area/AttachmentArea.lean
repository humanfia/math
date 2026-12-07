-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/ComplexNullLines.lean, DifferentialGeometry/Topology/LoopSpace/AnnulusSectors.lean, DifferentialGeometry/Topology/LoopSpace/AnnulusDecomposition.lean, DifferentialGeometry/Geometry/Measure/Area/CylinderArea.lean, DifferentialGeometry/Geometry/Measure/Area/RegionCongruence.lean, DifferentialGeometry/Geometry/Measure/Area/LocalReparametrization.lean, DifferentialGeometry/Geometry/Measure/Area/AttachmentSectorArea.lean, DifferentialGeometry/Geometry/Measure/Area/AttachmentInnerArea.lean, DifferentialGeometry/Geometry/Measure/Area/AttachmentArea.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Submission.DG.Topology.LoopSpace.PolarAnnulus
import Submission.DG.Analysis.Elliptic.ComplexPlane.Strip
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Submission.DG.Geometry.Measure.Area.GeodesicAnnulus
import Submission.DG.Geometry.Measure.Area.Manifold
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Geometry.Measure.Area.Reparametrization
import Submission.DG.Topology.LoopSpace.AttachAnnulus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/ComplexNullLines.lean ======
section




noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem volume_complex_re_eq (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton a).prod (MeasurableSet.univ (α := ℝ))).nullMeasurableSet
  have he : Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ (univ : Set ℝ)) = {z : ℂ | z.re = a} := by
    ext z
    simp
  rw [he] at h
  simpa only [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul] using h

theorem volume_complex_im_eq (a : ℝ) : volume {z : ℂ | z.im = a} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((MeasurableSet.univ (α := ℝ)).prod (measurableSet_singleton a)).nullMeasurableSet
  have he : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ {a}) = {z : ℂ | z.im = a} := by
    ext z
    simp
  rw [he] at h
  simpa only [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero] using h

theorem ae_complex_re_ne (a : ℝ) : ∀ᵐ z : ℂ, z.re ≠ a := by
  rw [ae_iff]
  convert volume_complex_re_eq a using 1
  congr 1
  ext z
  simp

theorem ae_complex_im_ne (a : ℝ) : ∀ᵐ z : ℂ, z.im ≠ a := by
  rw [ae_iff]
  convert volume_complex_im_eq a using 1
  congr 1
  ext z
  simp

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/ComplexNullLines.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/AnnulusSectors.lean ======
section




noncomputable section

open Set NormedSpace
open DifferentialGeometry.Analysis
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry.Topology


def annulusPolarMap (z : ℂ) : ℂ :=
  ((z.re + 1) / 2 : ℝ) • (AddCircle.toCircle (z.im : loopCircle) : ℂ)

theorem contDiff_annulusPolarMap : ContDiff ℝ ∞ annulusPolarMap := by
  unfold annulusPolarMap
  simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem norm_annulusPolarMap {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    ‖annulusPolarMap z‖ = (z.re + 1) / 2 := by
  rw [annulusPolarMap, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_pos (by linarith [hz.1] : 0 < (z.re + 1) / 2)]


theorem polarAnnulusCoordinates_annulusPolarMap {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    polarAnnulusCoordinates (annulusPolarMap z) = (z.re, (z.im : loopCircle)) := by
  unfold polarAnnulusCoordinates
  rw [norm_annulusPolarMap hz]
  have hd : radialDirection (annulusPolarMap z) = AddCircle.toCircle (z.im : loopCircle) :=
    radialDirection_pos_smul (by linarith [hz.1] : 0 < (z.re + 1) / 2) _
  rw [hd, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  simp
  ring



theorem exists_annulusPolarMap_lipschitz :
    ∃ K : ℝ≥0, LipschitzOnWith K annulusPolarMap unitSquare := by
  have hconv : Convex ℝ unitSquare := by
    change Convex ℝ ((Complex.reCLM ⁻¹' Icc (0 : ℝ) 1) ∩ (Complex.imCLM ⁻¹' Icc (0 : ℝ) 1))
    exact ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap)
  exact contDiff_annulusPolarMap.contDiffOn.exists_lipschitzOnWith (by simp) hconv isCompact_unitSquare



theorem annulusPolarMap_inverse_dist_le {a : ℝ} {z w : ℂ}
    (hz : z.re ∈ Icc (0 : ℝ) 1) (hw : w.re ∈ Icc (0 : ℝ) 1)
    (hzθ : z.im ∈ Icc a (a + 1 / 2)) (hwθ : w.im ∈ Icc a (a + 1 / 2)) :
    dist z w ≤ 8 * dist (annulusPolarMap z) (annulusPolarMap w) := by
  have hzR : 1 / 2 ≤ ‖annulusPolarMap z‖ := by rw [norm_annulusPolarMap hz]; linarith [hz.1]
  have hwR : 1 / 2 ≤ ‖annulusPolarMap w‖ := by rw [norm_annulusPolarMap hw]; linarith [hw.1]
  have h := polarAnnulusCoordinates_lipschitz.dist_le_mul _ hzR _ hwR
  rw [polarAnnulusCoordinates_annulusPolarMap hz, polarAnnulusCoordinates_annulusPolarMap hw] at h
  have hnorm : ‖((z.im - w.im : ℝ) : loopCircle)‖ = |z.im - w.im| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by
      rw [abs_one, abs_le]
      constructor <;> linarith [hzθ.1, hzθ.2, hwθ.1, hwθ.2])
  have hc : dist (z.im : loopCircle) (w.im : loopCircle) = |z.im - w.im| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, hnorm]
  rw [Prod.dist_eq, Real.dist_eq, hc] at h
  have hn := Complex.norm_le_abs_re_add_abs_im (z - w)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [Complex.dist_eq]
  have hh := max_le_iff.mp h
  norm_num only [NNReal.coe_ofNat] at hh
  linarith [hh.1, hh.2]


def annulusSector (a : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo a (a + 1 / 2)}

theorem isOpen_annulusSector (a : ℝ) : IsOpen (annulusSector a) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem annulusSector_subset_square {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a + 1 / 2 ≤ 1) :
    annulusSector a ⊆ unitSquare := by
  intro z hz
  exact ⟨Ioo_subset_Icc_self hz.1, ⟨ha₀.trans hz.2.1.le, hz.2.2.le.trans ha₁⟩⟩

theorem annulusPolarMap_injective_on_period :
    InjOn annulusPolarMap {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1} := by
  intro z hz w hw heq
  have h := congrArg polarAnnulusCoordinates heq
  rw [polarAnnulusCoordinates_annulusPolarMap hz.1, polarAnnulusCoordinates_annulusPolarMap hw.1] at h
  apply Complex.ext (congrArg Prod.fst h)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
    (by simpa using hz.2) (by simpa using hw.2)).mp (congrArg Prod.snd h)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/AnnulusSectors.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/AnnulusDecomposition.lean ======
section




noncomputable section

open Set MeasureTheory Metric
open DifferentialGeometry.Analysis
open scoped Topology

namespace DifferentialGeometry.Topology



theorem unitSquare_ae_eq_sectors :
    unitSquare =ᵐ[volume] (annulusSector 0 ∪ annulusSector (1 / 2) : Set ℂ) := by
  filter_upwards [ae_complex_re_ne 0, ae_complex_re_ne 1, ae_complex_im_ne 0,
    ae_complex_im_ne (1 / 2), ae_complex_im_ne 1] with z hr₀ hr₁ hi₀ hiₘ hi₁
  apply propext
  constructor
  · rintro ⟨hr, hi⟩
    have hro : z.re ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr.1 hr₀.symm, lt_of_le_of_ne hr.2 hr₁⟩
    by_cases hθ : z.im < 1 / 2
    · exact Or.inl ⟨hro, lt_of_le_of_ne hi.1 hi₀.symm, by simpa using hθ⟩
    · exact Or.inr ⟨hro, lt_of_le_of_ne (le_of_not_gt hθ) hiₘ.symm,
        by have h := lt_of_le_of_ne hi.2 hi₁; linarith⟩
  · rintro (h | h)
    · exact annulusSector_subset_square le_rfl (by norm_num) h
    · exact annulusSector_subset_square (by norm_num) (by norm_num) h

theorem disjoint_annulusSectors : Disjoint (annulusSector 0) (annulusSector (1 / 2)) := by
  apply disjoint_left.mpr
  intro z hz hw
  linarith [hz.2.2, hw.2.1]


theorem annulusPolarMap_injOn_sector (a : ℝ) : InjOn annulusPolarMap (annulusSector a) := by
  intro z hz w hw heq
  apply dist_eq_zero.mp
  have h := annulusPolarMap_inverse_dist_le (Ioo_subset_Icc_self hz.1)
    (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hz.2) (Ioo_subset_Icc_self hw.2)
  rw [heq, dist_self, mul_zero] at h
  exact le_antisymm h dist_nonneg

theorem measurableSet_annulusSector_image (a : ℝ) :
    MeasurableSet (annulusPolarMap '' annulusSector a) :=
  (isOpen_annulusSector a).measurableSet.image_of_continuousOn_injOn
    contDiff_annulusPolarMap.continuous.continuousOn (annulusPolarMap_injOn_sector a)

theorem annulusSector_image_norm {a : ℝ} {z : ℂ}
    (hz : z ∈ annulusPolarMap '' annulusSector a) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [norm_annulusPolarMap (Ioo_subset_Icc_self hw.1)]
  constructor <;> linarith [hw.1.1, hw.1.2]

theorem disjoint_annulusSector_images :
    Disjoint (annulusPolarMap '' annulusSector 0) (annulusPolarMap '' annulusSector (1 / 2)) := by
  apply disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hx' : x ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1} :=
    ⟨Ioo_subset_Icc_self hx.1, hx.2.1.le, by linarith [hx.2.2]⟩
  have hy' : y ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1} :=
    ⟨Ioo_subset_Icc_self hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hxy := annulusPolarMap_injective_on_period hx' hy' heq.symm
  exact disjoint_annulusSectors.le_bot ⟨hx, hxy ▸ hy⟩



theorem mem_annulusSector_images_of_im_ne_zero {z : ℂ}
    (hz : 1 / 2 < ‖z‖ ∧ ‖z‖ < 1) (hzi : z.im ≠ 0) :
    z ∈ annulusPolarMap '' annulusSector 0 ∪ annulusPolarMap '' annulusSector (1 / 2) := by
  let θ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (radialDirection z)
  obtain ⟨t, ht, htθ⟩ := AddCircle.eq_coe_Ico θ
  have hcircle : AddCircle.toCircle (t : loopCircle) = radialDirection z := by
    rw [htθ, ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
  let w : ℂ := ⟨2 * ‖z‖ - 1, t⟩
  have hφ : annulusPolarMap w = z := by
    change ((2 * ‖z‖ - 1 + 1) / 2 : ℝ) • (AddCircle.toCircle (t : loopCircle) : ℂ) = z
    rw [hcircle, show (2 * ‖z‖ - 1 + 1) / 2 = ‖z‖ by ring]
    exact radialDirection_reconstruct z
  have ht₀ : t ≠ 0 := by
    intro heq
    apply hzi
    rw [← hφ]
    simp [annulusPolarMap, w, heq]
  have htₘ : t ≠ 1 / 2 := by
    intro heq
    apply hzi
    have hc : (AddCircle.toCircle (t : loopCircle) : ℂ) = -1 := by
      rw [heq, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
        show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
    rw [← hφ]
    change (((2 * ‖z‖ - 1 + 1) / 2 : ℝ) • (AddCircle.toCircle (t : loopCircle) : ℂ)).im = 0
    rw [hc]
    simp
  have hwr : w.re ∈ Ioo (0 : ℝ) 1 := by
    change 0 < 2 * ‖z‖ - 1 ∧ 2 * ‖z‖ - 1 < 1
    constructor <;> linarith [hz.1, hz.2]
  by_cases htlt : t < 1 / 2
  · exact Or.inl ⟨w, ⟨hwr, lt_of_le_of_ne ht.1 ht₀.symm, by simpa [w] using htlt⟩, hφ⟩
  · exact Or.inr ⟨w, ⟨hwr, lt_of_le_of_ne (le_of_not_gt htlt) htₘ.symm,
      by dsimp [w]; linarith [ht.2]⟩, hφ⟩



theorem closedDisk_ae_eq_annulusPieces :
    closedBall (0 : ℂ) 1 =ᵐ[volume]
      (closedBall (0 : ℂ) (1 / 2) ∪
        (annulusPolarMap '' annulusSector 0 ∪ annulusPolarMap '' annulusSector (1 / 2)) : Set ℂ) := by
  have hcircle : ∀ᵐ z : ℂ ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    convert MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) 1 using 1
    congr 1
    ext z
    simp
  filter_upwards [hcircle, ae_complex_im_ne 0] with z hz₁ hzi
  apply propext
  constructor
  · intro hz
    change dist z 0 ≤ 1 at hz
    have hzn : ‖z‖ ≤ 1 := by simpa only [dist_zero_right] using hz
    by_cases hhalf : ‖z‖ ≤ 1 / 2
    · exact Or.inl (by simpa only [mem_closedBall, dist_zero_right] using hhalf)
    · exact Or.inr (mem_annulusSector_images_of_im_ne_zero
        ⟨lt_of_not_ge hhalf, lt_of_le_of_ne hzn hz₁⟩ hzi)
  · rintro (hz | hz | hz)
    · exact closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1) hz
    · change dist z 0 ≤ 1
      rw [dist_zero_right]
      exact (annulusSector_image_norm hz).2.le
    · change dist z 0 ≤ 1
      rw [dist_zero_right]
      exact (annulusSector_image_norm hz).2.le

theorem disjoint_halfDisk_annulusSector (a : ℝ) :
    Disjoint (closedBall (0 : ℂ) (1 / 2)) (annulusPolarMap '' annulusSector a) := by
  apply disjoint_left.mpr
  intro z hz hzi
  have hzn : ‖z‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hz
  exact (not_lt_of_ge hzn) (annulusSector_image_norm hzi).1

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/AnnulusDecomposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/CylinderArea.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry


def cylinderLift {Q : Type*} (H : ℝ × loopCircle → Q) (z : ℂ) : Q :=
  H (z.re, (z.im : loopCircle))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]


def cylinderArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (H : ℝ × loopCircle → M) : ℝ :=
  riemannianArea g (cylinderLift H) unitSquare

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem cylinderLift_riemannian_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {H : ℝ × loopCircle → M} {K : ℝ≥0}
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (K : ℝ≥0∞) * edist p q) :
    ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (cylinderLift H z) (cylinderLift H w) ≤ (C : ℝ≥0∞) * edist z w := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hH' : LipschitzWith K H := hH
  exact ⟨_, hH'.comp (Complex.reCLM.lipschitzWith.prodMk
    (loopCircle_projection_lipschitz.comp Complex.imCLM.lipschitzWith))⟩


theorem geodesicAnnulusArea_eq_cylinderArea
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : loopCircle → M) :
    geodesicAnnulusArea g γ₀ γ₁ = cylinderArea g (geodesicAnnulus g γ₀ γ₁) := rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/CylinderArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/RegionCongruence.lean ======
section




noncomputable section

open Manifold Set DifferentialGeometry MeasureTheory Filter Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



theorem riemannianArea_congr_on_open (g : SmoothRiemannianMetric I M)
    {u v : ℂ → M} {s : Set ℂ} (hs : IsOpen s) (huv : EqOn u v s) :
    riemannianArea g u s = riemannianArea g v s := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
  exact riemannianAreaDensity_congr g (huv.eventuallyEq_of_mem (hs.mem_nhds hz))


theorem riemannianArea_closedBall_eq_ball (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) (z : ℂ) (r : ℝ) :
    riemannianArea g u (closedBall z r) = riemannianArea g u (ball z r) := by
  unfold riemannianArea
  apply setIntegral_congr_set
  have hs : ∀ᵐ w : ℂ ∂volume, w ∉ sphere z r := by
    rw [ae_iff]
    convert MeasureTheory.Measure.addHaar_sphere volume z r using 1
    congr 1
    ext w
    simp
  filter_upwards [hs] with w hw
  exact propext (by
    change dist w z ≤ r ↔ dist w z < r
    exact ⟨fun h => lt_of_le_of_ne h hw, le_of_lt⟩)



theorem riemannianArea_congr_on_closedBall (g : SmoothRiemannianMetric I M)
    {u v : ℂ → M} {z : ℂ} {r : ℝ} (huv : EqOn u v (closedBall z r)) :
    riemannianArea g u (closedBall z r) = riemannianArea g v (closedBall z r) := by
  rw [riemannianArea_closedBall_eq_ball, riemannianArea_closedBall_eq_ball]
  exact riemannianArea_congr_on_open g isOpen_ball (huv.mono ball_subset_closedBall)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/RegionCongruence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/LocalReparametrization.lean ======
section









noncomputable section

open Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]




theorem riemannianArea_precomp_on (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {φ : ℂ → ℂ} {s : Set ℂ} {C K L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (hs : IsOpen s) (hφ : LipschitzOnWith K φ s)
    (hL : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ (L : ℝ≥0∞) * edist (φ x) (φ y)) :
    riemannianArea g (u ∘ φ) s = riemannianArea g u (φ '' s) := by
  have hinj : InjOn φ s := by
    intro x hx y hy heq
    apply edist_eq_zero.mp
    apply le_antisymm _ bot_le
    simpa only [heq, edist_self, mul_zero] using! hL x hx y hy
  let ψ := Function.invFunOn φ s
  have hi : ∀ x ∈ s, ψ (φ x) = x := hinj.leftInvOn_invFunOn
  have hψ : LipschitzOnWith L ψ (φ '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hi x hx, hi y hy]
    exact hL x hx y hy
  obtain ⟨Φ, hΦ, heΦ⟩ := hφ.extend_finite_dimension
  obtain ⟨Ψ, hΨ, heΨ⟩ := hψ.extend_finite_dimension
  have hi' (x : ℂ) (hx : x ∈ s) : Ψ (Φ x) = x := by
    rw [← heΦ hx, ← heΨ (mem_image_of_mem φ hx), hi x hx]
  calc
    _ = riemannianArea g (u ∘ Φ) s := riemannianArea_congr_on_open g hs
      (fun x hx => congrArg u (heΦ hx))
    _ = riemannianArea g u (Φ '' s) := riemannianArea_precomp g hu hΦ hΨ hs.measurableSet hi'
    _ = _ := by rw [heΦ.image_eq]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/LocalReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/AttachmentSectorArea.lean ======
section




noncomputable section

open Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]




theorem attachDiskAnnulus_sector_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : ℂ → M) (H : ℝ × loopCircle → M) {K : ℝ≥0}
    (hA : ∀ z w, riemannianEDistOf g (attachDiskAnnulus u H z) (attachDiskAnnulus u H w) ≤
      (K : ℝ≥0∞) * edist z w) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a + 1 / 2 ≤ 1) :
    riemannianArea g (attachDiskAnnulus u H) (annulusPolarMap '' annulusSector a) =
      riemannianArea g (cylinderLift H) (annulusSector a) := by
  obtain ⟨C, hC⟩ := exists_annulusPolarMap_lipschitz
  have hφ := hC.mono (annulusSector_subset_square ha₀ ha₁)
  have hL : ∀ z ∈ annulusSector a, ∀ w ∈ annulusSector a,
      edist z w ≤ (8 : ℝ≥0∞) * edist (annulusPolarMap z) (annulusPolarMap w) := by
    intro z hz w hw
    have h := annulusPolarMap_inverse_dist_le (Ioo_subset_Icc_self hz.1)
      (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hz.2) (Ioo_subset_Icc_self hw.2)
    simpa only [edist_dist, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h
  have hcv := riemannianArea_precomp_on g (L := 8) hA (isOpen_annulusSector a) hφ hL
  rw [← hcv]
  apply riemannianArea_congr_on_open g (isOpen_annulusSector a)
  intro z hz
  change attachDiskAnnulus u H (annulusPolarMap z) = H (z.re, (z.im : loopCircle))
  rw [attachDiskAnnulus, ite_eq_right (by
    rw [norm_annulusPolarMap (Ioo_subset_Icc_self hz.1)]
    linarith [hz.1.1]), polarAnnulusCoordinates_annulusPolarMap (Ioo_subset_Icc_self hz.1)]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/AttachmentSectorArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/AttachmentInnerArea.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]



theorem riemannianArea_half_disk_dilation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w) :
    riemannianArea g (fun z => u ((2 : ℝ) • z)) (closedBall (0 : ℂ) (1 / 2)) =
      riemannianArea g u (closedBall (0 : ℂ) 1) := by
  let φ : ℂ →L[ℝ] ℂ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  let ψ : ℂ →L[ℝ] ℂ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hinv (z : ℂ) : ψ (φ z) = z := by simp [φ, ψ]
  have himage : φ '' closedBall (0 : ℂ) (1 / 2) = closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      simp only [mem_closedBall, dist_zero_right] at hz ⊢
      change ‖(2 : ℝ) • z‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · intro z hz
      refine ⟨ψ z, ?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right] at hz ⊢
        change ‖(1 / 2 : ℝ) • z‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · simp [φ, ψ]
  have h := riemannianArea_precomp g (s := closedBall (0 : ℂ) (1 / 2)) hu
    φ.lipschitzWith ψ.lipschitzWith measurableSet_closedBall
    (fun z _ => hinv z)
  rw [himage] at h
  exact h


theorem attachDiskAnnulus_inner_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    (H : ℝ × loopCircle → M) :
    riemannianArea g (attachDiskAnnulus u H) (closedBall (0 : ℂ) (1 / 2)) =
      riemannianArea g u (closedBall (0 : ℂ) 1) := by
  calc
    _ = riemannianArea g (fun z => u ((2 : ℝ) • z)) (closedBall (0 : ℂ) (1 / 2)) :=
      riemannianArea_congr_on_closedBall g (fun z hz => attachDiskAnnulus_inner u H
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
    _ = _ := riemannianArea_half_disk_dilation g hu

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/AttachmentInnerArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/AttachmentArea.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Metric
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [PreconnectedSpace M] in
theorem attachDiskAnnulus_riemannian_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {H : ℝ × loopCircle → M} {Ku Kh : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (Ku : ℝ≥0∞) * edist z w)
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (Kh : ℝ≥0∞) * edist p q)
    (hglue : ∀ θ : loopCircle, u (AddCircle.toCircle θ : ℂ) = H (0, θ)) :
    ∃ K : ℝ≥0, ∀ z w,
      riemannianEDistOf g (attachDiskAnnulus u H z) (attachDiskAnnulus u H w) ≤
        (K : ℝ≥0∞) * edist z w := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have hu' : LipschitzWith Ku u := hu
  have hH' : LipschitzWith Kh H := hH
  exact ⟨_, attachDiskAnnulus_lipschitz hu' hH' hglue⟩




omit [PreconnectedSpace M] in
theorem attachDiskAnnulus_area (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℂ → M} {H : ℝ × loopCircle → M} {Ku Kh : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (Ku : ℝ≥0∞) * edist z w)
    (hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (Kh : ℝ≥0∞) * edist p q)
    (hglue : ∀ θ : loopCircle, u (AddCircle.toCircle θ : ℂ) = H (0, θ)) :
    riemannianArea g (attachDiskAnnulus u H) (closedBall (0 : ℂ) 1) =
      riemannianArea g u (closedBall (0 : ℂ) 1) + cylinderArea g H := by
  obtain ⟨Ka, hKa⟩ := attachDiskAnnulus_riemannian_lipschitz g hu hH hglue
  obtain ⟨Kl, hKl⟩ := cylinderLift_riemannian_lipschitz g hH
  let A := attachDiskAnnulus u H
  have hAi : IntegrableOn (riemannianAreaDensity g A) (closedBall (0 : ℂ) 1) := by
    let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
    exact integrableOn_riemannianAreaDensity_of_lipschitz g hKa _
  have hLi : IntegrableOn (riemannianAreaDensity g (cylinderLift H)) unitSquare := by
    let : IsFiniteMeasure (volume.restrict unitSquare) :=
      isFiniteMeasure_restrict.mpr isCompact_unitSquare.measure_lt_top.ne
    exact integrableOn_riemannianAreaDensity_of_lipschitz g hKl _
  have hsub (a : ℝ) : annulusPolarMap '' annulusSector a ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (annulusSector_image_norm hz).2.le
  have hA₀ := hAi.mono_set (hsub 0)
  have hA₁ := hAi.mono_set (hsub (1 / 2))
  have hAin := hAi.mono_set (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hL₀ := hLi.mono_set (annulusSector_subset_square (a := 0) le_rfl (by norm_num))
  have hL₁ := hLi.mono_set (annulusSector_subset_square (a := 1 / 2) (by norm_num) (by norm_num))
  have hcyl : cylinderArea g H =
      riemannianArea g (cylinderLift H) (annulusSector 0) +
        riemannianArea g (cylinderLift H) (annulusSector (1 / 2)) := by
    calc
      _ = riemannianArea g (cylinderLift H) (annulusSector 0 ∪ annulusSector (1 / 2)) :=
        setIntegral_congr_set unitSquare_ae_eq_sectors
      _ = _ := riemannianArea_union g _ hL₀ hL₁ disjoint_annulusSectors.aedisjoint
        (isOpen_annulusSector (1 / 2)).measurableSet
  calc
    _ = riemannianArea g A (closedBall (0 : ℂ) (1 / 2) ∪
        (annulusPolarMap '' annulusSector 0 ∪ annulusPolarMap '' annulusSector (1 / 2))) :=
      setIntegral_congr_set closedDisk_ae_eq_annulusPieces
    _ = riemannianArea g A (closedBall (0 : ℂ) (1 / 2)) +
        (riemannianArea g A (annulusPolarMap '' annulusSector 0) +
          riemannianArea g A (annulusPolarMap '' annulusSector (1 / 2))) := by
      rw [riemannianArea_union g A hAin (hA₀.union hA₁)
        ((disjoint_union_right.mpr ⟨disjoint_halfDisk_annulusSector 0,
          disjoint_halfDisk_annulusSector (1 / 2)⟩).aedisjoint)
        ((measurableSet_annulusSector_image 0).union (measurableSet_annulusSector_image (1 / 2))),
        riemannianArea_union g A hA₀ hA₁ disjoint_annulusSector_images.aedisjoint
          (measurableSet_annulusSector_image (1 / 2))]
    _ = _ := by
      rw [attachDiskAnnulus_inner_area g hu H,
        attachDiskAnnulus_sector_area g u H hKa (a := 0) le_rfl (by norm_num),
        attachDiskAnnulus_sector_area g u H hKa (a := 1 / 2) (by norm_num) (by norm_num),
        ← hcyl]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/AttachmentArea.lean ======
