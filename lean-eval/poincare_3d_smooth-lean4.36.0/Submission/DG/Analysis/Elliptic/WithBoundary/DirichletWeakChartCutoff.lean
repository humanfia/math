-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Chart/CutoffPullbackLp.lean, DifferentialGeometry/Analysis/Integration/Lp/Curry.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivativeLift.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartCutoff.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Basic
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakChartPullback
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Submission.DG.Analysis.Integration.Lp.Product
import Submission.DG.Analysis.Integration.Lp.Lifting
import Submission.DG.Analysis.Sobolev.Euclidean.SliceWkp
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletSeparability
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuant

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/CutoffPullbackLp.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal ContDiff Manifold

namespace DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Integral.Measure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

omit [FiniteDimensional ℝ E] in
private theorem cutoff_ae_eq_of_restrict
    {Ω : Set EuStd} (hΩ : MeasurableSet Ω) {η f g : EuStd → ℝ}
    (hηs : tsupport η ⊆ Ω) (hfg : f =ᵐ[volume.restrict Ω] g) :
    (fun z => η z * f z) =ᵐ[volume] fun z => η z * g z := by
  have hae := (ae_restrict_iff' hΩ).mp hfg
  filter_upwards [hae] with z hz
  by_cases hzs : z ∈ tsupport η
  · rw [hz (hηs hzs)]
  · rw [image_eq_zero_of_notMem_tsupport hzs, zero_mul, zero_mul]

theorem exists_continuousLinearMap_chartPullback_mul
    (q : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ chartTargetEuclid (I := I) α)
    {η : EuStd → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    ∃ L : Lp ℝ 2 (volume.restrict Ω) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) q),
      ∀ f, (L f : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I) (M := M) q]
        chartPullback I α (fun z => η z * f z) := by
  obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hη
  obtain ⟨D, hD, hbound⟩ := exists_eLpNorm_chartPullback_le q α hΩc hΩs
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
  have hηf (f : Lp ℝ 2 (volume.restrict Ω)) : MemLp (fun z => η z * f z) 2 volume := by
    change eLpNorm (η * (f : EuStd → ℝ)) 2 volume < ⊤
    rw [← eLpNorm_restrict_eq_of_support_subset
      (hη.measurable.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
      ((subset_tsupport _).trans ((tsupport_mul_subset_left (f := η) (g := f)).trans hηs))]
    exact ((Lp.memLp f).of_le_mul (c := C)
      (hη.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right (hC z) (norm_nonneg (f z))))
  have hpb (f : Lp ℝ 2 (volume.restrict Ω)) :
      MemLp (chartPullback I α (fun z => η z * f z)) 2
        (riemannianVolumeMeasure (I := I) (M := M) q) := by
    exact (hbound _ (hη.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := η) (g := f)).trans (hηs.trans subset_closure))).trans_lt
      (ENNReal.mul_lt_top (by simp) (hηf f))
  let F : Lp ℝ 2 (volume.restrict Ω) →
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) q) :=
    fun f => (hpb f).toLp _
  have hF (f : Lp ℝ 2 (volume.restrict Ω)) : (F f : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) q]
      chartPullback I α (fun z => η z * f z) := (hpb f).coeFn_toLp
  let L : Lp ℝ 2 (volume.restrict Ω) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) q) :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        have hadd := chartPullback_ae_eq_of_ae_eq q α
          (cutoff_ae_eq_of_restrict hΩ hηs (Lp.coeFn_add f g))
        filter_upwards [hF (f+g), hF f, hF g, Lp.coeFn_add (F f) (F g), hadd]
          with x hfg hf hg hcoe hsum
        rw [hfg, hcoe, Pi.add_apply, hf, hg, hsum]
        simp only [Pi.add_apply]
        rw [show (fun z => η z * (f z + g z)) =
          (fun z => η z * f z + η z * g z) by funext z; ring, chartPullback_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hsmul := chartPullback_ae_eq_of_ae_eq q α
          (cutoff_ae_eq_of_restrict hΩ hηs (Lp.coeFn_smul c f))
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f), hsmul]
          with x hcf hf hcoe hmul
        change (F (c • f) : M → ℝ) x = (c • F f : Lp ℝ 2 _) x
        rw [hcf, hcoe, Pi.smul_apply, hf, hmul]
        change chartPullback I α (fun z => η z * (c * f z)) x =
          c * chartPullback I α (fun z => η z * f z) x
        rw [show (fun z => η z * (c * f z)) =
          (fun z => c * (η z * f z)) by funext z; ring, chartPullback_const_smul] }
  have hn (f : Lp ℝ 2 (volume.restrict Ω)) : ‖L f‖ ≤ D * max C 0 * ‖f‖ := by
    have hb := hbound _ (hη.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := η) (g := f)).trans (hηs.trans subset_closure))
    have hcut : eLpNorm (fun z => η z * f z) 2 volume ≤
        ENNReal.ofReal (max C 0) * eLpNorm f 2 (volume.restrict Ω) := by
      change eLpNorm (η * (f : EuStd → ℝ)) 2 volume ≤ _
      rw [← eLpNorm_restrict_eq_of_support_subset
        (hη.measurable.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
        ((subset_tsupport _).trans ((tsupport_mul_subset_left (f := η) (g := f)).trans hηs))]
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hη.measurable.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
      filter_upwards [] with z
      change ‖η z * f z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC z).trans (le_max_left _ _)) (norm_nonneg _)
    have hb' := hb.trans (mul_le_mul' le_rfl hcut)
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (Lp.memLp f).ne)) hb'
    change ‖(hpb f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
      ENNReal.toReal_ofReal (le_max_right C 0), Lp.norm_def, mul_assoc, Pi.mul_def] using hreal
  exact ⟨L.mkContinuous (D * max C 0) hn, hF⟩

end DifferentialGeometry.Analysis.Sobolev.Chart
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/CutoffPullbackLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/Curry.lean ======
section


noncomputable section
open Filter Set
open scoped ENNReal Topology
namespace MeasureTheory
variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] {μ : Measure A} {ν : Measure B} [SFinite ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
private def slice (f : Lp E p (μ.prod ν)) (a : A) : Lp E p ν :=
  if h : MemLp (fun b => f (a, b)) p ν then h.toLp (fun b => f (a, b)) else 0

private theorem measurable_of_edist
    {X Y : Type*} [MeasurableSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {f : X → Y} (hf : ∀ y, Measurable (fun x => edist (f x) y)) : Measurable f := by
  let S : Set (Set Y) := {s | ∃ y r, s = Metric.eball y r}
  have hS : TopologicalSpace.IsTopologicalBasis S := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨y, r, rfl⟩
      exact Metric.isOpen_eball
    · intro y s hy hs
      obtain ⟨r, hr, hrs⟩ := EMetric.isOpen_iff.mp hs y hy
      exact ⟨Metric.eball y r, ⟨y, r, rfl⟩, Metric.mem_eball_self hr, hrs⟩
  rw [‹BorelSpace Y›.measurable_eq, hS.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨y, r, rfl⟩
  exact measurableSet_lt (hf y) measurable_const

private theorem measurable_eLpNorm_slice (hp : p ≠ ⊤) {F : A × B → E}
    (hF : StronglyMeasurable F) :
    Measurable (fun a => eLpNorm (fun b => F (a, b)) p ν) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hslice (a : A) : AEStronglyMeasurable (fun b => F (a, b)) ν :=
    (hF.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hslice _)]
  exact (hF.enorm.pow_const p.toReal).lintegral_prod_right'.pow_const _

private theorem measurableSet_memLp_slice (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν)) :
    MeasurableSet {a | MemLp (fun b => f (a, b)) p ν} := by
  change MeasurableSet {a | eLpNorm (fun b => f (a, b)) p ν < ⊤}
  exact measurableSet_lt (measurable_eLpNorm_slice hp (Lp.stronglyMeasurable f)) measurable_const

omit [SFinite ν] [Fact (1 ≤ p)] in
open Classical in
private theorem edist_slice (f : Lp E p (μ.prod ν)) (g : Lp E p ν) (a : A) :
    edist (slice f a) g =
      if MemLp (fun b => f (a, b)) p ν then eLpNorm (fun b => f (a, b) - g b) p ν
      else edist (0 : Lp E p ν) g := by
  classical
  by_cases ha : MemLp (fun b => f (a, b)) p ν
  · simp only [slice, dite_eq_left ha, ite_eq_left ha]
    have hg : (Lp.memLp g).toLp (fun b => g b) = g := Lp.toLp_coeFn g (Lp.memLp g)
    conv_lhs => rhs; rw [← hg]
    exact Lp.edist_toLp_toLp _ _ ha (Lp.memLp g)
  · simp only [slice, dite_eq_right ha, ite_eq_right ha]

private theorem measurable_slice (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν))
    [MeasurableSpace (Lp E p ν)] [BorelSpace (Lp E p ν)]
    [_root_.SecondCountableTopology (Lp E p ν)] : Measurable (slice f) := by
  classical
  apply measurable_of_edist
  intro g
  have hd : Measurable (fun a => eLpNorm (fun b => f (a, b) - g b) p ν) :=
    measurable_eLpNorm_slice (E := E) (F := fun z => f z - g z.2) hp
      ((Lp.stronglyMeasurable f).sub
        ((Lp.stronglyMeasurable g).comp_measurable measurable_snd))
  have heq : (fun a => edist (slice f a) g) = fun a =>
      if MemLp (fun b => f (a, b)) p ν then eLpNorm (fun b => f (a, b) - g b) p ν
      else edist (0 : Lp E p ν) g := by
    funext a
    exact edist_slice f g a
  rw [heq]
  exact Measurable.ite (measurableSet_memLp_slice hp f) hd measurable_const

omit [Fact (1 ≤ p)] in
private theorem slice_coeFn (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν)) :
    ∀ᵐ a ∂μ, (slice f a : B → E) =ᵐ[ν] fun b => f (a, b) := by
  filter_upwards [(Lp.memLp f).prodMk_left hp] with a ha
  simpa only [slice, dite_eq_left ha] using ha.coeFn_toLp

private theorem memLp_slice (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν))
    (hf : AEStronglyMeasurable (slice f) μ) : MemLp (slice f) p μ := by
  rw [memLp_iff]
  have heq : (fun a => ‖slice f a‖ₑ) =ᵐ[μ] fun a => eLpNorm (fun b => f (a, b)) p ν := by
    filter_upwards [(Lp.memLp f).prodMk_left hp] with a ha
    simp only [slice, dite_eq_left ha, Lp.enorm_toLp]
  rw [← eLpNorm_enorm (slice f) hf]
  rw [eLpNorm_congr_ae heq, eLpNorm_eLpNorm hp (Lp.stronglyMeasurable f).aestronglyMeasurable]
  exact Lp.memLp f

private theorem norm_curry (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν))
    (hf : MemLp (slice f) p μ) : ‖hf.toLp (slice f)‖ = ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  have heq : (fun a => ‖slice f a‖ₑ) =ᵐ[μ] fun a => eLpNorm (fun b => f (a, b)) p ν := by
    filter_upwards [(Lp.memLp f).prodMk_left hp] with a ha
    simp only [slice, dite_eq_left ha, Lp.enorm_toLp]
  rw [← eLpNorm_enorm (slice f) hf.aestronglyMeasurable, eLpNorm_congr_ae heq,
    eLpNorm_eLpNorm hp (Lp.stronglyMeasurable f).aestronglyMeasurable]

variable [_root_.SecondCountableTopology (Lp E p ν)]

theorem Lp.exists_curry (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν)) :
    ∃ g : Lp (Lp E p ν) p μ,
      (∀ᵐ a ∂μ, (g a : B → E) =ᵐ[ν] fun b => f (a, b)) ∧ ‖g‖ = ‖f‖ := by
  let : MeasurableSpace (Lp E p ν) := borel (Lp E p ν)
  let : BorelSpace (Lp E p ν) := ⟨rfl⟩
  have hmem := memLp_slice hp f (measurable_slice hp f).stronglyMeasurable.aestronglyMeasurable
  refine ⟨hmem.toLp (slice f), ?_, norm_curry hp f hmem⟩
  filter_upwards [hmem.coeFn_toLp, slice_coeFn hp f] with a ha hs
  rw [ha]
  exact hs

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]

theorem Lp.uncurry_surjective (hp : p ≠ ⊤) :
    Function.Surjective (Lp.uncurry (E := E) (μ := μ) (ν := ν) 𝕜 hp) := by
  intro f
  obtain ⟨g, hg, _⟩ := Lp.exists_curry hp f
  refine ⟨g, Lp.ext_curry ?_⟩
  filter_upwards [Lp.uncurry_coeFn (𝕜 := 𝕜) hp g, hg] with a ha hb
  exact ha.trans hb

variable (𝕜) in
def Lp.curry (hp : p ≠ ⊤) : Lp E p (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp E p ν) p μ :=
  (LinearIsometryEquiv.ofSurjective (Lp.uncurry 𝕜 hp) (Lp.uncurry_surjective hp)).symm

@[simp]
theorem Lp.uncurry_curry (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν)) :
    Lp.uncurry 𝕜 hp (Lp.curry 𝕜 hp f) = f :=
  (LinearIsometryEquiv.ofSurjective (Lp.uncurry 𝕜 hp)
    (Lp.uncurry_surjective hp)).apply_symm_apply f

@[simp]
theorem Lp.curry_uncurry (hp : p ≠ ⊤) (f : Lp (Lp E p ν) p μ) :
    Lp.curry 𝕜 hp (Lp.uncurry 𝕜 hp f) = f :=
  (LinearIsometryEquiv.ofSurjective (Lp.uncurry 𝕜 hp)
    (Lp.uncurry_surjective hp)).symm_apply_apply f

theorem Lp.curry_coeFn (hp : p ≠ ⊤) (f : Lp E p (μ.prod ν)) :
    ∀ᵐ a ∂μ, (Lp.curry 𝕜 hp f a : B → E) =ᵐ[ν] fun b => f (a, b) := by
  have h := Lp.uncurry_coeFn (𝕜 := 𝕜) hp (Lp.curry 𝕜 hp f)
  rw [Lp.uncurry_curry] at h
  exact h.mono fun _ ha => ha.symm

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/Curry.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivativeLift.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem exists_lp_lift_of_weak_partials
    {Z E F : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Z} {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {j : E → F} (hj : Continuous j) (hinj : Function.Injective j)
    (L : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] F) (A : ℝ)
    (hlift : ∀ f : Lp ℝ 2 (volume.restrict Ω), MemWkp 1 2 f Ω →
      ∃ e : E, j e = L f ∧ ‖e‖ ≤ A * (iteratedWeakSobolevNorm 1 2 f Ω).toReal)
    (P : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 μ)
    (W : Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hweak : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => W i (t,z)) (P t : EuclideanSpace ℝ (Fin d) → ℝ) Ω) :
    ∃ v : Lp E 2 μ, (fun t => j (v t)) =ᵐ[μ] fun t => L (P t) := by
  obtain ⟨hP, hnorm⟩ := ae_memWkp_one_and_memLp_wkpNorm_of_lp_weak_partials hΩ P W hweak
  have hb : MemLp (fun t => A * (iteratedWeakSobolevNorm 1 2 (P t) Ω).toReal) 2 μ :=
    hnorm.const_mul A
  have hex : ∀ᵐ t ∂μ, ∃ e : E, j e = L (P t) ∧
      ‖e‖ ≤ A * (iteratedWeakSobolevNorm 1 2 (P t) Ω).toReal := by
    filter_upwards [hP] with t ht
    exact hlift (P t) ht
  obtain ⟨v, hv, _⟩ := MeasureTheory.exists_lp_lift_of_ae_exists_norm_le hj hinj
    (L.continuous.comp_aestronglyMeasurable (Lp.memLp P).aestronglyMeasurable) hb hex
  exact ⟨v, hv⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivativeLift.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartCutoff.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

omit [NeZero n] [CompactSpace M] [T2Space M] [IsManifold I_hs ∞ M] in
private theorem exists_wkpNorm_cutoff_bound
    {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : EuStd → ℝ}, MemWkp 1 2 f Ω →
      MemWkp 1 2 (fun z => η z * f z) Ω ∧
      (iteratedWeakSobolevNorm 1 2 (fun z => η z * f z) Ω).toReal ≤
        K * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  obtain ⟨C₀, hC₀⟩ := hΩc.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hΩc.exists_bound_of_continuousOn
    (hη.continuous_fderiv (by simp)).continuousOn
  let C := max (max C₀ C₁) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hηb : ∀ j ≤ 1, ∀ z ∈ Ω, ‖iteratedFDeriv ℝ j η z‖ ≤ C := by
    intro j hj z hz
    have hc0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hc1 : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]
      exact (hC₀ z (subset_closure hz)).trans hc0
    · rw [norm_iteratedFDeriv_one]
      exact (hC₁ z (subset_closure hz)).trans hc1
  obtain ⟨K, hK, hmul⟩ := wkpNorm_smul_smooth_bounded_le_one 1 le_rfl
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hΩ hη hC hηb
  refine ⟨K, hK, ?_⟩
  intro f hf
  refine ⟨MemWkp.smul_smooth_bounded 1 (by norm_num) hΩ hη hηb hf, ?_⟩
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (wkpNorm_lt_top_of_memWkp hf).ne) (hmul hf)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] using hr

theorem exists_norm_h1ComplDirichlet_chartPullback_mul_le_wkpNorm
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : EuStd → ℝ}, MemWkp 1 2 f Ω →
      ∃ e : H1ComplDirichlet q,
        (H1ComplDirichletToLp q e : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I_hs) (M := M) q]
          chartPullback I_hs α (fun z => η z * f z) ∧
        ‖e‖ ≤ A * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  obtain ⟨K, hK, hmul⟩ := exists_wkpNorm_cutoff_bound hΩ hΩc hη
  obtain ⟨B, hB, hpb⟩ := exists_h1ComplDirichlet_chartPullback (n := n) (M := M) q α hΩ hΩc hΩs
  refine ⟨B*K, mul_nonneg hB hK.le, ?_⟩
  intro f hf
  have hs : tsupport (fun z => η z * f z) ⊆ Ω :=
    (tsupport_mul_subset_left (f := η) (g := f)).trans hηs
  obtain ⟨e, he, hne⟩ := hpb (fun z => η z * f z) (hmul hf).1 hs
  have hh := mul_le_mul_of_nonneg_left (hmul hf).2 hB
  exact ⟨e, he, hne.trans (by simpa only [mul_assoc] using hh)⟩


theorem exists_norm_h1ComplDirichlet_lift_chartPullback_mul
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω)
    (L : Lp ℝ 2 (volume.restrict Ω) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (hL : ∀ f, (L f : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α (fun z => η z * f z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Lp ℝ 2 (volume.restrict Ω), MemWkp 1 2 f Ω →
      ∃ e : H1ComplDirichlet q, H1ComplDirichletToLp q e = L f ∧
        ‖e‖ ≤ A * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  obtain ⟨A, hA, hpb⟩ := exists_norm_h1ComplDirichlet_chartPullback_mul_le_wkpNorm q α hΩ hΩc hΩs hη hηs
  refine ⟨A, hA, ?_⟩
  intro f hf
  obtain ⟨e, he, hne⟩ := hpb hf
  exact ⟨e, Lp.ext (he.trans (hL f).symm), hne⟩

private theorem exists_chartPullback_mul_lift
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) :
    ∃ L : Lp ℝ 2 (volume.restrict Ω) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q),
      (∀ f, (L f : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * f z)) ∧
      ∃ A : ℝ, ∀ f : Lp ℝ 2 (volume.restrict Ω), MemWkp 1 2 f Ω →
        ∃ e : H1ComplDirichlet q, H1ComplDirichletToLp q e = L f ∧
          ‖e‖ ≤ A * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_chartPullback_mul q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) hη.continuous hηc hηs
  obtain ⟨A, _, hA⟩ := exists_norm_h1ComplDirichlet_lift_chartPullback_mul q α hΩ hΩc hΩs hη hηs L hL
  exact ⟨L, hL, A, hA⟩

theorem exists_lp_h1ComplDirichlet_chartPullback_mul_of_weak_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω)
    (P : Lp (Lp ℝ 2 (volume.restrict Ω)) 2 μ)
    (W : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hweak : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i (fun z => W i (t, z))
      (P t : EuStd → ℝ) Ω) :
    ∃ v : Lp (H1ComplDirichlet q) 2 μ, ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * P t z) := by
  obtain ⟨L, hL, A, hA⟩ := exists_chartPullback_mul_lift q α hΩ hΩc hΩs hη hηc hηs
  obtain ⟨v, hv⟩ := exists_lp_lift_of_weak_partials hΩ (H1ComplDirichletToLp q).continuous
    (H1ComplDirichletToLp_injective q) L A hA P W hweak
  refine ⟨v, ?_⟩
  filter_upwards [hv] with t ht
  have he : (H1ComplDirichletToLp q (v t) : M → ℝ) = (L (P t) : M → ℝ) :=
    congrArg (fun f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q) => (f : M → ℝ)) ht
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x => congrFun he x) (hL (P t))

theorem exists_lp_h1ComplDirichlet_chartPullback_mul_of_joint_weak_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω)
    (H : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hweak : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun z => K k (t, z)) (fun z => H (t, z)) Ω) :
    ∃ v : Lp (H1ComplDirichlet q) 2 μ, ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * H (t, z)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) := Lp.SecondCountableTopology
  obtain ⟨P, hP, _⟩ := Lp.exists_curry (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) H
  have hw : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun z => K k (t, z)) (P t : EuStd → ℝ) Ω := by
    intro k
    filter_upwards [hweak k, hP] with t ht hp
    exact hasWeakPartialDeriv_congr_ae hΩ k hp.symm ht
  obtain ⟨v, hv⟩ := exists_lp_h1ComplDirichlet_chartPullback_mul_of_weak_partials
    q α hΩ hΩc hΩs hη hηc hηs P K hw
  refine ⟨v, ?_⟩
  filter_upwards [hv, hP] with t ht hp
  have hall := (ae_restrict_iff' hΩ.measurableSet).mp hp
  apply ht.trans
  apply chartPullback_ae_eq_of_ae_eq q α
  filter_upwards [hall] with z hz
  by_cases hz' : z ∈ tsupport η
  · exact congrArg (fun r => η z * r) (hz (hηs hz'))
  · simp only [image_eq_zero_of_notMem_tsupport hz', zero_mul]

theorem ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : Z → H1ComplDirichlet q) {H K : Z × EuStd → ℝ} {η : EuStd → ℝ}
    (hv : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * H (t, z)))
    (hH : MemLp H 2 (μ.prod (volume.restrict Ω)))
    (hK : MemLp K 2 (μ.prod (volume.restrict Ω)))
    (j : Fin (Module.finrank ℝ EuN))
    (hweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun z => K (t, z)) (fun z => H (t, z)) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ∀ᵐ t ∂μ,
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t) : EuStd → ℝ) =ᵐ[volume.restrict Ω]
        fun z => η z * K (t, z) + fderiv ℝ η z (EuclideanSpace.single j 1) * H (t, z) := by
  filter_upwards [hv, hweak, hH.prodMk_left (by norm_num), hK.prodMk_left (by norm_num)]
    with t hvt hwt hHt hKt
  have hHt' := hHt.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hKt' := hKt.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdη : Continuous (fun z => fderiv ℝ η z (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  exact dirichletLocalWeakPartialLp_eq_ae_of_coeFn_eq_chartPullback
    q α hΩ hΩc hΩs (v t) hvt j
    ((LocallyIntegrable.continuous_mul hη.continuous hKt').add
      (LocallyIntegrable.continuous_mul hdη hHt'))
    (hwt.mul_smooth hΩ hη hHt' hKt')

theorem ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul_localWeakPartial
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hsub : Ω₀ ⊆ Ω) (u v : Z → H1ComplDirichlet q)
    (k j : Fin (Module.finrank ℝ EuN))
    (H : Lp ℝ 2 (μ.prod (volume.restrict Ω₀))) {η : EuStd → ℝ}
    (hv : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α
          (fun z => η z * dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k (u t) z))
    (hweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H (t, z))
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t)) Ω₀)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    ∀ᵐ t ∂μ,
      (dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s j (v t) : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
        (fun z => η z * H (t, z) + fderiv ℝ η z (EuclideanSpace.single j 1) *
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t) z) := by
  filter_upwards [hv, hweak, (Lp.memLp H).prodMk_left (by norm_num)] with t hvt hwt hHt
  exact dirichletLocalWeakPartialLp_eq_ae_of_chartPullback_mul_localWeakPartial q α
    hΩ hΩc hΩs hΩ₀ hΩ₀c hΩ₀s hsub (u t) (v t) k j hvt hHt hwt hη hηc

theorem ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul_eq_one
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    (v : Z → H1ComplDirichlet q) (F : Z → EuStd → ℝ)
    (j : Fin (Module.finrank ℝ EuN))
    (H : Z → EuStd → ℝ)
    {η : EuStd → ℝ} (hηone : ∀ z ∈ Ω₀, η z = 1)
    (hv : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun z => η z * F t z))
    (hH : ∀ᵐ t ∂μ, LocallyIntegrable (H t) (volume.restrict Ω₀))
    (hweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (H t) (F t) Ω₀) :
    ∀ᵐ t ∂μ,
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t) : EuStd → ℝ)
        =ᵐ[volume.restrict Ω₀] H t := by
  filter_upwards [hv, hweak, hH] with t hvt hwt hHt
  have hc := ae_chartInverse_eq_of_chartPullback q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) hvt
  have heq : (fun z => H1ComplDirichletToLp q (v t)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)))
      =ᵐ[volume.restrict Ω₀] F t := by
    filter_upwards [hc.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem hΩ₀.measurableSet] with z hz hzm
    simpa only [hηone z hzm, one_mul] using hz
  have hd := hasWeakPartialDeriv_congr_ae hΩ₀ j heq
    (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
      (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t)))
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀ hd hwt
    (((Lp.memLp _).mono_measure (Measure.restrict_mono hsub le_rfl)).locallyIntegrable (by norm_num))
    hHt


theorem ae_cutoff_gradient_flux_eq
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hsub : Ω₀ ⊆ Ω) (u v : Z → H1ComplDirichlet q)
    (k : Fin (Module.finrank ℝ EuN))
    (H : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω₀)))
    (A : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Z × EuStd → ℝ)
    (r : Z × EuStd → ℝ) {η : EuStd → ℝ}
    (hv : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α
          (fun z => η z * dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k (u t) z))
    (hweak : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i (fun z => H i (t, z))
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t)) Ω₀)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    ∀ j, ∀ᵐ t ∂μ, ∀ᵐ z ∂volume.restrict Ω₀,
      (∑ i, (η z / r (t, z)) * A i j (t, z) * H i (t, z)) =
        (∑ i, (A i j (t, z) / r (t, z)) *
          dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s i (v t) z) -
        ∑ i, (A i j (t, z) / r (t, z)) * fderiv ℝ η z (EuclideanSpace.single i 1) *
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t) z := by
  classical
  intro j
  have hpartial (i) := ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul_localWeakPartial
    q α hΩ hΩc hΩs hΩ₀ hΩ₀c hΩ₀s hsub u v k i (H i) hv (hweak i) hη hηc
  filter_upwards [ae_all_iff.mpr hpartial] with t ht
  filter_upwards [ae_all_iff.mpr ht] with z hz
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  simp only [div_eq_mul_inv]
  ring

theorem memWkp_succ_chartInverse_of_cutoff_localWeakPartial
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω' : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω)
    (u : H1ComplDirichlet q) (v : Fin (Module.finrank ℝ EuN) → M → ℝ)
    {η : EuStd → ℝ} (hηone : ∀ z ∈ Ω', η z = 1)
    (hv : ∀ i, v i =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α (fun z => η z * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u z))
    {m : ℕ} (hm : ∀ i, MemWkp m 2 (fun z => v i
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω') :
    MemWkp (m + 1) 2 (fun z => H1ComplDirichletToLp q u
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω' := by
  let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
  let g := fun i => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u
  have hg (i) : MemWkp m 2 (g i) Ω' := by
    have heq := ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (hv i)
    have heq' := heq.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hval : (fun z => v i (x z)) =ᵐ[volume.restrict Ω'] g i := by
      filter_upwards [heq', ae_restrict_mem hΩ'.measurableSet] with z hz hzm
      rw [hz]
      have ht : (toEuclidean (E := EuN)).symm z ∈ (extChartAt I_hs α).target := by
        obtain ⟨y, hy, he⟩ := hΩs (subset_closure (hsub hzm))
        rw [← he, ContinuousLinearEquiv.symm_apply_apply]
        exact interior_subset hy
      have hx : x z ∈ (chartAt (EuclideanHalfSpace n) α).source := by
        simpa only [x, extChartAt_source] using (extChartAt I_hs α).map_target ht
      rw [chartPullback_apply_of_mem α _ hx, (extChartAt I_hs α).right_inv ht,
        ContinuousLinearEquiv.apply_symm_apply, hηone z hzm, one_mul]
    exact (MemWkp_congr_ae (by norm_num) hΩ' hval).mp (hm i)
  apply memWkp_succ_of_hasWeakPartialDeriv (by norm_num) hΩ'
    ((memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u).memLp.mono_measure
      (Measure.restrict_mono hsub le_rfl)) hg
  intro i
  exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ' hsub
    (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i u)


end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartCutoff.lean ======
