-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/DivergenceTheorem/HalfSpace.lean, DifferentialGeometry/Analysis/Integration/Integral/HalfPlaneLaplacian.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Reflection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Submission.DG.Analysis.Integration.Integral.Laplacian
import Submission.DG.Analysis.Calculus.Cutoff.Profile
import Submission.DG.Analysis.InnerProductSpace.Laplacian
import Submission.DG.Analysis.Elliptic.ComplexPlane.LaplacianRegularity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Holder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/HalfSpace.lean ======
section


set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]
variable {mu : Measure E} [SFinite mu]

omit [BorelSpace E] in
theorem integral_fderiv_normal_half_space_of_integrable
    {u : E × Real → F} {a : Real}
    (hc : ContinuousOn u (univ ×ˢ Ici a))
    (hd : DifferentiableOn Real u (univ ×ˢ Ioi a))
    (hi : Integrable (fun p => fderiv Real u p (0, 1))
      (mu.prod (volume.restrict (Ioi a))))
    (hzero : ∀ᵐ x ∂mu, Tendsto (fun t : Real => u (x, t)) atTop (𝓝 0)) :
    ∫ p, fderiv Real u p (0, 1) ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, u (x, a) ∂mu := by
  rw [integral_prod _ hi, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, hzero] with x hx hxzero
  have hc' : ContinuousWithinAt (fun t : Real => u (x, t)) (Ici a) a := by
    refine (hc (x, a) ⟨mem_univ _, self_mem_Ici⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt ?_
    intro t ht
    exact ⟨mem_univ _, ht⟩
  have hd' (t : Real) (ht : t ∈ Ioi a) :
      HasDerivAt (fun s : Real => u (x, s)) (fderiv Real u (x, t) (0, 1)) t := by
    have hdiff : DifferentiableAt Real u (x, t) :=
      (hd (x, t) ⟨mem_univ _, ht⟩).differentiableAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ht⟩)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto hc' hd' hx hxzero

omit [SFinite mu] [CompleteSpace F] [NormedSpace Real E] [NormedSpace Real F] in
private theorem integrableOn_of_continuousOn_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu] {f : E → F} {s : Set E}
    (hf : ContinuousOn f s) (hcs : HasCompactSupport f) (hs : IsClosed s) :
    IntegrableOn f s mu := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
  rw [IntegrableOn, Measure.restrict_restrict (isClosed_tsupport _).measurableSet]
  exact (hf.mono inter_subset_right).integrableOn_compact (hcs.inter_right hs)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
private theorem hasCompactSupport_fderivWithin
    {u : E → F} (hcs : HasCompactSupport u) (s : Set E) :
    HasCompactSupport (fderivWithin Real u s) := by
  apply hcs.mono'
  intro x hx
  by_contra hnot
  have hz := (notMem_tsupport_iff_eventuallyEq.mp hnot).fderivWithin_eq_of_nhds
    (𝕜 := Real) (s := s)
  exact hx (by simpa using hz)

omit [CompleteSpace F] in
private theorem integrable_fderivWithin_half_space_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu] {u : E × Real → F} {a : Real}
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a)) (hcs : HasCompactSupport u) :
    Integrable (fderivWithin Real u (univ ×ˢ Ici a))
      (mu.prod (volume.restrict (Ioi a))) := by
  have hcont := hu.continuousOn_fderivWithin
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a)) le_rfl
  have h := integrableOn_of_continuousOn_of_hasCompactSupport
    (mu := mu.prod volume) hcont (hasCompactSupport_fderivWithin hcs _)
      (isClosed_univ.prod isClosed_Ici)
  have h' := h.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using h'

omit [SFinite mu] [BorelSpace E] [CompleteSpace F] in
private theorem fderivWithin_half_space_eq_fderiv_ae {u : E × Real → F} (a : Real) :
    ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))),
      fderivWithin Real u (univ ×ˢ Ici a) p = fderiv Real u p := by
  have hmem : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))), p.2 ∈ Ioi a := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
    filter_upwards with x
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hmem] with p hp
  apply fderivWithin_of_mem_nhds
  exact mem_of_superset ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hp⟩)
    (prod_mono Subset.rfl Ioi_subset_Ici_self)

theorem integral_fderivWithin_normal_half_space_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu] {u : E × Real → F} {a : Real}
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a)) (hcs : HasCompactSupport u) :
    ∫ p, fderivWithin Real u (univ ×ˢ Ici a) p (0, 1)
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, u (x, a) ∂mu := by
  let s : Set (E × Real) := univ ×ˢ Ici a
  have hint : Integrable (fun p => fderivWithin Real u s p (0, 1))
      (mu.prod (volume.restrict (Ioi a))) :=
    (integrable_fderivWithin_half_space_of_hasCompactSupport hu hcs).apply_continuousLinearMap _
  have heq : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))),
      fderivWithin Real u s p = fderiv Real u p := fderivWithin_half_space_eq_fderiv_ae a
  calc
    _ = ∫ p, fderiv Real u p (0, 1) ∂(mu.prod (volume.restrict (Ioi a))) :=
      integral_congr_ae (heq.mono fun p hp => congrArg (fun L => L (0, 1)) hp)
    _ = _ := by
      apply integral_fderiv_normal_half_space_of_integrable hu.continuousOn
        ((hu.differentiableOn one_ne_zero).mono (prod_mono Subset.rfl Ioi_subset_Ici_self))
        (hint.congr (heq.mono fun p hp => congrArg (fun L => L (0, 1)) hp))
      filter_upwards with x
      have hiso : Isometry (fun t : Real => (x, t)) := by
        apply Isometry.of_dist_eq
        intro t r
        simp
      have hslice := hcs.comp_isClosedEmbedding hiso.isClosedEmbedding
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hslice
      exact (hslice.filter_mono atTop_le_cocompact).tendsto

theorem integral_smul_fderivWithin_normal_add_fderivWithin_smul_half_space_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu]
    {phi : E × Real → Real} {u : E × Real → F} {a : Real}
    (hphi : ContDiffOn Real 1 phi (univ ×ˢ Ici a))
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a))
    (hcs : HasCompactSupport (fun p => phi p • u p)) :
    ∫ p, phi p • fderivWithin Real u (univ ×ˢ Ici a) p (0, 1) +
        fderivWithin Real phi (univ ×ˢ Ici a) p (0, 1) • u p
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, phi (x, a) • u (x, a) ∂mu := by
  have h := integral_fderivWithin_normal_half_space_of_hasCompactSupport
    (mu := mu) (hphi.smul hu) hcs
  convert h using 1
  · apply integral_congr_ae
    have hmem : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))), p.2 ∈ Ioi a := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      filter_upwards with x
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmem] with p hp
    have hps : p ∈ univ ×ˢ Ici a := ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp hp).le⟩
    rw [fderivWithin_smul (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a) p hps)
      (hphi.differentiableOn one_ne_zero p hps) (hu.differentiableOn one_ne_zero p hps)]
    rfl

omit [SFinite mu] [CompleteSpace F] in
theorem integral_fderivWithin_tangent_half_space_eq_zero_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {u : E × Real → F} {a : Real}
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a)) (hcs : HasCompactSupport u) (v : E) :
    ∫ p, fderivWithin Real u (univ ×ˢ Ici a) p (v, 0)
        ∂(mu.prod (volume.restrict (Ioi a))) = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  have hint := (integrable_fderivWithin_half_space_of_hasCompactSupport (mu := mu) hu hcs)
    |>.apply_continuousLinearMap (v, 0)
  rw [integral_prod_symm _ hint]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hut : ContDiff Real 1 (fun x : E => u (x, t)) := by
    rw [← contDiffOn_univ]
    refine hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    intro x _
    exact ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp ht).le⟩
  have hiso : Isometry (fun x : E => (x, t)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp
  have hcut : HasCompactSupport (fun x : E => u (x, t)) :=
    hcs.comp_isClosedEmbedding hiso.isClosedEmbedding
  have hu_int : Integrable (fun x : E => u (x, t)) mu :=
    hut.continuous.integrable_of_hasCompactSupport hcut
  have hdu_int : Integrable (fun x : E => fderiv Real (fun y => u (y, t)) x v) mu :=
    ((hut.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply Real hcut v)
  have hd (x : E) : fderiv Real (fun y => u (y, t)) x v =
      fderivWithin Real u (univ ×ˢ Ici a) (x, t) (v, 0) := by
    have hmem : univ ×ˢ Ici a ∈ 𝓝 (x, t) :=
      mem_of_superset ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ht⟩)
        (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hdiff : DifferentiableAt Real u (x, t) :=
      (hu.differentiableOn one_ne_zero (x, t)
        ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp ht).le⟩).differentiableAt hmem
    rw [fderivWithin_of_mem_nhds hmem]
    exact congrArg (fun L : E →L[Real] F => L v)
      (hdiff.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).fderiv
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := mu) (f := fun _ : E => (1 : Real)) (g := fun x : E => u (x, t)) (v := v)
    (by simp) (by simpa only [one_smul] using hdu_int)
    (by simpa only [one_smul] using hu_int)
    (by intro x _; exact differentiableAt_const (1 : Real))
    (fun x _ => hut.differentiable one_ne_zero x)
  simpa [hd] using hibp

omit [SFinite mu] in
theorem integral_trace_fderivWithin_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {u : E × Real → E × Real} {a : Real}
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a)) (hcs : HasCompactSupport u) :
    ∫ p, LinearMap.trace Real (E × Real)
        (fderivWithin Real u (univ ×ˢ Ici a) p).toLinearMap
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, (u (x, a)).2 ∂mu := by
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  let nu := mu.prod (volume.restrict (Ioi a))
  let D := fderivWithin Real u (univ ×ˢ Ici a)
  have hDint : Integrable D nu := integrable_fderivWithin_half_space_of_hasCompactSupport hu hcs
  let A := ∫ p, D p ∂nu
  have htangent (v : E) : A (v, 0) = 0 := by
    rw [ContinuousLinearMap.integral_apply hDint]
    exact integral_fderivWithin_tangent_half_space_eq_zero_of_hasCompactSupport hu hcs v
  have hnormal : A (0, 1) = -∫ x, u (x, a) ∂mu := by
    rw [ContinuousLinearMap.integral_apply hDint]
    exact integral_fderivWithin_normal_half_space_of_hasCompactSupport hu hcs
  have hD : (∫ p, D p ∂nu) =
      (ContinuousLinearMap.snd Real E Real).smulRight (-∫ x, u (x, a) ∂mu) := by
    apply ContinuousLinearMap.ext
    intro v
    change A v = _
    conv_lhs => rw [show v = (v.1, 0) + v.2 • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, htangent, hnormal, zero_add]
    rfl
  let trLinear : ((E × Real) →L[Real] (E × Real)) →ₗ[Real] Real :=
    { toFun := fun L => LinearMap.trace Real (E × Real) L.toLinearMap
      map_add' := by intro L K; exact map_add (LinearMap.trace Real (E × Real)) _ _
      map_smul' := by intro c L; exact map_smul (LinearMap.trace Real (E × Real)) c _ }
  let tr := trLinear.toContinuousLinearMap
  have htrace := tr.integral_comp_comm hDint
  change (∫ p, LinearMap.trace Real (E × Real) (D p).toLinearMap ∂nu) =
    LinearMap.trace Real (E × Real) (∫ p, D p ∂nu).toLinearMap at htrace
  rw [htrace, hD]
  change LinearMap.trace Real (E × Real)
    ((LinearMap.snd Real E Real).smulRight (-∫ x, u (x, a) ∂mu)) = _
  rw [LinearMap.trace_smulRight]
  have hiso : Isometry (fun x : E => (x, a)) := by
    apply Isometry.of_dist_eq
    intro x y
    simp
  have hboundCont : Continuous (fun x : E => u (x, a)) := by
    rw [← continuousOn_univ]
    refine hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro x _
    exact ⟨mem_univ _, self_mem_Ici⟩
  have hboundary : Integrable (fun x : E => u (x, a)) mu :=
    hboundCont.integrable_of_hasCompactSupport (hcs.comp_isClosedEmbedding hiso.isClosedEmbedding)
  change -(∫ x, u (x, a) ∂mu).2 = _
  rw [snd_integral hboundary]

omit [SFinite mu] in
theorem integral_mul_trace_fderivWithin_add_fderivWithin_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {phi : E × Real → Real} {u : E × Real → E × Real} {a : Real}
    (hphi : ContDiffOn Real 1 phi (univ ×ˢ Ici a))
    (hu : ContDiffOn Real 1 u (univ ×ˢ Ici a))
    (hcs : HasCompactSupport (fun p => phi p • u p)) :
    ∫ p, phi p * LinearMap.trace Real (E × Real)
          (fderivWithin Real u (univ ×ˢ Ici a) p).toLinearMap +
        fderivWithin Real phi (univ ×ˢ Ici a) p (u p)
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, phi (x, a) * (u (x, a)).2 ∂mu := by
  have h := integral_trace_fderivWithin_half_space_of_hasCompactSupport
    (mu := mu) (hphi.smul hu) hcs
  convert h using 1
  · apply integral_congr_ae
    have hmem : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))), p.2 ∈ Ioi a := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      filter_upwards with x
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmem] with p hp
    have hps : p ∈ univ ×ˢ Ici a := ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp hp).le⟩
    rw [fderivWithin_smul (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a) p hps)
      (hphi.differentiableOn one_ne_zero p hps) (hu.differentiableOn one_ne_zero p hps)]
    change _ = LinearMap.trace Real (E × Real)
      (phi p • (fderivWithin Real u (univ ×ˢ Ici a) p).toLinearMap +
        (fderivWithin Real phi (univ ×ˢ Ici a) p).toLinearMap.smulRight (u p))
    rw [map_add, map_smul, LinearMap.trace_smulRight]
    rfl

theorem integral_fderiv_normal_half_space_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu]
    {u : E × Real → F} (hu : ContDiff Real 1 u) (hcs : HasCompactSupport u) (a : Real) :
    ∫ p, fderiv Real u p (0, 1) ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, u (x, a) ∂mu := by
  refine (integral_congr_ae ?_).trans
    (integral_fderivWithin_normal_half_space_of_hasCompactSupport (a := a) hu.contDiffOn hcs)
  filter_upwards [fderivWithin_half_space_eq_fderiv_ae (u := u) (mu := mu) a] with p hp
  rw [hp]

theorem integral_smul_fderiv_normal_add_fderiv_smul_half_space_of_hasCompactSupport
    [IsFiniteMeasureOnCompacts mu]
    {phi : E × Real → Real} {u : E × Real → F}
    (hphi : ContDiff Real 1 phi) (hu : ContDiff Real 1 u)
    (hcs : HasCompactSupport (fun p => phi p • u p)) (a : Real) :
    ∫ p, phi p • fderiv Real u p (0, 1) + fderiv Real phi p (0, 1) • u p
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, phi (x, a) • u (x, a) ∂mu := by
  refine (integral_congr_ae ?_).trans
    (integral_smul_fderivWithin_normal_add_fderivWithin_smul_half_space_of_hasCompactSupport
      (a := a) hphi.contDiffOn hu.contDiffOn hcs)
  filter_upwards [fderivWithin_half_space_eq_fderiv_ae (u := u) (mu := mu) a,
    fderivWithin_half_space_eq_fderiv_ae (u := phi) (mu := mu) a] with p hp hq
  rw [hp, hq]

omit [SFinite mu] [CompleteSpace F] in
theorem integral_fderiv_tangent_half_space_eq_zero_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {u : E × Real → F} (hu : ContDiff Real 1 u) (hcs : HasCompactSupport u)
    (a : Real) (v : E) :
    ∫ p, fderiv Real u p (v, 0) ∂(mu.prod (volume.restrict (Ioi a))) = 0 := by
  refine (integral_congr_ae ?_).trans
    (integral_fderivWithin_tangent_half_space_eq_zero_of_hasCompactSupport
      (a := a) hu.contDiffOn hcs v)
  filter_upwards [fderivWithin_half_space_eq_fderiv_ae (u := u) (mu := mu) a] with p hp
  rw [hp]

omit [SFinite mu] in
theorem integral_trace_fderiv_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {u : E × Real → E × Real} (hu : ContDiff Real 1 u) (hcs : HasCompactSupport u)
    (a : Real) :
    ∫ p, LinearMap.trace Real (E × Real) (fderiv Real u p).toLinearMap
        ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, (u (x, a)).2 ∂mu := by
  refine (integral_congr_ae ?_).trans
    (integral_trace_fderivWithin_half_space_of_hasCompactSupport (a := a) hu.contDiffOn hcs)
  filter_upwards [fderivWithin_half_space_eq_fderiv_ae (u := u) (mu := mu) a] with p hp
  rw [hp]

omit [SFinite mu] in
theorem integral_mul_trace_fderiv_add_fderiv_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {phi : E × Real → Real} {u : E × Real → E × Real}
    (hphi : ContDiff Real 1 phi) (hu : ContDiff Real 1 u)
    (hcs : HasCompactSupport (fun p => phi p • u p)) (a : Real) :
    ∫ p, phi p * LinearMap.trace Real (E × Real) (fderiv Real u p).toLinearMap +
        fderiv Real phi p (u p) ∂(mu.prod (volume.restrict (Ioi a))) =
      -∫ x, phi (x, a) * (u (x, a)).2 ∂mu := by
  refine (integral_congr_ae ?_).trans
    (integral_mul_trace_fderivWithin_add_fderivWithin_half_space_of_hasCompactSupport
      (a := a) hphi.contDiffOn hu.contDiffOn hcs)
  filter_upwards [fderivWithin_half_space_eq_fderiv_ae (u := u) (mu := mu) a,
    fderivWithin_half_space_eq_fderiv_ae (u := phi) (mu := mu) a] with p hp hq
  rw [hp, hq]

omit [SFinite mu] in
theorem integral_mul_trace_fderivWithin_add_fderivWithin_withDensity_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {phi rho : E × Real → Real} {u : E × Real → E × Real} {a : Real}
    (hphi : ContDiffOn Real 1 phi (univ ×ˢ Ici a))
    (hrho : AEMeasurable rho (mu.prod (volume.restrict (Ioi a))))
    (hu : ContDiffOn Real 1 (fun p => rho p • u p) (univ ×ˢ Ici a))
    (hpos : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))), 0 < rho p)
    (hcs : HasCompactSupport (fun p => phi p • (rho p • u p))) :
    ∫ p, phi p * (LinearMap.trace Real (E × Real)
          (fderivWithin Real (fun q => rho q • u q) (univ ×ˢ Ici a) p).toLinearMap / rho p) +
        fderivWithin Real phi (univ ×ˢ Ici a) p (u p)
        ∂(mu.prod (volume.restrict (Ioi a))).withDensity (fun p => ENNReal.ofReal (rho p)) =
      -∫ x, phi (x, a) * rho (x, a) * (u (x, a)).2 ∂mu := by
  have h := integral_mul_trace_fderivWithin_add_fderivWithin_half_space_of_hasCompactSupport
    (mu := mu) hphi hu hcs
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hrho.ennreal_ofReal
    (by filter_upwards with p; exact ENNReal.ofReal_lt_top) _]
  calc
    _ = ∫ p, phi p * LinearMap.trace Real (E × Real)
          (fderivWithin Real (fun q => rho q • u q) (univ ×ˢ Ici a) p).toLinearMap +
        fderivWithin Real phi (univ ×ˢ Ici a) p (rho p • u p)
        ∂(mu.prod (volume.restrict (Ioi a))) := by
      apply integral_congr_ae
      filter_upwards [hpos] with p hp
      rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul, map_smul, smul_eq_mul, mul_add]
      congr 1
      rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
    _ = _ := by simpa only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, mul_assoc] using h

omit [SFinite mu] in
theorem integral_trace_fderivWithin_withDensity_half_space_of_hasCompactSupport
    [FiniteDimensional Real E] [mu.IsAddHaarMeasure]
    {rho : E × Real → Real} {u : E × Real → E × Real} {a : Real}
    (hrho : AEMeasurable rho (mu.prod (volume.restrict (Ioi a))))
    (hu : ContDiffOn Real 1 (fun p => rho p • u p) (univ ×ˢ Ici a))
    (hpos : ∀ᵐ p ∂(mu.prod (volume.restrict (Ioi a))), 0 < rho p)
    (hcs : HasCompactSupport (fun p => rho p • u p)) :
    ∫ p, LinearMap.trace Real (E × Real)
          (fderivWithin Real (fun q => rho q • u q) (univ ×ˢ Ici a) p).toLinearMap / rho p
        ∂(mu.prod (volume.restrict (Ioi a))).withDensity (fun p => ENNReal.ofReal (rho p)) =
      -∫ x, rho (x, a) * (u (x, a)).2 ∂mu := by
  have h := integral_mul_trace_fderivWithin_add_fderivWithin_withDensity_half_space_of_hasCompactSupport
    (mu := mu) (phi := fun _ => 1) contDiffOn_const hrho hu hpos
    (by simpa only [one_smul] using hcs)
  simpa using h

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/HalfSpace.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/HalfPlaneLaplacian.lean ======
section


noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace DifferentialGeometry.Analysis

private def boundaryCutoff (ε : ℝ) (z : ℂ) : ℝ :=
  1 - CutoffProfile.value (z.im / ε)

private theorem contDiff_boundaryCutoff (ε : ℝ) : ContDiff ℝ ∞ (boundaryCutoff ε) := by
  exact contDiff_const.sub (CutoffProfile.contDiff.comp (Complex.imCLM.contDiff.div_const ε))

private theorem hasFDerivAt_comp_im_div {φ : ℝ → ℝ} {ε : ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ (z.im / ε)) :
    HasFDerivAt (fun w : ℂ => φ (w.im / ε))
      ((deriv φ (z.im / ε) / ε) • Complex.imCLM) z := by
  have hlin : HasFDerivAt (fun w : ℂ => w.im / ε) (ε⁻¹ • Complex.imCLM) z := by
    have h := (Complex.imCLM.hasFDerivAt (x := z)).const_smul ε⁻¹
    change HasFDerivAt (fun w : ℂ => ε⁻¹ * w.im) (ε⁻¹ • Complex.imCLM) z at h
    simpa only [div_eq_mul_inv, mul_comm] using! h
  have h := hφ.hasDerivAt.comp_hasFDerivAt z hlin
  simpa only [Function.comp_apply, smul_smul, div_eq_mul_inv] using! h

private theorem boundaryCutoff_fderiv (ε : ℝ) (z : ℂ) :
    fderiv ℝ (boundaryCutoff ε) z =
      (-deriv CutoffProfile.value (z.im / ε) / ε) • Complex.imCLM := by
  have h := (hasFDerivAt_comp_im_div
    (CutoffProfile.contDiff.differentiable (by simp) (z.im / ε))).const_sub 1
  change fderiv ℝ (fun w : ℂ => 1 - CutoffProfile.value (w.im / ε)) z = _
  erw [h.fderiv]
  ext w
  simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem boundaryCutoff_laplacian (ε : ℝ) (z : ℂ) :
    Laplacian.laplacian (boundaryCutoff ε) z =
      -deriv (deriv CutoffProfile.value) (z.im / ε) / ε ^ 2 := by
  have hd : DifferentiableAt ℝ (deriv CutoffProfile.value) (z.im / ε) :=
    ((show ContDiff ℝ 2 CutoffProfile.value from
      CutoffProfile.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).deriv' (n := 1)).differentiable (by norm_num) _
  have h := ((hasFDerivAt_comp_im_div hd).neg.mul_const ε⁻¹).smul_const Complex.imCLM
  have he : fderiv ℝ (boundaryCutoff ε) =
      fun w => (-deriv CutoffProfile.value (w.im / ε) * ε⁻¹) • Complex.imCLM := by
    funext w
    rw [boundaryCutoff_fderiv, div_eq_mul_inv]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, he]
  erw [h.fderiv]
  simp [div_eq_mul_inv]
  ring

private theorem boundaryCutoff_mem_Icc (ε : ℝ) (z : ℂ) :
    boundaryCutoff ε z ∈ Icc (0 : ℝ) 1 := by
  have h := CutoffProfile.mem_Icc (z.im / ε)
  dsimp [boundaryCutoff]
  constructor <;> linarith [h.1, h.2]

private theorem boundaryCutoff_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z.im ≤ ε) :
    boundaryCutoff ε z = 0 := by
  rw [boundaryCutoff, CutoffProfile.one_of_le_one ((div_le_one hε).mpr hz), sub_self]

private theorem boundaryCutoff_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 2 * ε ≤ z.im) :
    boundaryCutoff ε z = 1 := by
  rw [boundaryCutoff, CutoffProfile.zero_of_two_le ((le_div_iff₀ hε).mpr hz), sub_zero]

private theorem boundaryCutoff_norm_fderiv_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (boundaryCutoff ε) z‖ ≤ CutoffProfile.derivBound / ε := by
  have him : ‖Complex.imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm w
  rw [boundaryCutoff_fderiv, norm_smul]
  simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hε]
  calc
    |deriv CutoffProfile.value (z.im / ε)| / ε * ‖Complex.imCLM‖ ≤
        (CutoffProfile.derivBound / ε) * 1 := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (CutoffProfile.abs_deriv_le_derivBound _) hε.le
      · exact him
      · exact norm_nonneg _
      · exact div_nonneg CutoffProfile.derivBound_nonneg hε.le
    _ = _ := mul_one _

private theorem boundaryCutoff_im_mul_norm_fderiv_le {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) :
    z.im * ‖fderiv ℝ (boundaryCutoff ε) z‖ ≤ 2 * CutoffProfile.derivBound := by
  have hC := CutoffProfile.derivBound_nonneg
  by_cases hsmall : z.im ≤ 2 * ε
  · calc
      z.im * ‖fderiv ℝ (boundaryCutoff ε) z‖ ≤
          (2 * ε) * (CutoffProfile.derivBound / ε) :=
        mul_le_mul hsmall (boundaryCutoff_norm_fderiv_le hε z) (norm_nonneg _) (by positivity)
      _ = 2 * CutoffProfile.derivBound := by field_simp
  · have hd := CutoffProfile.deriv_zero_of_ge ((le_div_iff₀ hε).mpr (le_of_not_ge hsmall))
    rw [boundaryCutoff_fderiv, hd]
    simp only [neg_zero, zero_div, zero_smul, ContinuousLinearMap.opNorm_zero, mul_zero]
    positivity

private theorem boundaryCutoff_im_sq_mul_abs_laplacian_le {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : 0 ≤ z.im) :
    z.im ^ 2 * |Laplacian.laplacian (boundaryCutoff ε) z| ≤
      4 * CutoffProfile.derivBound := by
  have hC := CutoffProfile.derivBound_nonneg
  rw [boundaryCutoff_laplacian]
  simp only [abs_div, abs_neg, abs_pow, abs_of_pos hε]
  by_cases hsmall : z.im ≤ 2 * ε
  · have hsq : z.im ^ 2 ≤ 4 * ε ^ 2 := by nlinarith
    calc
      z.im ^ 2 * (|deriv (deriv CutoffProfile.value) (z.im / ε)| / ε ^ 2) ≤
          (4 * ε ^ 2) * (CutoffProfile.derivBound / ε ^ 2) :=
        mul_le_mul hsq
          (div_le_div_of_nonneg_right (CutoffProfile.abs_deriv2_le_derivBound _) (sq_nonneg ε))
          (by positivity) (by positivity)
      _ = 4 * CutoffProfile.derivBound := by field_simp
  · rw [CutoffProfile.deriv2_zero_of_ge ((le_div_iff₀ hε).mpr (le_of_not_ge hsmall))]
    simp only [abs_zero, zero_div, mul_zero]
    positivity

private theorem norm_le_mul_im_of_zero_on_real {φ : ℂ → ℝ} {D : ℝ}
    (hφ : Differentiable ℝ φ) (hD : ∀ z, ‖fderiv ℝ φ z‖ ≤ D)
    (hz : ∀ z : ℂ, z.im = 0 → φ z = 0) {z : ℂ} (hi : 0 ≤ z.im) :
    ‖φ z‖ ≤ D * z.im := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℂ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hφ w) (fun w _ => hD w) (x := (z.re : ℂ)) (y := z) (mem_univ _) (mem_univ _)
  have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hzre : φ (z.re : ℂ) = 0 := hz _ rfl
  rw [hzre, sub_zero, he, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg hi] using h

private theorem boundaryCutoff_error_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F} {ε D K : ℝ} {z : ℂ}
    (hε : 0 < ε) (hD : 0 ≤ D) (hK : 0 ≤ K) (hi : 0 ≤ z.im)
    (hφ : ContDiffAt ℝ 2 φ z) (hφ0 : ‖φ z‖ ≤ D * z.im)
    (hφ1 : ‖fderiv ℝ φ z‖ ≤ D) (hf : ‖f z‖ ≤ K * z.im) :
    ‖(Laplacian.laplacian (fun w => boundaryCutoff ε w * φ w) z -
      boundaryCutoff ε z * Laplacian.laplacian φ z) • f z‖ ≤
        8 * CutoffProfile.derivBound * D * K := by
  have hc : ContDiffAt ℝ 2 (boundaryCutoff ε) z :=
    ((contDiff_boundaryCutoff ε).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
  have hprod := hc.laplacian_fun_smul hφ
  simp only [smul_eq_mul] at hprod
  rw [hprod]
  have he : boundaryCutoff ε z * Laplacian.laplacian φ z +
      2 * fderiv ℝ φ z (gradient (boundaryCutoff ε) z) +
      Laplacian.laplacian (boundaryCutoff ε) z * φ z -
      boundaryCutoff ε z * Laplacian.laplacian φ z =
        2 * fderiv ℝ φ z (gradient (boundaryCutoff ε) z) +
          Laplacian.laplacian (boundaryCutoff ε) z * φ z := by ring
  rw [he, norm_smul]
  have hn : ‖fderiv ℝ φ z (gradient (boundaryCutoff ε) z)‖ ≤
      ‖fderiv ℝ (boundaryCutoff ε) z‖ * D := by
    have h := (fderiv ℝ φ z).le_opNorm (gradient (boundaryCutoff ε) z)
    simp only [gradient, LinearIsometryEquiv.norm_map] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hg := boundaryCutoff_im_mul_norm_fderiv_le hε z
  have hl := boundaryCutoff_im_sq_mul_abs_laplacian_le hε hi
  calc
    ‖2 * fderiv ℝ φ z (gradient (boundaryCutoff ε) z) +
        Laplacian.laplacian (boundaryCutoff ε) z * φ z‖ * ‖f z‖ ≤
      (2 * ‖fderiv ℝ (boundaryCutoff ε) z‖ * D +
        |Laplacian.laplacian (boundaryCutoff ε) z| * (D * z.im)) * (K * z.im) := by
      apply mul_le_mul _ hf (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (by
        simp only [norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        have hn' : |fderiv ℝ φ z (gradient (boundaryCutoff ε) z)| ≤
            ‖fderiv ℝ (boundaryCutoff ε) z‖ * D := hn
        have hp' : |φ z| ≤ D * z.im := hφ0
        calc
          _ ≤ 2 * (‖fderiv ℝ (boundaryCutoff ε) z‖ * D) +
              |Laplacian.laplacian (boundaryCutoff ε) z| * (D * z.im) :=
            add_le_add (mul_le_mul_of_nonneg_left hn' (by norm_num))
              (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
          _ = _ := by ring)
    _ = (2 * (z.im * ‖fderiv ℝ (boundaryCutoff ε) z‖) +
        z.im ^ 2 * |Laplacian.laplacian (boundaryCutoff ε) z|) * D * K := by ring
    _ ≤ (2 * (2 * CutoffProfile.derivBound) + 4 * CutoffProfile.derivBound) * D * K := by
      gcongr
    _ = 8 * CutoffProfile.derivBound * D * K := by ring

private theorem boundaryCutoff_tsupport_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (boundaryCutoff ε) ⊆ {z : ℂ | ε ≤ z.im} := by
  apply closure_minimal _ (isClosed_le continuous_const Complex.continuous_im)
  intro z hz
  by_contra hn
  change ¬ε ≤ z.im at hn
  exact hz (boundaryCutoff_zero hε (not_le.mp hn).le)

private theorem boundaryCutoff_eventually_one {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ w in 𝓝 z, boundaryCutoff ε w = 1 := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show 0 < z.im / 2 by linarith)).filter_mono nhdsWithin_le_nhds] with ε hε hzε
  filter_upwards [Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds (show 2 * ε < z.im by linarith))] with w hw
  exact boundaryCutoff_one hε hw.le

private theorem laplacian_eq_zero_of_notMem_tsupport {φ : ℂ → ℝ} {z : ℂ}
    (hz : z ∉ tsupport φ) : Laplacian.laplacian φ z = 0 := by
  exact image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_laplacian_subset φ h))

private theorem exists_bound_fderiv_of_contDiff_hasCompactSupport {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, ‖fderiv ℝ φ z‖ ≤ D := by
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuousOn
    ((hφ.continuous_fderiv (by norm_num)).continuousOn)
  refine ⟨max D 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport (fderiv ℝ φ)
  · exact (hD z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact le_max_right _ _

private theorem tendsto_integral_boundaryCutoff_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} {f : ℂ → F} (hf : IntegrableOn f {z : ℂ | 0 < z.im} μ) :
    Tendsto (fun ε => ∫ z in {z : ℂ | 0 < z.im}, boundaryCutoff ε z • f z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z in {z : ℂ | 0 < z.im}, f z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
  · exact Eventually.of_forall (fun ε => (contDiff_boundaryCutoff ε).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  · exact Eventually.of_forall (fun ε => Eventually.of_forall (fun z => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boundaryCutoff_mem_Icc ε z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (boundaryCutoff_mem_Icc ε z).2))
  · exact hf.norm
  · filter_upwards [ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [boundaryCutoff_eventually_one hz] with ε hε
    rw [Filter.EventuallyEq.eq_of_nhds hε, one_smul]

private theorem tendsto_integral_laplacian_boundaryCutoff_mul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
    {φ : ℂ → ℝ} {f : ℂ → F} {D K : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hz : ∀ z : ℂ, z.im = 0 → φ z = 0)
    (hD : 0 ≤ D) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ D) (hK : 0 ≤ K)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hfg : ∀ z ∈ tsupport φ, 0 < z.im → ‖f z‖ ≤ K * z.im) :
    Tendsto (fun ε => ∫ z in {z : ℂ | 0 < z.im},
      Laplacian.laplacian (fun w => boundaryCutoff ε w * φ w) z • f z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z in {z : ℂ | 0 < z.im}, Laplacian.laplacian φ z • f z ∂μ)) := by
  obtain ⟨A₀, hA₀⟩ := hc.exists_bound_of_continuousOn (continuous_laplacian hφ).continuousOn
  obtain ⟨R₀, hR₀⟩ := hc.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  let A := max A₀ 0
  let R := max R₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hR : 0 ≤ R := le_max_right _ _
  let C := A * K * R + 8 * CutoffProfile.derivBound * D * K
  let b : ℂ → ℝ := (tsupport φ).indicator (fun _ => C)
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hb : Integrable b (μ.restrict {z : ℂ | 0 < z.im}) := by
    apply (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr
    exact integrableOn_const (ne_of_lt ((Measure.restrict_le_self _).trans_lt hc.measure_lt_top))
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, 0 < z.im →
      ‖Laplacian.laplacian (fun w => boundaryCutoff ε w * φ w) z • f z‖ ≤ b z := by
    intro ε hε z hi
    by_cases hs : z ∈ tsupport φ
    · rw [show b z = C from indicator_of_mem hs _]
      have hRz : z.im ≤ R := (le_abs_self _).trans ((hR₀ z hs).trans (le_max_left _ _))
      have hAz : ‖Laplacian.laplacian φ z‖ ≤ A := (hA₀ z hs).trans (le_max_left _ _)
      have hg := boundaryCutoff_error_bound hε hD hK hi.le hφ.contDiffAt
        (norm_le_mul_im_of_zero_on_real (hφ.differentiable (by norm_num)) hφ1 hz hi.le)
        (hφ1 z) (hfg z hs hi)
      have hbz : ‖(boundaryCutoff ε z * Laplacian.laplacian φ z) • f z‖ ≤ A * K * R := by
        rw [norm_smul, norm_mul]
        have hχ : ‖boundaryCutoff ε z‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (boundaryCutoff_mem_Icc ε z).1]
          exact (boundaryCutoff_mem_Icc ε z).2
        calc
          _ ≤ (1 * A) * (K * R) := mul_le_mul
            (mul_le_mul hχ hAz (norm_nonneg _) zero_le_one)
            ((hfg z hs hi).trans (mul_le_mul_of_nonneg_left hRz hK))
            (norm_nonneg _) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ ‖(Laplacian.laplacian (fun w => boundaryCutoff ε w * φ w) z -
            boundaryCutoff ε z * Laplacian.laplacian φ z) • f z‖ +
            ‖(boundaryCutoff ε z * Laplacian.laplacian φ z) • f z‖ := by
          rw [sub_smul]
          exact norm_le_norm_sub_add _ _
        _ ≤ 8 * CutoffProfile.derivBound * D * K + A * K * R := add_le_add hg hbz
        _ = C := by dsimp [C]; ring
    · rw [show b z = 0 from indicator_of_notMem hs _,
        laplacian_eq_zero_of_notMem_tsupport (fun h => hs (tsupport_mul_subset_right h)),
        zero_smul, norm_zero]
  apply tendsto_integral_filter_of_dominated_convergence b
  · apply Eventually.of_forall
    intro ε
    have hcε : ContDiff ℝ 2 (fun w => boundaryCutoff ε w * φ w) :=
      ((contDiff_boundaryCutoff ε).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mul hφ
    exact (continuous_laplacian hcε).aestronglyMeasurable.smul (hf.aestronglyMeasurable hU)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem hU] with z hz
    exact hbound ε hε z hz
  · exact hb
  · filter_upwards [ae_restrict_mem hU] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [boundaryCutoff_eventually_one hz] with ε hε
    have he : (fun w => boundaryCutoff ε w * φ w) =ᶠ[𝓝 z] φ := by
      filter_upwards [hε] with w hw
      rw [hw, one_mul]
    rw [(laplacian_congr_nhds he).eq_of_nhds]

theorem integral_smul_laplacian_eq_integral_laplacian_smul_upper_half_plane
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    {φ : ℂ → ℝ} {f : ℂ → F} {K : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hz : ∀ z : ℂ, z.im = 0 → φ z = 0)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hfg : ∀ z ∈ tsupport φ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hI : IntegrableOn (fun z => φ z • Laplacian.laplacian f z) {z : ℂ | 0 < z.im} μ) :
    ∫ z in {z : ℂ | 0 < z.im}, φ z • Laplacian.laplacian f z ∂μ =
      ∫ z in {z : ℂ | 0 < z.im}, Laplacian.laplacian φ z • f z ∂μ := by
  obtain ⟨D, hD, hφ1⟩ := exists_bound_fderiv_of_contDiff_hasCompactSupport hφ hc
  have hright := tendsto_integral_laplacian_boundaryCutoff_mul hφ hc hz hD hφ1
    (le_max_right K 0) (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hs hz => (hfg z hs hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) hz.le)) (μ := μ)
  have hleft := tendsto_integral_boundaryCutoff_smul hI
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ z in {z : ℂ | 0 < z.im}, boundaryCutoff ε z • (φ z • Laplacian.laplacian f z) ∂μ) =
        ∫ z in {z : ℂ | 0 < z.im},
          Laplacian.laplacian (fun w => boundaryCutoff ε w * φ w) z • f z ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let ψ : ℂ → ℝ := fun w => boundaryCutoff ε w * φ w
    have hψ : ContDiff ℝ 2 ψ := ((contDiff_boundaryCutoff ε).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mul hφ
    have hs : tsupport ψ ⊆ {z : ℂ | 0 < z.im} := by
      intro z hz
      exact (show 0 < ε from hε).trans_le
        (boundaryCutoff_tsupport_subset hε (tsupport_mul_subset_left hz))
    have hparts := integral_smul_laplacian_eq_integral_laplacian_smul hψ
      (hc.mul_left (f := boundaryCutoff ε)) (fun z hz => hf z (hs hz)) (μ := μ)
    simp only [← mul_smul]
    change (∫ z in {z : ℂ | 0 < z.im}, ψ z • Laplacian.laplacian f z ∂μ) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), zero_smul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [laplacian_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), zero_smul])]
    exact hparts
  exact tendsto_nhds_unique (hleft.congr' heq) hright

private theorem integrableOn_smul_laplacian_upper_half_plane_of_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
    {φ : ℂ → ℝ} {f : ℂ → F} {B : ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hB : ∀ z ∈ tsupport φ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B) :
    IntegrableOn (fun z => φ z • Laplacian.laplacian f z) {z : ℂ | 0 < z.im} μ := by
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hl : ContinuousOn (Laplacian.laplacian f) {z : ℂ | 0 < z.im} := by
    exact fun z hz => (hf z hz).continuousAt_laplacian.continuousWithinAt
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left φ (Laplacian.laplacian f)).trans (subset_tsupport φ))).mp
  apply IntegrableOn.of_bound ((Measure.restrict_le_self _).trans_lt hc.measure_lt_top)
    ((hφ.continuousOn.smul hl).aestronglyMeasurable hU).restrict (max A 0 * max B 0)
  filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet,
    ae_restrict_of_ae (ae_restrict_mem hU)] with z hs hz
  change ‖φ z • Laplacian.laplacian f z‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul ((hA z hs).trans (le_max_left _ _))
    ((hB z hs hz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

theorem integral_smul_laplacian_eq_integral_laplacian_smul_upper_half_plane_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    {φ : ℂ → ℝ} {f : ℂ → F} {K B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hz : ∀ z : ℂ, z.im = 0 → φ z = 0)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hfg : ∀ z ∈ tsupport φ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hB : ∀ z ∈ tsupport φ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B) :
    ∫ z in {z : ℂ | 0 < z.im}, φ z • Laplacian.laplacian f z ∂μ =
      ∫ z in {z : ℂ | 0 < z.im}, Laplacian.laplacian φ z • f z ∂μ :=
  integral_smul_laplacian_eq_integral_laplacian_smul_upper_half_plane hφ hc hz hf hfg
    (integrableOn_smul_laplacian_upper_half_plane_of_bound hφ.continuous hc hf hB)

private theorem tendsto_integral_horizontal_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {a : ℝ} (hf : ContinuousOn f {z : ℂ | a ≤ z.im})
    (hc : HasCompactSupport f) :
    Tendsto (fun t : ℝ => ∫ x : ℝ, f (x + t * Complex.I)) (𝓝[>] a)
      (𝓝 (∫ x : ℝ, f ((x : ℂ) + a * Complex.I))) := by
  obtain ⟨R, hR, hs⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  have hch : IsCompact (tsupport f ∩ {z : ℂ | a ≤ z.im}) :=
    hc.inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨A, hA⟩ := hch.exists_bound_of_continuousOn (hf.mono inter_subset_right)
  let C := max A 0
  have hC : 0 ≤ C := le_max_right _ _
  have hnorm (z : ℂ) (hz : a ≤ z.im) : ‖f z‖ ≤ C := by
    by_cases hzs : z ∈ tsupport f
    · exact (hA z ⟨hzs, hz⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hzs, norm_zero]
      exact hC
  have hzero (x t : ℝ) (hx : x ∉ Icc (-R) R) : f (x + t * Complex.I) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    have hh : ‖(x : ℂ) + t * Complex.I‖ ≤ R := by simpa using hs hz
    have hxR : |x| ≤ R := by
      have h := Complex.abs_re_le_norm ((x : ℂ) + t * Complex.I)
      simpa using h.trans hh
    exact hx (abs_le.mp hxR)
  apply tendsto_integral_filter_of_dominated_convergence ((Icc (-R) R).indicator (fun _ => C))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hl : Continuous (fun x : ℝ => f (x + t * Complex.I)) :=
      hf.comp_continuous (Complex.continuous_ofReal.add continuous_const)
        (fun x => by simpa using (show a < t from ht).le)
    exact hl.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      exact hnorm _ (by simpa using (show a < t from ht).le)
    · rw [indicator_of_notMem hx, hzero x t hx, norm_zero]
  · apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact (continuous_const : Continuous (fun _ : ℝ => C)).continuousOn.integrableOn_compact isCompact_Icc
  · apply Eventually.of_forall
    intro x
    have hline : ContinuousWithinAt (fun t : ℝ => f (x + t * Complex.I)) (Ici a) a :=
      (hf ((x : ℂ) + a * Complex.I) (by simp)).comp_of_eq (f := fun t : ℝ => (x : ℂ) + t * Complex.I)
        (by fun_prop) (fun t ht => by simpa using ht) (by simp)
    simpa using hline.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

private theorem tendsto_integral_half_plane_of_integrableOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {a : ℝ} (hf : IntegrableOn f {z : ℂ | a < z.im}) :
    Tendsto (fun t : ℝ => ∫ z in {z : ℂ | t < z.im}, f z) (𝓝[>] a)
      (𝓝 (∫ z in {z : ℂ | a < z.im}, f z)) := by
  let H : Set ℂ := {z | a < z.im}
  let G (t : ℝ) : ℂ → F := {z : ℂ | t < z.im}.indicator f
  have hT : Tendsto (fun t : ℝ => ∫ z in H, G t z) (𝓝[>] a) (𝓝 (∫ z in H, f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
    · apply Eventually.of_forall
      intro t
      exact hf.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const Complex.continuous_im).measurableSet
    · apply Eventually.of_forall
      intro t
      apply Eventually.of_forall
      intro z
      by_cases hz : t < z.im <;> simp [G, hz]
    · exact hf.norm
    · filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const Complex.continuous_im).measurableSet] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (show a < z.im from hz)).filter_mono nhdsWithin_le_nhds] with t ht
      simp [G, ht]
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (∫ z in H, {z : ℂ | t < z.im}.indicator f z) = _
  have hsub : {z : ℂ | t < z.im} ⊆ H :=
    fun z hz => lt_trans (show a < t from ht) (show t < z.im from hz)
  rw [integral_indicator (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    Measure.restrict_restrict (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    inter_eq_left.mpr hsub]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem integral_half_plane_eq_prod (f : ℂ → F) (a : ℝ) :
    (∫ z in {z : ℂ | a < z.im}, f z) =
      ∫ p : ℝ × ℝ, f (Complex.equivRealProdCLM.symm p)
        ∂(volume.prod (volume.restrict (Ioi a))) := by
  have he := Complex.volume_preserving_equiv_real_prod.symm
  have hr := he.restrict_preimage (s := {z : ℂ | a < z.im}) (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hi := hr.integral_comp' f
  have hs : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | a < z.im} = univ ×ˢ Ioi a := by
    ext p
    simp
  have hmap : (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) =
      Complex.equivRealProdCLM.symm := by
    funext p
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [hs, hmap] at hi
  simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] using hi.symm

omit [CompleteSpace F] in
private theorem fderivWithin_comp_equivRealProd
    {f : ℂ → F} {a : ℝ} (hf : ContDiffOn ℝ 1 f {z | a ≤ z.im})
    {p : ℝ × ℝ} (hp : a < p.2) (w : ℝ × ℝ) :
    fderivWithin ℝ f {z | a ≤ z.im} (Complex.equivRealProdCLM.symm p)
        (Complex.equivRealProdCLM.symm w) =
      fderivWithin ℝ (f ∘ Complex.equivRealProdCLM.symm) (univ ×ˢ Ici a) p w := by
  let e := Complex.equivRealProdCLM.symm
  have hep : e p ∈ {z : ℂ | a < z.im} := hp
  have heN : {z : ℂ | a ≤ z.im} ∈ 𝓝 (e p) :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hep)
      (fun z (h : a < z.im) => show a ≤ z.im from h.le)
  have hpN : univ ×ˢ Ici a ∈ 𝓝 p :=
    mem_of_superset ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hp⟩)
      (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hd := (hf.differentiableOn one_ne_zero (e p)
    (show a ≤ (e p).im from (show a < (e p).im from hp).le)).differentiableAt heN
  rw [fderivWithin_of_mem_nhds heN, fderivWithin_of_mem_nhds hpN]
  have hdv := hd.hasFDerivAt.comp p e.hasFDerivAt
  rw [hdv.fderiv]
  rfl

private theorem integral_fderivWithin_im_half_plane
    {f : ℂ → F} {a : ℝ} (hf : ContDiffOn ℝ 1 f {z | a ≤ z.im})
    (hc : HasCompactSupport f) :
    (∫ z in {z : ℂ | a < z.im}, fderivWithin ℝ f {z | a ≤ z.im} z Complex.I) =
      -∫ x : ℝ, f (x + a * Complex.I) := by
  let e := Complex.equivRealProdCLM.symm
  let v : ℝ × ℝ → F := f ∘ e
  have hv : ContDiffOn ℝ 1 v (univ ×ˢ Ici a) := by
    apply hf.comp e.contDiff.contDiffOn
    intro p hp
    exact hp.2
  have hcv : HasCompactSupport v := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have h := integral_fderivWithin_normal_half_space_of_hasCompactSupport (mu := volume) hv hcv
  rw [integral_half_plane_eq_prod]
  have heq : ∀ᵐ p ∂(volume.prod (volume.restrict (Ioi a))),
      fderivWithin ℝ f {z | a ≤ z.im} (e p) Complex.I =
        fderivWithin ℝ v (univ ×ˢ Ici a) p (0, 1) := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi a))), p.2 ∈ Ioi a := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      filter_upwards with x
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmem] with p hp
    simpa only [v, e, Complex.equivRealProdCLM_symm_apply, Complex.ofReal_zero,
      Complex.ofReal_one, one_mul, zero_add] using fderivWithin_comp_equivRealProd hf hp (0, 1)
  rw [integral_congr_ae heq, h]
  simp only [v, Function.comp_apply, e, Complex.equivRealProdCLM_symm_apply]

omit [CompleteSpace F] in
private theorem integral_fderivWithin_re_half_plane
    {f : ℂ → F} {a : ℝ} (hf : ContDiffOn ℝ 1 f {z | a ≤ z.im})
    (hc : HasCompactSupport f) :
    (∫ z in {z : ℂ | a < z.im}, fderivWithin ℝ f {z | a ≤ z.im} z 1) = 0 := by
  let e := Complex.equivRealProdCLM.symm
  let v : ℝ × ℝ → F := f ∘ e
  have hv : ContDiffOn ℝ 1 v (univ ×ˢ Ici a) := by
    apply hf.comp e.contDiff.contDiffOn
    intro p hp
    exact hp.2
  have hcv : HasCompactSupport v := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have h := integral_fderivWithin_tangent_half_space_eq_zero_of_hasCompactSupport (mu := volume) hv hcv (1 : ℝ)
  rw [integral_half_plane_eq_prod]
  have heq : ∀ᵐ p ∂(volume.prod (volume.restrict (Ioi a))),
      fderivWithin ℝ f {z | a ≤ z.im} (e p) 1 =
        fderivWithin ℝ v (univ ×ˢ Ici a) p (1, 0) := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi a))), p.2 ∈ Ioi a := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).mpr
      filter_upwards with x
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hmem] with p hp
    simpa only [v, e, Complex.equivRealProdCLM_symm_apply, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, add_zero] using fderivWithin_comp_equivRealProd hf hp (1, 0)
  rw [integral_congr_ae heq, h]


omit [CompleteSpace F] in
private theorem integrableOn_fderiv_half_plane
    {f : ℂ → F} {a : ℝ} (hf : ∀ z ∈ {z : ℂ | a ≤ z.im}, ContDiffAt ℝ 1 f z)
    (hc : HasCompactSupport f) (v : ℂ) :
    IntegrableOn (fun z => fderiv ℝ f z v) {z : ℂ | a < z.im} := by
  let d : ℂ → F := fun z => fderiv ℝ f z v
  have hd : ContinuousOn d {z : ℂ | a ≤ z.im} := by
    intro z hz
    exact (((hf z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hdc : HasCompactSupport d := hc.fderiv_apply ℝ v
  have hi : IntegrableOn d {z : ℂ | a ≤ z.im} := by
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport d)).mp
    rw [IntegrableOn, Measure.restrict_restrict (isClosed_tsupport _).measurableSet]
    exact (hd.mono inter_subset_right).integrableOn_compact
      (hdc.inter_right (isClosed_le continuous_const Complex.continuous_im))
  exact hi.mono_set (fun z (hz : a < z.im) => show a ≤ z.im from hz.le)

omit [CompleteSpace F] in
private theorem integral_fderiv_half_plane_eq_fderivWithin (f : ℂ → F) (a : ℝ) (v : ℂ) :
    (∫ z in {z : ℂ | a < z.im}, fderiv ℝ f z v) =
      ∫ z in {z : ℂ | a < z.im}, fderivWithin ℝ f {z | a ≤ z.im} z v := by
  apply setIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  intro z hz
  change fderiv ℝ f z v = fderivWithin ℝ f {z | a ≤ z.im} z v
  have hN : {z : ℂ | a ≤ z.im} ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      (fun w (hw : a < w.im) => show a ≤ w.im from hw.le)
  exact congrArg (fun L : ℂ →L[ℝ] F => L v)
    (fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := f) hN).symm

private theorem integral_fderiv_re_add_fderiv_im_half_plane
    {A B : ℂ → F} {a : ℝ}
    (hA : ∀ z ∈ {z : ℂ | a ≤ z.im}, ContDiffAt ℝ 1 A z)
    (hB : ∀ z ∈ {z : ℂ | a ≤ z.im}, ContDiffAt ℝ 1 B z)
    (hcA : HasCompactSupport A) (hcB : HasCompactSupport B) :
    (∫ z in {z : ℂ | a < z.im}, fderiv ℝ A z 1 + fderiv ℝ B z Complex.I) =
      -∫ x : ℝ, B (x + a * Complex.I) := by
  rw [integral_add (integrableOn_fderiv_half_plane hA hcA 1)
    (integrableOn_fderiv_half_plane hB hcB Complex.I),
    integral_fderiv_half_plane_eq_fderivWithin, integral_fderiv_half_plane_eq_fderivWithin,
    integral_fderivWithin_re_half_plane (fun z hz => (hA z hz).contDiffWithinAt) hcA,
    integral_fderivWithin_im_half_plane (fun z hz => (hB z hz).contDiffWithinAt) hcB, zero_add]

omit [CompleteSpace F] in
private theorem fderiv_green_flux
    {φ : ℂ → ℝ} {f : ℂ → F} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    fderiv ℝ (fun w => φ w • fderiv ℝ f w v - fderiv ℝ φ w v • f w) z v =
      φ z • fderiv ℝ (fun w => fderiv ℝ f w v) z v -
        fderiv ℝ (fun w => fderiv ℝ φ w v) z v • f z := by
  have hfd : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z := ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)
  have hφd : DifferentiableAt ℝ (fun w => fderiv ℝ φ w v) z := ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)
  have h := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.smul hfd.hasFDerivAt).sub
    (hφd.hasFDerivAt.smul (hf.differentiableAt (by norm_num)).hasFDerivAt)
  change (fderiv ℝ ((φ • fun w => fderiv ℝ f w v) -
    (fun w => fderiv ℝ φ w v) • f) z) v = _
  rw [h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

omit [CompleteSpace F] in
private theorem laplacian_eq_fderiv_re_add_fderiv_im {f : ℂ → F} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z = fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 +
      fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  rw [fderiv_clm_apply hd (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply hd (differentiableAt_const Complex.I)]
  simp [iteratedFDeriv_two_apply]

private theorem integral_smul_laplacian_sub_laplacian_smul_half_plane_of_contDiffAt
    {φ : ℂ → ℝ} {f : ℂ → F} {a : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hf : ∀ z ∈ {z : ℂ | a ≤ z.im}, ContDiffAt ℝ 2 f z) :
    (∫ z in {z : ℂ | a < z.im}, φ z • Laplacian.laplacian f z -
      Laplacian.laplacian φ z • f z) =
      -∫ x : ℝ, φ (x + a * Complex.I) • fderiv ℝ f (x + a * Complex.I) Complex.I -
        fderiv ℝ φ (x + a * Complex.I) Complex.I • f (x + a * Complex.I) := by
  let flux (v : ℂ) (z : ℂ) : F := φ z • fderiv ℝ f z v - fderiv ℝ φ z v • f z
  have hflux (v : ℂ) (z : ℂ) (hz : a ≤ z.im) : ContDiffAt ℝ 1 (flux v) z :=
    ((hφ.contDiffAt.of_le (by norm_num)).smul
      (((hf z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)).sub
      (((hφ.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).smul
        ((hf z hz).of_le (by norm_num)))
  have hfluxcs (v : ℂ) : HasCompactSupport (flux v) :=
    hc.smul_right.sub (hc.fderiv_apply ℝ v).smul_right
  have h := integral_fderiv_re_add_fderiv_im_half_plane (hflux 1) (hflux Complex.I)
    (hfluxcs 1) (hfluxcs Complex.I)
  refine (setIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_im).measurableSet
    (fun z hz => ?_)).trans h
  change φ z • Laplacian.laplacian f z - Laplacian.laplacian φ z • f z =
    fderiv ℝ (fun w => φ w • fderiv ℝ f w 1 - fderiv ℝ φ w 1 • f w) z 1 +
      fderiv ℝ (fun w => φ w • fderiv ℝ f w Complex.I - fderiv ℝ φ w Complex.I • f w) z Complex.I
  have hz' : a ≤ z.im := (show a < z.im from hz).le
  rw [fderiv_green_flux hφ.contDiffAt (hf z hz') 1,
    fderiv_green_flux hφ.contDiffAt (hf z hz') Complex.I,
    laplacian_eq_fderiv_re_add_fderiv_im (hf z hz'),
    laplacian_eq_fderiv_re_add_fderiv_im hφ.contDiffAt, smul_add, add_smul]
  abel

theorem integral_smul_laplacian_sub_laplacian_smul_half_plane
    {φ : ℂ → ℝ} {f : ℂ → F} {a : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | a ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | a < z.im})
    (hL : IntegrableOn (fun z => φ z • Laplacian.laplacian f z) {z : ℂ | a < z.im}) :
    (∫ z in {z : ℂ | a < z.im}, φ z • Laplacian.laplacian f z -
      Laplacian.laplacian φ z • f z) =
      -∫ x : ℝ, φ ((x : ℂ) + a * Complex.I) •
        fderivWithin ℝ f {z : ℂ | a ≤ z.im} ((x : ℂ) + a * Complex.I) Complex.I -
        fderiv ℝ φ ((x : ℂ) + a * Complex.I) Complex.I • f ((x : ℂ) + a * Complex.I) := by
  let H : Set ℂ := {z | a < z.im}
  let S : Set ℂ := {z | a ≤ z.im}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hS : IsClosed S := isClosed_le continuous_const Complex.continuous_im
  have hHS : H ⊆ S := fun z hz => (show a < z.im from hz).le
  have hU : UniqueDiffOn ℝ S := by
    apply uniqueDiffOn_convex (convex_halfSpace_im_ge a)
    exact ⟨((a + 1 : ℝ) : ℂ) * Complex.I, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (hH.mem_nhds (by simp [H])) hHS)⟩
  have hdf : ContinuousOn (fderivWithin ℝ f S) S := hf.continuousOn_fderivWithin hU le_rfl
  let B (z : ℂ) : F := φ z • fderivWithin ℝ f S z Complex.I - fderiv ℝ φ z Complex.I • f z
  have hBc : ContinuousOn B S :=
    (hφ.continuous.continuousOn.smul (hdf.clm_apply continuousOn_const)).sub
      (((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn.smul hf.continuousOn)
  have hBs : HasCompactSupport B := hc.smul_right.sub (hc.fderiv_apply ℝ Complex.I).smul_right
  have hΔφ : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _ => hφ.contDiffAt.continuousAt_laplacian)
  have hΔφs : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hRf : IntegrableOn (fun z => Laplacian.laplacian φ z • f z) H := by
    let q (z : ℂ) := Laplacian.laplacian φ z • f z
    have hqs : HasCompactSupport q := hΔφs.smul_right
    have hq : IntegrableOn q S := by
      apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport q)).mp
      rw [IntegrableOn, Measure.restrict_restrict (isClosed_tsupport _).measurableSet]
      exact ((hΔφ.continuousOn.smul hf.continuousOn).mono inter_subset_right).integrableOn_compact
        (hqs.inter_right hS)
    exact hq.mono_set hHS
  have hleft := tendsto_integral_half_plane_of_integrableOn (hL.sub hRf)
  have hright := (tendsto_integral_horizontal_of_continuousOn hBc hBs).neg
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hta : a < t := ht
  have hft (z : ℂ) (hz : t ≤ z.im) : ContDiffAt ℝ 2 f z :=
    (hf2 z (lt_of_lt_of_le hta hz)).contDiffAt (hH.mem_nhds (lt_of_lt_of_le hta hz))
  have htr := integral_smul_laplacian_sub_laplacian_smul_half_plane_of_contDiffAt hφ hc hft
  refine Eq.symm (htr.trans ?_)
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hxH : (x : ℂ) + t * Complex.I ∈ H := by simpa [H] using hta
  have hxS : S ∈ 𝓝 ((x : ℂ) + t * Complex.I) := mem_of_superset (hH.mem_nhds hxH) hHS
  simp only [B, fderivWithin_of_mem_nhds hxS]


end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/HalfPlaneLaplacian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Reflection.lean ======
section


noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.Analysis

def oddReflection {F : Type*} [AddGroup F] (f : ℂ → F) : ℂ → F :=
  {z : ℂ | 0 < z.im}.indicator f - {z : ℂ | z.im < 0}.indicator (f ∘ Complex.conjLIE)

theorem oddReflection_of_im_pos {F : Type*} [AddGroup F] (f : ℂ → F)
    {z : ℂ} (hz : 0 < z.im) : oddReflection f z = f z := by
  simp [oddReflection, hz, not_lt_of_ge hz.le]

theorem oddReflection_of_im_neg {F : Type*} [AddGroup F] (f : ℂ → F)
    {z : ℂ} (hz : z.im < 0) : oddReflection f z = -f (Complex.conjLIE z) := by
  simp [oddReflection, hz, not_lt_of_ge hz.le, Function.comp_apply]

theorem oddReflection_of_im_zero {F : Type*} [AddGroup F] (f : ℂ → F)
    {z : ℂ} (hz : z.im = 0) : oddReflection f z = 0 := by
  simp [oddReflection, hz]

theorem oddReflection_conj {F : Type*} [AddGroup F] (f : ℂ → F) (z : ℂ) :
    oddReflection f (Complex.conjLIE z) = -oddReflection f z := by
  have hi : (Complex.conjLIE z).im = -z.im := Complex.conj_im z
  have hinv : Complex.conjLIE (Complex.conjLIE z) = z := starRingEnd_self_apply z
  rcases lt_trichotomy (0 : ℝ) z.im with hp | hz | hn
  · rw [oddReflection_of_im_neg f (by rw [hi]; linarith), hinv, oddReflection_of_im_pos f hp]
  · rw [oddReflection_of_im_zero f hz.symm, oddReflection_of_im_zero f (by rw [hi, hz.symm, neg_zero]), neg_zero]
  · rw [oddReflection_of_im_pos f (by rw [hi]; linarith), oddReflection_of_im_neg f hn, neg_neg]

theorem oddReflection_eq_of_im_nonneg {F : Type*} [AddGroup F] (f : ℂ → F)
    (hzero : ∀ z : ℂ, z.im = 0 → f z = 0) {z : ℂ} (hz : 0 ≤ z.im) :
    oddReflection f z = f z := by
  rcases hz.eq_or_lt with hz | hz
  · rw [oddReflection_of_im_zero f hz.symm, hzero z hz.symm]
  · exact oddReflection_of_im_pos f hz

theorem hasCompactSupport_oddReflection {F : Type*} [AddGroup F] {f : ℂ → F}
    (hc : HasCompactSupport f) : HasCompactSupport (oddReflection f) := by
  have hi (g : ℂ → F) (s : Set ℂ) (hg : HasCompactSupport g) :
      HasCompactSupport (s.indicator g) := by
    apply HasCompactSupport.intro hg
    intro z hz
    simp [indicator, image_eq_zero_of_notMem_tsupport hz]
  exact (hi f _ hc).sub (hi _ _ (hc.comp_homeomorph Complex.conjLIE.toHomeomorph))

theorem oddReflection_norm_le
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {K : ℝ}
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im) (z : ℂ) :
    ‖oddReflection f z‖ ≤ K * |z.im| := by
  rcases lt_trichotomy (0 : ℝ) z.im with hp | hz | hn
  · rw [oddReflection_of_im_pos f hp, abs_of_pos hp]
    exact hg z hp
  · rw [oddReflection_of_im_zero f hz.symm, norm_zero, hz.symm, abs_zero, mul_zero]
  · rw [oddReflection_of_im_neg f hn, norm_neg, abs_of_neg hn]
    simpa only [Complex.conjLIE_apply, Complex.conj_im] using
      hg (Complex.conjLIE z) (by simpa only [Complex.conjLIE_apply, Complex.conj_im, neg_pos] using hn)

theorem continuous_oddReflection_of_norm_le_mul_im
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {K : ℝ}
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im) :
    Continuous (oddReflection f) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases lt_trichotomy (0 : ℝ) z.im with hp | hz | hn
  · have he : oddReflection f =ᶠ[𝓝 z] f := by
      filter_upwards [hU.mem_nhds hp] with w hw
      exact oddReflection_of_im_pos f hw
    exact (continuousAt_congr he).mpr ((hf z hp).continuousAt (hU.mem_nhds hp))
  · rw [ContinuousAt, oddReflection_of_im_zero f hz.symm]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun w : ℂ => K * |w.im|) (𝓝 z) (𝓝 0) := by
      have hh : Continuous (fun w : ℂ => K * |w.im|) :=
        continuous_const.mul Complex.continuous_im.abs
      simpa only [ContinuousAt, hz.symm, abs_zero, mul_zero] using hh.continuousAt (x := z)
    exact squeeze_zero (fun w => norm_nonneg _) (oddReflection_norm_le hg) hlim
  · have hcz : 0 < (Complex.conjLIE z).im := by
      simpa only [Complex.conjLIE_apply, Complex.conj_im, neg_pos] using hn
    have he : oddReflection f =ᶠ[𝓝 z] fun w => -f (Complex.conjLIE w) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn] with w hw
      exact oddReflection_of_im_neg f hw
    exact (continuousAt_congr he).mpr
      (((hf (Complex.conjLIE z) hcz).continuousAt (hU.mem_nhds hcz)).comp
        Complex.conjLIE.continuous.continuousAt).neg

private theorem integral_indicator_add_indicator_comp_conj
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F}
    (hf : IntegrableOn f {z : ℂ | 0 < z.im})
    (hg : IntegrableOn g {z : ℂ | 0 < z.im}) :
    (∫ z : ℂ, {z : ℂ | 0 < z.im}.indicator f z +
      {z : ℂ | z.im < 0}.indicator (g ∘ Complex.conjLIE) z) =
      ∫ z in {z : ℂ | 0 < z.im}, f z + g z := by
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hL : MeasurableSet {z : ℂ | z.im < 0} :=
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hp : Complex.conjLIE ⁻¹' {z : ℂ | z.im < 0} = {z : ℂ | 0 < z.im} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Complex.conjLIE_apply, Complex.conj_im, neg_lt_zero]
  have hpres := Complex.conjLIE.measurePreserving
  have hemb : MeasurableEmbedding (Complex.conjLIE : ℂ → ℂ) :=
    Complex.conjLIE.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hinv (z : ℂ) : Complex.conjLIE (Complex.conjLIE z) = z := starRingEnd_self_apply z
  have hlow : IntegrableOn (g ∘ Complex.conjLIE) {z : ℂ | z.im < 0} := by
    apply (hpres.integrableOn_comp_preimage hemb).mp
    simpa only [hp, Function.comp_def, hinv] using hg
  rw [integral_add ((integrable_indicator_iff hU).mpr hf)
    ((integrable_indicator_iff hL).mpr hlow), integral_indicator hU, integral_indicator hL]
  have hchange := hpres.setIntegral_preimage_emb hemb
    (g ∘ Complex.conjLIE) {z : ℂ | z.im < 0}
  simp only [hp, Function.comp_apply, hinv] at hchange
  change (∫ z in {z : ℂ | 0 < z.im}, f z) +
    (∫ z in {z : ℂ | z.im < 0}, g (Complex.conjLIE z)) = _
  rw [← hchange, ← integral_add hf hg]

theorem oddReflection_congr {F : Type*} [AddGroup F] {f g : ℂ → F}
    (hfg : EqOn f g {z : ℂ | 0 < z.im}) : oddReflection f = oddReflection g := by
  funext z
  rcases lt_trichotomy (0 : ℝ) z.im with hp | hz | hn
  · rw [oddReflection_of_im_pos f hp, oddReflection_of_im_pos g hp, hfg hp]
  · rw [oddReflection_of_im_zero f hz.symm, oddReflection_of_im_zero g hz.symm]
  · rw [oddReflection_of_im_neg f hn, oddReflection_of_im_neg g hn,
      hfg (by simpa using hn)]

private theorem oddReflection_eq_neg_of_im_nonpos
    {F : Type*} [AddGroup F] {f : ℂ → F}
    (hzero : ∀ z : ℂ, z.im = 0 → f z = 0) {z : ℂ} (hz : z.im ≤ 0) :
    oddReflection f z = -f (Complex.conjLIE z) := by
  calc
    oddReflection f z = -oddReflection f (Complex.conjLIE z) := by
      rw [oddReflection_conj, neg_neg]
    _ = -f (Complex.conjLIE z) := by
      rw [oddReflection_eq_of_im_nonneg f hzero (by simpa using hz)]

theorem holderWith_oddReflection
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {K α : ℝ≥0}
    (hf : HolderOnWith K α f {z : ℂ | 0 ≤ z.im})
    (hzero : ∀ z : ℂ, z.im = 0 → f z = 0) :
    HolderWith (2 * K) α (oddReflection f) := by
  have hnorm {z : ℂ} (hz : 0 ≤ z.im) {d : ℝ} (hd : |z.im| ≤ d) :
      ‖f z‖ ≤ K * d ^ (α : ℝ) := by
    have hdist : dist z (z.re : ℂ) = |z.im| := by
      rw [dist_eq_norm]
      have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hh := hf.dist_le_of_le hz (show (z.re : ℂ) ∈ {w : ℂ | 0 ≤ w.im} from by simp)
      (hdist.trans_le hd)
    simpa only [hzero (z.re : ℂ) (by simp), dist_zero_right] using hh
  have hcross {z w : ℂ} (hz : 0 ≤ z.im) (hw : w.im ≤ 0) :
      dist (oddReflection f z) (oddReflection f w) ≤ (2 * K : ℝ≥0) * dist z w ^ (α : ℝ) := by
    have hdiff : z.im - w.im ≤ dist z w := by
      have hh := Complex.abs_im_le_norm (z - w)
      rw [Complex.sub_im, abs_of_nonneg (sub_nonneg.mpr (hw.trans hz))] at hh
      simpa only [dist_eq_norm] using hh
    have hzdist : |z.im| ≤ dist z w := by rw [abs_of_nonneg hz]; linarith
    have hwdist : |(Complex.conjLIE w).im| ≤ dist z w := by
      simp only [Complex.conjLIE_apply, Complex.conj_im, abs_neg, abs_of_nonpos hw]
      linarith
    rw [oddReflection_eq_of_im_nonneg f hzero hz,
      oddReflection_eq_neg_of_im_nonpos hzero hw, dist_eq_norm, sub_neg_eq_add]
    exact (norm_add_le _ _).trans (by
      have h1 := hnorm hz hzdist
      have h2 := hnorm (z := Complex.conjLIE w) (by simpa using hw) hwdist
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      linarith)
  have hsame {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
      dist (f z) (f w) ≤ (2 * K : ℝ≥0) * dist z w ^ (α : ℝ) := by
    apply (hf.dist_le hz hw).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (dist_nonneg) _)
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [K.coe_nonneg]
  intro z w
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat]
  rcases le_total 0 z.im with hz | hz <;> rcases le_total 0 w.im with hw | hw
  · rw [oddReflection_eq_of_im_nonneg f hzero hz, oddReflection_eq_of_im_nonneg f hzero hw]
    exact hsame hz hw
  · exact hcross hz hw
  · simpa only [dist_comm, NNReal.coe_mul, NNReal.coe_ofNat] using hcross hw hz
  · rw [oddReflection_eq_neg_of_im_nonpos hzero hz,
      oddReflection_eq_neg_of_im_nonpos hzero hw, dist_neg_neg]
    have hh := hsame (z := Complex.conjLIE z) (w := Complex.conjLIE w)
      (by simpa using hz) (by simpa using hw)
    simpa only [Complex.conjLIE.isometry.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat] using hh

private theorem integral_smul_oddReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F}
    (h₁ : IntegrableOn (fun z => φ z • f z) {z : ℂ | 0 < z.im})
    (h₂ : IntegrableOn (fun z => φ (Complex.conjLIE z) • f z) {z : ℂ | 0 < z.im}) :
    ∫ z : ℂ, φ z • oddReflection f z =
      ∫ z in {z : ℂ | 0 < z.im}, (φ z - φ (Complex.conjLIE z)) • f z := by
  have he (z : ℂ) : φ z • oddReflection f z =
      {z : ℂ | 0 < z.im}.indicator (fun z => φ z • f z) z +
      {z : ℂ | z.im < 0}.indicator ((fun z => -(φ (Complex.conjLIE z) • f z)) ∘ Complex.conjLIE) z := by
    by_cases hi : 0 < z.im <;> by_cases hl : z.im < 0 <;>
      simp [oddReflection, indicator, hi, hl, Function.comp_apply, sub_eq_add_neg]
  simp_rw [he]
  rw [integral_indicator_add_indicator_comp_conj
    (g := fun z => -(φ (Complex.conjLIE z) • f z)) h₁ h₂.neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_smul, sub_eq_add_neg]


private theorem integrableOn_smul_of_bound_on_tsupport
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F} {s : Set ℂ} {B : ℝ}
    (hs : MeasurableSet s) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : ContinuousOn f s)
    (hB : ∀ z ∈ tsupport φ, z ∈ s → ‖f z‖ ≤ B) :
    IntegrableOn (fun z => φ z • f z) s := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_smul_subset_left φ f).trans (subset_tsupport φ))).mp
  apply IntegrableOn.of_bound ((Measure.restrict_le_self _).trans_lt hc.measure_lt_top)
    ((hφ.continuousOn.smul hf).aestronglyMeasurable hs).restrict (max A 0 * max B 0)
  filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet,
    ae_restrict_of_ae (ae_restrict_mem hs)] with z hz hzs
  change ‖φ z • f z‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul ((hA z hz).trans (le_max_left _ _))
    ((hB z hz hzs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private theorem integrableOn_smul_of_linear_growth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F} {K : ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im) :
    IntegrableOn (fun z => φ z • f z) {z : ℂ | 0 < z.im} := by
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  apply integrableOn_smul_of_bound_on_tsupport
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet hφ hc hf (B := max K 0 * max R 0)
  intro z hz hzs
  exact (hg z hzs).trans (mul_le_mul (le_max_left _ _)
    ((le_abs_self _).trans ((hR z hz).trans (le_max_left _ _))) hzs.le (le_max_right _ _))

theorem integral_laplacian_smul_oddReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F} {K B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hf : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ 2 f z)
    (hg : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hB : ∀ z : ℂ, 0 < z.im → ‖Laplacian.laplacian f z‖ ≤ B) :
    ∫ z : ℂ, Laplacian.laplacian φ z • oddReflection f z =
      ∫ z : ℂ, φ z • oddReflection (Laplacian.laplacian f) z := by
  let ψ : ℂ → ℝ := fun z => φ z - φ (Complex.conjLIE z)
  have he : ContDiff ℝ 2 (Complex.conjLIE : ℂ → ℂ) :=
    Complex.conjCLE.contDiff
  have hψ : ContDiff ℝ 2 ψ := hφ.sub (hφ.comp he)
  have hcψ : HasCompactSupport ψ := hc.sub (hc.comp_homeomorph Complex.conjLIE.toHomeomorph)
  have hψ0 (z : ℂ) (hz : z.im = 0) : ψ z = 0 := by
    have hcj : Complex.conjLIE z = z := Complex.conj_eq_iff_im.mpr hz
    simp only [ψ, hcj, sub_self]
  have hψΔ (z : ℂ) : Laplacian.laplacian ψ z =
      Laplacian.laplacian φ z - Laplacian.laplacian φ (Complex.conjLIE z) := by
    change Laplacian.laplacian (φ - φ ∘ Complex.conjLIE) z = _
    rw [hφ.contDiffAt.laplacian_sub (hφ.comp he).contDiffAt]
    rw [Complex.conjLIE.laplacian_comp φ]
  have hfc : ContinuousOn f {z : ℂ | 0 < z.im} :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hΔc : ContinuousOn (Laplacian.laplacian f) {z : ℂ | 0 < z.im} := by
    exact fun z hz => (hf z hz).continuousAt_laplacian.continuousWithinAt
  have hcΔ : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  have hΔφc := continuous_laplacian hφ
  rw [integral_smul_oddReflection
      (integrableOn_smul_of_linear_growth hΔφc hcΔ hfc hg)
      (integrableOn_smul_of_linear_growth (hΔφc.comp Complex.conjLIE.continuous)
        (hcΔ.comp_homeomorph Complex.conjLIE.toHomeomorph) hfc hg)]
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  rw [integral_smul_oddReflection
      (integrableOn_smul_of_bound_on_tsupport hU hφ.continuous hc hΔc (fun z _ hz => hB z hz))
      (integrableOn_smul_of_bound_on_tsupport hU (hφ.continuous.comp Complex.conjLIE.continuous)
        (hc.comp_homeomorph Complex.conjLIE.toHomeomorph) hΔc (fun z _ hz => hB z hz))]
  have hgreen := integral_smul_laplacian_eq_integral_laplacian_smul_upper_half_plane_of_norm_laplacian_le
    (μ := volume) hψ hcψ hψ0 hf (fun z _ hz => hg z hz) (fun z _ hz => hB z hz)
  simpa only [hψΔ] using hgreen.symm

theorem oddReflection_norm_le_of_bound
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {B : ℝ}
    (hB : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ B) (z : ℂ) :
    ‖oddReflection f z‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg (f Complex.I)).trans (hB Complex.I (by simp))
  rcases lt_trichotomy (0 : ℝ) z.im with hp | hz | hn
  · rw [oddReflection_of_im_pos f hp]
    exact hB z hp
  · rw [oddReflection_of_im_zero f hz.symm, norm_zero]
    exact hB0
  · rw [oddReflection_of_im_neg f hn, norm_neg]
    apply hB
    simpa only [Complex.conjLIE_apply, Complex.conj_im, neg_pos] using hn

theorem aestronglyMeasurable_oddReflection
    {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {μ : Measure ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 < z.im}) :
    AEStronglyMeasurable (oddReflection f) μ := by
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hL : MeasurableSet {z : ℂ | z.im < 0} :=
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hc : ContinuousOn (f ∘ Complex.conjLIE) {z : ℂ | z.im < 0} :=
    hf.comp Complex.conjLIE.continuous.continuousOn (fun z hz => by
      simpa only [mem_ofPred_eq, Complex.conjLIE_apply, Complex.conj_im, neg_pos] using hz)
  exact ((aestronglyMeasurable_indicator_iff hU).mpr (hf.aestronglyMeasurable hU)).sub
    ((aestronglyMeasurable_indicator_iff hL).mpr (hc.aestronglyMeasurable hL))

def evenReflection {F : Type*} (f : ℂ → F) (z : ℂ) : F := f ⟨z.re, |z.im|⟩

theorem evenReflection_of_im_nonneg {F : Type*} (f : ℂ → F)
    {z : ℂ} (hz : 0 ≤ z.im) : evenReflection f z = f z := by
  unfold evenReflection
  congr 1
  exact Complex.ext rfl (abs_of_nonneg hz)

theorem evenReflection_of_im_nonpos {F : Type*} (f : ℂ → F)
    {z : ℂ} (hz : z.im ≤ 0) : evenReflection f z = f (Complex.conjLIE z) := by
  unfold evenReflection
  congr 1
  exact Complex.ext rfl (abs_of_nonpos hz)

theorem evenReflection_conj {F : Type*} (f : ℂ → F) (z : ℂ) :
    evenReflection f (Complex.conjLIE z) = evenReflection f z := by
  simp [evenReflection, Complex.conjLIE_apply]

theorem continuous_evenReflection {F : Type*} [TopologicalSpace F] {f : ℂ → F}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) : Continuous (evenReflection f) := by
  exact hf.comp_continuous
    (by
      have he : (fun z : ℂ => (⟨z.re, |z.im|⟩ : ℂ)) =
          fun z => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
        funext z
        apply Complex.ext <;> simp
      rw [he]
      fun_prop) (fun z => abs_nonneg z.im)

theorem holderWith_evenReflection {F : Type*} [PseudoEMetricSpace F] {f : ℂ → F}
    {K α : ℝ≥0} (hf : HolderOnWith K α f {z : ℂ | 0 ≤ z.im}) :
    HolderWith K α (evenReflection f) := by
  have hl : LipschitzWith 1 (fun z : ℂ => (⟨z.re, |z.im|⟩ : ℂ)) := by
    apply LipschitzWith.mk_one
    intro z w
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr
      (abs_abs_sub_abs_le_abs_sub z.im w.im)
    simp only [sq_abs] at h
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith
  change HolderWith K α (fun z : ℂ => f ⟨z.re, |z.im|⟩)
  simpa only [Function.comp_def, one_mul, mul_one, NNReal.one_rpow] using
    hf.comp_holderWith hl.holderWith (fun z => abs_nonneg z.im)

theorem hasCompactSupport_evenReflection {F : Type*} [Zero F] {f : ℂ → F}
    (hc : HasCompactSupport f) : HasCompactSupport (evenReflection f) := by
  apply HasCompactSupport.intro (hc.union
    (Complex.conjLIE.toHomeomorph.isCompact_preimage.mpr hc))
  intro z hz
  have hz1 : z ∉ tsupport f := fun h => hz (Or.inl h)
  have hz2 : Complex.conjLIE z ∉ tsupport f := fun h => hz (Or.inr h)
  rcases le_total 0 z.im with hp | hn
  · rw [evenReflection_of_im_nonneg f hp, image_eq_zero_of_notMem_tsupport hz1]
  · rw [evenReflection_of_im_nonpos f hn, image_eq_zero_of_notMem_tsupport hz2]

private theorem ae_im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  have h : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd (measurableSet_singleton 0).compl)).mpr
    filter_upwards with x
    simp [ae_iff, measure_singleton]
  exact (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h :)

theorem evenReflection_congr_ae {F : Type*} {f g : ℂ → F}
    (hfg : EqOn f g {z : ℂ | 0 < z.im}) : evenReflection f =ᵐ[volume] evenReflection g := by
  filter_upwards [ae_im_ne_zero] with z hz
  rcases lt_or_gt_of_ne hz with hn | hp
  · rw [evenReflection_of_im_nonpos f hn.le, evenReflection_of_im_nonpos g hn.le]
    exact hfg (by simpa using hn)
  · rw [evenReflection_of_im_nonneg f hp.le, evenReflection_of_im_nonneg g hp.le]
    exact hfg hp

private theorem integral_smul_evenReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℂ → ℝ} {f : ℂ → F}
    (h₁ : IntegrableOn (fun z => φ z • f z) {z : ℂ | 0 < z.im})
    (h₂ : IntegrableOn (fun z => φ (Complex.conjLIE z) • f z) {z : ℂ | 0 < z.im}) :
    ∫ z : ℂ, φ z • evenReflection f z =
      ∫ z in {z : ℂ | 0 < z.im}, (φ z + φ (Complex.conjLIE z)) • f z := by
  have he : (fun z => φ z • evenReflection f z) =ᵐ[volume]
      (fun z => {z : ℂ | 0 < z.im}.indicator (fun z => φ z • f z) z +
      {z : ℂ | z.im < 0}.indicator ((fun z => φ (Complex.conjLIE z) • f z) ∘ Complex.conjLIE) z) := by
    filter_upwards [ae_im_ne_zero] with z hz
    rcases lt_or_gt_of_ne hz with hn | hp
    · simp [evenReflection_of_im_nonpos f hn.le, indicator, hn, not_lt_of_ge hn.le, Function.comp_apply]
    · simp [evenReflection_of_im_nonneg f hp.le, indicator, hp, not_lt_of_ge hp.le]
  rw [integral_congr_ae he, integral_indicator_add_indicator_comp_conj h₁ h₂]
  apply integral_congr_ae
  filter_upwards with z
  rw [add_smul]

theorem integral_laplacian_smul_evenReflection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : ℂ → ℝ} {f : ℂ → F}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hf : ContDiffOn ℝ 1 f {z : ℂ | 0 ≤ z.im})
    (hf2 : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    (hN : ∀ x : ℝ, fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x Complex.I = 0)
    (hL : LocallyIntegrable (Laplacian.laplacian f) (volume.restrict {z : ℂ | 0 < z.im})) :
    (∫ z : ℂ, Laplacian.laplacian φ z • evenReflection f z) =
      ∫ z : ℂ, φ z • evenReflection (Laplacian.laplacian f) z := by
  let ψ : ℂ → ℝ := fun z => φ z + φ (Complex.conjLIE z)
  have he : ContDiff ℝ 2 (Complex.conjLIE : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hψ : ContDiff ℝ 2 ψ := hφ.add (hφ.comp he)
  have hcψ : HasCompactSupport ψ := hc.add (hc.comp_homeomorph Complex.conjLIE.toHomeomorph)
  have hψN (x : ℝ) : fderiv ℝ ψ x Complex.I = 0 := by
    have hd := (hφ.differentiable (by norm_num) (x : ℂ)).hasFDerivAt.add
      ((hφ.differentiable (by norm_num) (Complex.conjLIE x)).hasFDerivAt.comp (x : ℂ)
        Complex.conjCLE.hasFDerivAt)
    change fderiv ℝ (φ + φ ∘ Complex.conjLIE) x Complex.I = 0
    rw [hd.fderiv]
    simp
  have hψΔ (z : ℂ) : Laplacian.laplacian ψ z =
      Laplacian.laplacian φ z + Laplacian.laplacian φ (Complex.conjLIE z) := by
    change Laplacian.laplacian (φ + φ ∘ Complex.conjLIE) z = _
    rw [hφ.contDiffAt.laplacian_add (hφ.comp he).contDiffAt,
      Complex.conjLIE.laplacian_comp φ]
  have hU : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hfc : LocallyIntegrable f (volume.restrict {z : ℂ | 0 < z.im}) := by
    apply ((continuous_evenReflection hf.continuousOn).locallyIntegrable.mono_measure
      (Measure.restrict_le_self)).congr
    filter_upwards [ae_restrict_mem hU] with z hz
    exact evenReflection_of_im_nonneg f (show 0 < z.im from hz).le
  have hΔφc : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _ => hφ.contDiffAt.continuousAt_laplacian)
  have hcΔ : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset φ)
  rw [integral_smul_evenReflection
    (hfc.integrable_smul_left_of_hasCompactSupport hΔφc hcΔ)
    (hfc.integrable_smul_left_of_hasCompactSupport (hΔφc.comp Complex.conjLIE.continuous)
      (hcΔ.comp_homeomorph Complex.conjLIE.toHomeomorph)),
    integral_smul_evenReflection
    (hL.integrable_smul_left_of_hasCompactSupport hφ.continuous hc)
    (hL.integrable_smul_left_of_hasCompactSupport (hφ.continuous.comp Complex.conjLIE.continuous)
      (hc.comp_homeomorph Complex.conjLIE.toHomeomorph))]
  have hgreen := integral_smul_laplacian_sub_laplacian_smul_half_plane (a := 0)
    hψ hcψ hf hf2 (hL.integrable_smul_left_of_hasCompactSupport hψ.continuous hcψ)
  have hΔψc : Continuous (Laplacian.laplacian ψ) :=
    continuous_iff_continuousAt.mpr (fun _ => hψ.contDiffAt.continuousAt_laplacian)
  have hcΔψ : HasCompactSupport (Laplacian.laplacian ψ) :=
    hcψ.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset ψ)
  rw [integral_sub (hL.integrable_smul_left_of_hasCompactSupport hψ.continuous hcψ)
    (hfc.integrable_smul_left_of_hasCompactSupport hΔψc hcΔψ)] at hgreen
  have hh : (∫ z in {z : ℂ | 0 < z.im}, ψ z • Laplacian.laplacian f z) =
      ∫ z in {z : ℂ | 0 < z.im}, Laplacian.laplacian ψ z • f z := by
    apply sub_eq_zero.mp
    simpa [hN, hψN] using hgreen
  simpa only [hψΔ] using hh.symm

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Reflection.lean ======
