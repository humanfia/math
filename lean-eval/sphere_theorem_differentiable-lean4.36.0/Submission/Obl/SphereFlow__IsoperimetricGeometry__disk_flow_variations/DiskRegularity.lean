import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskGeometry

/-!
# Regularity and positivity of the frozen disk integrals

The admissibility hypotheses give smooth pulled-back Gram coefficients,
positive area and boundary densities, and strictly positive integrals for
continuous conformal factors.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem gram_det_pos_of_injective
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {x : M} (L : (ℝ × ℝ) →L[ℝ] TangentSpace I x) (hL : Function.Injective L) :
    0 < g.inner x (L (1, 0)) (L (1, 0)) * g.inner x (L (0, 1)) (L (0, 1)) -
      g.inner x (L (1, 0)) (L (0, 1)) ^ 2 := by
  let a := L (1, 0)
  let b := L (0, 1)
  let c := g.inner x a a
  let d := g.inner x a b
  have ha : a ≠ 0 := by
    intro ha
    have heq : ((1, 0) : ℝ × ℝ) = 0 := hL (ha.trans (L.map_zero).symm)
    norm_num at heq
  have hc : 0 < c := g.pos x a ha
  have hz : b - (d / c) • a ≠ 0 := by
    intro hz
    have hz' : L ((0, 1) - (d / c) • (1, 0)) = L 0 := by
      simpa only [map_sub, map_smul, map_zero, a, b] using hz
    have := congrArg Prod.snd (hL hz')
    norm_num at this
  have hp := g.pos x (b - (d / c) • a) hz
  have hid : c * g.inner x (b - (d / c) • a) (b - (d / c) • a) =
      c * g.inner x b b - d ^ 2 := by
    simp only [map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    rw [g.symm x b a]
    change c * (g.inner x b b - d / c * d - d / c * (d - d / c * c)) =
      c * g.inner x b b - d ^ 2
    field_simp
    ring
  change 0 < c * g.inner x b b - d ^ 2
  rw [← hid]
  exact mul_pos hc hp

variable [IsManifold I ∞ M]

private theorem disk_neighborhood_open :
    IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.isOpen_parameterNeighborhood

theorem isCompact_diskDomain :
    IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.isCompact_parameterDisk

theorem contMDiffOn_disk_tangent {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    (a : ℝ × ℝ) :
    ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (ModelWithCorners.tangent I) ∞
      (fun p => Bundle.TotalSpace.mk' E (F p)
        (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p a))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  let U := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}
  have hU : IsOpen U := disk_neighborhood_open
  have hA : ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ))
      (ModelWithCorners.tangent (modelWithCornersSelf ℝ (ℝ × ℝ))) ∞
      (fun p : ℝ × ℝ => (⟨p, a⟩ : TangentBundle (modelWithCornersSelf ℝ (ℝ × ℝ)) (ℝ × ℝ))) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hT := hF.1.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hTA := hT.comp hA.contMDiffOn (by intro p hp; exact hp)
  apply hTA.congr
  intro p hp
  simp only [Function.comp_def, tangentMapWithin]
  erw [mfderivWithin_of_isOpen hU hp]

variable (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))

include hg in
theorem contMDiffOn_diskGram {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    (a b : ℝ × ℝ) :
    ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p => diskGram g F p a b) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  have hmetric := hg.comp_contMDiffOn hF.1
  have hpaired : ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (fun p => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (F p)
        (diskGram g F p a b)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    hmetric.clm_bundle_apply₂ (contMDiffOn_disk_tangent hF a) (contMDiffOn_disk_tangent hF b)
  intro p hp
  have h := hpaired p hp
  simp only [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

include hg in

theorem continuousOn_disk_density {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ContinuousOn
      (fun p => Real.sqrt (diskGram g F p (1, 0) (1, 0) *
        diskGram g F p (0, 1) (0, 1) - diskGram g F p (1, 0) (0, 1) ^ 2))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  exact (Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.continuousOn_diskAreaDensity g hg hF).mono
    Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.parameterDisk_subset_neighborhood

omit [IsManifold I ∞ M] in
theorem disk_density_pos {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    0 < Real.sqrt (diskGram g F p (1, 0) (1, 0) *
      diskGram g F p (0, 1) (0, 1) - diskGram g F p (1, 0) (0, 1) ^ 2) := by
  exact Real.sqrt_pos.mpr (Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.diskGram_det_pos g (hF.2.2 p hp))

theorem contMDiffOn_disk_tangent_field {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {a : ℝ × ℝ → ℝ × ℝ}
    (ha : ContDiffOn ℝ ∞ a {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}) :
    ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (ModelWithCorners.tangent I) ∞
      (fun p => Bundle.TotalSpace.mk' E (F p)
        (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p (a p)))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  let U := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}
  have hU : IsOpen U := disk_neighborhood_open
  have hA : ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ))
      (ModelWithCorners.tangent (modelWithCornersSelf ℝ (ℝ × ℝ))) ∞
      (fun p : ℝ × ℝ => (⟨p, a p⟩ : TangentBundle (modelWithCornersSelf ℝ (ℝ × ℝ)) (ℝ × ℝ))) U :=
    contMDiffOn_vectorSpace_iff_contDiffOn.mpr ha
  have hT := hF.1.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hTA := hT.comp hA (by intro p hp; exact hp)
  apply hTA.congr
  intro p hp
  simp only [Function.comp_def, tangentMapWithin]
  erw [mfderivWithin_of_isOpen hU hp]

include hg in
theorem contMDiffOn_diskGram_field {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {a b : ℝ × ℝ → ℝ × ℝ}
    (ha : ContDiffOn ℝ ∞ a {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2})
    (hb : ContDiffOn ℝ ∞ b {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}) :
    ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p => diskGram g F p (a p) (b p)) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  have hmetric := hg.comp_contMDiffOn hF.1
  have hpaired : ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ))
      (I.prod (modelWithCornersSelf ℝ ℝ)) ∞
      (fun p => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (F p)
        (diskGram g F p (a p) (b p))) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    hmetric.clm_bundle_apply₂ (contMDiffOn_disk_tangent_field hF ha)
      (contMDiffOn_disk_tangent_field hF hb)
  intro p hp
  have h := hpaired p hp
  simp only [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

include hg in
theorem continuous_disk_boundary_density {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    Continuous (fun θ => Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) := by
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.continuous_diskLengthDensity g hg hF

omit [IsManifold I ∞ M] in
theorem disk_boundary_density_pos {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    (θ : ℝ) : 0 < Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)) := by
  exact Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.diskLengthDensity_pos g hF θ

include hg in
theorem continuousOn_diskArea_integrand {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : Continuous u) :
    ContinuousOn
      (fun p => Real.exp (2 * u (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  have hFc := hF.1.continuousOn.mono
    (fun p (hp : p ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) =>
      (lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num) : p.1 ^ 2 + p.2 ^ 2 < 2))
  exact (Real.continuous_exp.comp_continuousOn ((hu.comp_continuousOn hFc).const_mul 2)).mul
    (continuousOn_disk_density g hg hF)

include hg in
theorem continuous_diskLength_integrand {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : Continuous u) :
    Continuous (fun θ => Real.exp (u (F (Real.cos θ, Real.sin θ))) * Real.sqrt
      (diskGram g F (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) := by
  have hFc : Continuous (fun θ => F (Real.cos θ, Real.sin θ)) :=
    hF.1.continuousOn.comp_continuous (Real.continuous_cos.prodMk Real.continuous_sin)
      (fun θ => by
        change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
        nlinarith [Real.sin_sq_add_cos_sq θ])
  exact (Real.continuous_exp.comp (hu.comp hFc)).mul (continuous_disk_boundary_density g hg hF)

include hg in
theorem diskLength_pos {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : Continuous u) : 0 < diskLength g u F := by
  apply intervalIntegral.integral_pos (by positivity)
    (continuous_diskLength_integrand g hg hF hu).continuousOn
  · intro θ _
    exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    exact mul_pos (Real.exp_pos _) (disk_boundary_density_pos g hF 0)

include hg in
theorem integrableOn_diskArea_integrand {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : Continuous u) :
    IntegrableOn
      (fun p => Real.exp (2 * u (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2))
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
  (continuousOn_diskArea_integrand g hg hF hu).integrableOn_compact isCompact_diskDomain

include hg in
theorem diskArea_pos {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : Continuous u) : 0 < diskArea g u F := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun p => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
    (integrableOn_diskArea_integrand g hg hF hu)).2
  have hO : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  apply (hO.measure_pos volume ⟨(0, 0), by norm_num⟩).trans_le
  apply measure_mono
  intro p hp
  have hple : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := le_of_lt hp
  exact ⟨(mul_pos (Real.exp_pos _) (disk_density_pos g hF hple)).ne', hple⟩

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
