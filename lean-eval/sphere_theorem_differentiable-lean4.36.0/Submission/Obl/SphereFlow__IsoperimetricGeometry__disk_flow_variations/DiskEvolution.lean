import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskRegularity
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SetIntegrals

/-!
# Fixed-disk conformal evolution

The actual area and boundary-length integrals vary continuously, and can be
differentiated in time on compact cylinders. Pointwise control of the conformal
factor controls both quantities uniformly over all admissible disks.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem continuousOn_disk_pullback {S : Set ℝ}
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => w p.1 (F p.2))
      (S ×ˢ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) := by
  have hFc : ContinuousOn F {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
    hF.1.continuousOn.mono (fun p (hp : p ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) =>
      (lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num) : p.1 ^ 2 + p.2 ^ 2 < 2))
  exact hw.comp (continuous_fst.continuousOn.prodMk
    (hFc.comp continuous_snd.continuousOn (fun p (hp : p ∈ S ×ˢ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) => hp.2)))
    (fun p (hp : p ∈ S ×ˢ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) => ⟨hp.1, mem_univ _⟩)

private theorem continuousOn_boundary_pullback {S J : Set ℝ}
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ => w p.1 (F (Real.cos p.2, Real.sin p.2)))
      (S ×ˢ J) := by
  have hFc : Continuous (fun θ => F (Real.cos θ, Real.sin θ)) :=
    hF.1.continuousOn.comp_continuous (Real.continuous_cos.prodMk Real.continuous_sin)
      (fun θ => by
        change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
        nlinarith [Real.sin_sq_add_cos_sq θ])
  exact hw.comp (continuous_fst.prodMk (hFc.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, mem_univ _⟩)

variable [IsManifold I ∞ M]

variable (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))

include hg in
theorem continuousOn_diskArea {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun t => diskArea g (w t) F) S := by
  apply continuousOn_setIntegral_of_compact_cylinder volume isCompact_diskDomain hS
  exact (Real.continuous_exp.comp_continuousOn
    ((continuousOn_disk_pullback hF hw).const_mul 2)).mul
    ((continuousOn_disk_density g hg hF).comp continuous_snd.continuousOn
      (fun p hp => hp.2))

include hg in
theorem continuousOn_diskLength {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun t => diskLength g (w t) F) S := by
  have hc : ContinuousOn
      (fun p : ℝ × ℝ => Real.exp (w p.1 (F (Real.cos p.2, Real.sin p.2))) *
        Real.sqrt (diskGram g F (Real.cos p.2, Real.sin p.2)
          (-Real.sin p.2, Real.cos p.2) (-Real.sin p.2, Real.cos p.2)))
      (S ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_boundary_pullback hF hw)).mul
      ((continuous_disk_boundary_density g hg hF).comp continuous_snd).continuousOn
  have h := continuousOn_setIntegral_of_compact_cylinder volume
    (K := Icc (0 : ℝ) (2 * Real.pi))
    (F := fun t θ => Real.exp (w t (F (Real.cos θ, Real.sin θ))) *
      Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) isCompact_Icc hS hc
  simpa only [diskLength, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
    integral_Icc_eq_integral_Ioc] using h

include hg in
set_option maxHeartbeats 20000000 in
theorem hasDerivAt_diskArea {a b t : ℝ} (ht : t ∈ Ioo a b)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w v : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => w r x) (v s x) s) :
    HasDerivAt (fun s => diskArea g (w s) F)
      (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        2 * v t (F p) * Real.exp (2 * w t (F p)) * Real.sqrt
          (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
            diskGram g F p (1, 0) (0, 1) ^ 2)) t := by
  exact hasDerivAt_conformal_setIntegral volume isCompact_diskDomain ht
    (continuousOn_disk_pullback hF hw) (continuousOn_disk_pullback hF hv)
    (continuousOn_disk_density g hg hF) (fun s hs p _ => hd s hs (F p))

include hg in
theorem hasDerivAt_diskLength {a b t : ℝ} (ht : t ∈ Ioo a b)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {w v : ℝ → M → ℝ}
    (hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => w r x) (v s x) s) :
    HasDerivAt (fun s => diskLength g (w s) F)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), v t (F (Real.cos θ, Real.sin θ)) *
        Real.exp (w t (F (Real.cos θ, Real.sin θ))) * Real.sqrt
          (diskGram g F (Real.cos θ, Real.sin θ)
            (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) t := by
  have h := hasDerivAt_conformal_setIntegral volume (K := Icc (0 : ℝ) (2 * Real.pi))
    isCompact_Icc (c := 1) ht (continuousOn_boundary_pullback hF hw)
    (continuousOn_boundary_pullback hF hv) (continuous_disk_boundary_density g hg hF).continuousOn
    (fun s hs θ _ => hd s hs (F (Real.cos θ, Real.sin θ)))
  simpa only [one_mul, diskLength,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
    integral_Icc_eq_integral_Ioc] using h

include hg in
theorem diskArea_le_exp_mul {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) {ε : ℝ}
    (huv : ∀ x, u x ≤ v x + ε) :
    diskArea g u F ≤ Real.exp (2 * ε) * diskArea g v F := by
  exact conformal_integral_le_of_le_add
    (volume.restrict {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})
    (by norm_num) (fun _ => Real.sqrt_nonneg _) (fun p => huv (F p))
    (integrableOn_diskArea_integrand g hg hF hu) (integrableOn_diskArea_integrand g hg hF hv)

include hg in
theorem diskLength_le_exp_mul {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v) {ε : ℝ}
    (huv : ∀ x, u x ≤ v x + ε) :
    diskLength g u F ≤ Real.exp ε * diskLength g v F := by
  have hu' := (continuous_diskLength_integrand g hg hF hu).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have hv' := (continuous_diskLength_integrand g hg hF hv).intervalIntegrable
    (μ := volume) 0 (2 * Real.pi)
  have h := conformal_integral_le_of_le_add (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))
    (c := 1) (u := fun θ => u (F (Real.cos θ, Real.sin θ)))
    (v := fun θ => v (F (Real.cos θ, Real.sin θ)))
    (ρ := fun θ => Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ)
      (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))
    (by norm_num) (fun _ => Real.sqrt_nonneg _) (fun θ => huv (F (Real.cos θ, Real.sin θ)))
    (by simpa only [one_mul, IntegrableOn] using hu'.1) (by simpa only [one_mul, IntegrableOn] using hv'.1)
  simpa only [one_mul, diskLength,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] using h

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
