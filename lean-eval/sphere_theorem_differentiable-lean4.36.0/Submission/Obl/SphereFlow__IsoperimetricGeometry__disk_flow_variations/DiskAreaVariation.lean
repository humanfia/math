import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskJacobian
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SetIntegrals
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskFlux

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

theorem hasDerivAt_plane_setIntegral_of_contDiff
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ p in K, f (s, p))
      (∫ p in K, fderiv ℝ f (t, p) (1, 0)) t := by
  have hD : Continuous (fun z => fderiv ℝ f z (1, 0)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply hasDerivAt_setIntegral_of_compact_cylinder volume hK
    (F := fun s p => f (s, p)) (D := fun s p => fderiv ℝ f (s, p) (1, 0))
    (t := t) (a := t - 1) (b := t + 1) (by constructor <;> linarith)
    hf.continuous.continuousOn hD.continuousOn
  intro s hs p hp
  exact (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))

theorem hasDerivAt_plane_setIntegral_of_contDiff_of_pointwise
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {t : ℝ} {D : ℝ × ℝ → ℝ}
    (hD : ∀ p ∈ K, HasDerivAt (fun s : ℝ => f (s, p)) (D p) t) :
    HasDerivAt (fun s : ℝ => ∫ p in K, f (s, p)) (∫ p in K, D p) t := by
  convert hasDerivAt_plane_setIntegral_of_contDiff hf hK t using 1
  apply setIntegral_congr_fun hK.measurableSet
  intro p hp
  exact (hD p hp).unique
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p)))

theorem contDiff_weightedJacobian_quadraticPerturbation
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
      ρ (quadraticPerturbation X Y z.1 z.2) *
        planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y z.1) z.2)) := by
  have hDX : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (by simp)
  have hDY : ContDiff ℝ ∞ (fderiv ℝ Y) := hY.fderiv_right (by simp)
  have hφ : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => quadraticPerturbation X Y z.1 z.2) := by
    dsimp [quadraticPerturbation]
    fun_prop
  have hL : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      z.1 • fderiv ℝ X z.2 + (z.1 ^ 2 / 2) • fderiv ℝ Y z.2) := by fun_prop
  have hJ : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => planarLinearJacobian
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) + z.1 • fderiv ℝ X z.2 +
        (z.1 ^ 2 / 2) • fderiv ℝ Y z.2)) := by
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + z.1 • fderiv ℝ X z.2 +
          (z.1 ^ 2 / 2) • fderiv ℝ Y z.2) (1, 0)) := hL.clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + z.1 • fderiv ℝ X z.2 +
          (z.1 ^ 2 / 2) • fderiv ℝ Y z.2) (0, 1)) := hL.clm_apply contDiff_const
    exact (h1.fst.mul h2.snd).sub (h1.snd.mul h2.fst)
  convert (hρ.comp hφ).mul hJ using 1
  ext z
  rw [fderiv_quadraticPerturbation
    (hX.differentiable (by simp)).differentiableAt
    (hY.differentiable (by simp)).differentiableAt]
  rfl

theorem hasDerivAt_signedQuadraticArea
    {ρ : ℝ × ℝ → ℝ} {X Y : ℝ × ℝ → ℝ × ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    HasDerivAt (fun r : ℝ =>
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        ρ (quadraticPerturbation X Y r p) *
          planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p))
      (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        fderiv ℝ (fun q => ρ q * (X q).1) p (1, 0) +
          fderiv ℝ (fun q => ρ q * (X q).2) p (0, 1)) 0 := by
  apply hasDerivAt_plane_setIntegral_of_contDiff_of_pointwise
    ((contDiff_weightedJacobian_quadraticPerturbation hρ hX hY).of_le (by simp))
    isCompact_diskDomain
  intro p hp
  rw [weighted_divergence_eq (hρ.differentiable (by simp)).differentiableAt
    (hX.differentiable (by simp)).differentiableAt]
  exact hasDerivAt_weightedJacobian_quadraticPerturbation
    (hρ.differentiable (by simp)).differentiableAt
    (hX.differentiable (by simp)).differentiableAt
    (hY.differentiable (by simp)).differentiableAt

theorem quadraticPerturbation_eventually_mapsTo
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : Continuous X) (hY : Continuous Y)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hDU : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      quadraticPerturbation X Y r p ∈ U := by
  have hφ : Continuous (fun z : ℝ × (ℝ × ℝ) => quadraticPerturbation X Y z.1 z.2) := by
    dsimp [quadraticPerturbation]
    fun_prop
  apply isCompact_diskDomain.eventually_forall_of_forall_eventually
  intro p hp
  exact (hU.preimage hφ).mem_nhds (by simpa [quadraticPerturbation] using hDU hp)

theorem jacobian_quadraticPerturbation_eventually_pos
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      0 < planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p) := by
  have hJ : Continuous (fun z : ℝ × (ℝ × ℝ) =>
      planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y z.1) z.2)) := by
    simpa only [one_mul] using
      (contDiff_weightedJacobian_quadraticPerturbation (ρ := fun _ => 1)
        contDiff_const hX hY).continuous
  apply isCompact_diskDomain.eventually_forall_of_forall_eventually
  intro p hp
  refine Filter.mem_of_superset ((isOpen_Ioi (a := (0 : ℝ))).preimage hJ |>.mem_nhds ?_)
    (fun z hz => hz)
  simp [Set.mem_preimage, Set.mem_Ioi, fderiv_quadraticPerturbation (hX.differentiable (by simp)).differentiableAt
    (hY.differentiable (by simp)).differentiableAt, planarLinearJacobian]

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

theorem exists_smooth_disk_density_neighborhood
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    let ρ := fun p => Real.exp (2 * u (F p)) * Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      U ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} ∧
      (∀ p ∈ U, Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)) ∧
      ∃ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ p ∈ U, a p = ρ p := by
  intro ρ
  obtain ⟨U, hU, hDU, hU2, _, hdU⟩ := (IsEmbeddedDisk.exists_regular_neighborhood (hF := hF)) g hg hdim
  have hA := (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).contDiffOn.mono hU2
  have hB := (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).contDiffOn.mono hU2
  have hC := (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).contDiffOn.mono hU2
  have huF : ContDiffOn ℝ ∞ (fun p => u (F p)) U :=
    (hu.comp_contMDiffOn hF.1).contDiffOn.mono hU2
  have hρ : ContDiffOn ℝ ∞ ρ U := ((contDiffOn_const.mul huF).exp).mul
    (((hA.mul hC).sub (hB.pow 2)).sqrt
      (fun p hp => (gram_det_pos_of_injective g _ (hdU p hp)).ne'))
  obtain ⟨a, ha, hae⟩ := exists_contDiff_vector_extension_near_closed
    isCompact_diskDomain.isClosed hU hDU hρ
  refine ⟨U ∩ interior {p | a p = ρ p}, hU.inter isOpen_interior, ?_,
    fun p hp => hU2 hp.1, fun p hp => hdU p hp.1, a, ha,
    fun p hp => interior_subset (s := {q | a q = ρ q}) hp.2⟩
  intro p hp
  exact ⟨hDU hp, mem_interior_iff_mem_nhds.mpr (hae p hp)⟩

theorem hasDerivAt_diskArea_quadraticPerturbation
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    let ρ := fun p => Real.exp (2 * u (F p)) * Real.sqrt
      (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
        diskGram g F p (1, 0) (0, 1) ^ 2)
    HasDerivAt (fun r => diskArea g u (F ∘ quadraticPerturbation X Y r))
      (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        fderiv ℝ (fun q => ρ q * (X q).1) p (1, 0) +
          fderiv ℝ (fun q => ρ q * (X q).2) p (0, 1)) 0 := by
  intro ρ
  obtain ⟨U, hU, hDU, hU2, hdU, a, ha, hae⟩ :=
    exists_smooth_disk_density_neighborhood g hg hdim hF hu
  have hmap := quadraticPerturbation_eventually_mapsTo hX.continuous hY.continuous hU hDU
  have hpos := jacobian_quadraticPerturbation_eventually_pos hX hY
  have heq : (fun r => diskArea g u (F ∘ quadraticPerturbation X Y r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        a (quadraticPerturbation X Y r p) *
          planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p)) := by
    filter_upwards [hmap, hpos] with r hr hJ
    unfold diskArea
    apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
    intro p hp
    have hrp := hr p hp
    have hFo : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have hFd := (hF.1.contMDiffAt (hFo.mem_nhds (hU2 hrp))).mdifferentiableAt (by simp)
    have hφ : ContDiff ℝ ∞ (quadraticPerturbation X Y r) := by
      change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p + r • X p + (r ^ 2 / 2) • Y p)
      fun_prop
    dsimp only
    rw [disk_density_comp g hFd (hφ.differentiable (by simp)).differentiableAt (hdU _ hrp),
      hae _ hrp]
    have hj := hJ p hp
    dsimp [planarLinearJacobian] at hj
    rw [abs_of_pos hj]
    dsimp [planarLinearJacobian]
    ring
  have hd := (hasDerivAt_signedQuadraticArea ha hX hY).congr_of_eventuallyEq heq
  convert hd using 1
  apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
  intro p hp
  have h1 : (fun q => a q * (X q).1) =ᶠ[𝓝 p] (fun q => ρ q * (X q).1) := by
    filter_upwards [hU.mem_nhds (hDU hp)] with q hq
    rw [hae q hq]
  have h2 : (fun q => a q * (X q).2) =ᶠ[𝓝 p] (fun q => ρ q * (X q).2) := by
    filter_upwards [hU.mem_nhds (hDU hp)] with q hq
    rw [hae q hq]
  dsimp only
  rw [h1.fderiv_eq (𝕜 := ℝ), h2.fderiv_eq (𝕜 := ℝ)]

theorem hasDerivAt_diskArea_normal
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hflux : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
      (Real.exp (2 * u (F p)) * Real.sqrt
        (diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
          diskGram g F p (1, 0) (0, 1) ^ 2)) * ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.exp (u (F p)) * Real.sqrt (diskGram g F p (-p.2, p.1) (-p.2, p.1))) :
    HasDerivAt (fun r => diskArea g u (F ∘ quadraticPerturbation X Y r))
      (diskLength g u F) 0 := by
  have hd := hasDerivAt_diskArea_quadraticPerturbation g hg hdim hF hu hX hY
  have he := conformal_disk_normal_flux_integral g hg hdim hF hu hX hflux
  simpa only [he] using hd

end Manifold

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
