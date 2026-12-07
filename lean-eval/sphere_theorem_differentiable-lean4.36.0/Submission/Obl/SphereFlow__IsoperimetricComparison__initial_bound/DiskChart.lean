import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CompactExtension
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Disks
import Submission.Obl.constant_curvature_sphere.InverseFunction

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Compress the ambient vector space into a prescribed neighborhood without
changing the identity map near its center. -/
theorem exists_smooth_compression {U : Set V} (hU : IsOpen U) {p : V} (hp : p ∈ U) :
    ∃ ψ : V → V, ContDiff ℝ ∞ ψ ∧ ψ =ᶠ[𝓝 p] id ∧ ∀ x, ψ x ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨ρ, hρ, hρrange, hsupp, hone⟩ := exists_smooth_cutoff_near_compact
    (n := (⊤ : ℕ∞)) isCompact_singleton isOpen_ball
    (show ({p} : Set V) ⊆ ball p r by simpa only [singleton_subset_iff] using mem_ball_self hr)
  let ψ : V → V := fun x => p + ρ x • (x - p)
  refine ⟨ψ, contDiff_const.add (hρ.smul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · filter_upwards [hone p (mem_singleton p)] with x hx
    simp [ψ, hx]
  · intro x
    by_cases hx : ρ x = 0
    · simpa [ψ, hx] using hp
    · have hxball : x ∈ ball p r := hsupp (subset_tsupport ρ (Function.mem_support.mpr hx))
      have hρx := hρrange (mem_range_self x)
      apply hball
      rw [mem_ball, dist_eq_norm]
      change ‖p + ρ x • (x - p) - p‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρx.1]
      exact (mul_le_mul_of_nonneg_right hρx.2 (norm_nonneg (x - p))).trans_lt
        (by simpa only [one_mul, ← dist_eq_norm] using mem_ball.mp hxball)

variable [CompleteSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- The inverse-function result applies to a map smooth only on an open
neighborhood, as in the embedded-disk hypothesis. -/
theorem local_diffeomorph_of_regular_on {F : V → M} {U : Set V}
    (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ, V) I ∞ F U) {p : V} (hp : p ∈ U)
    (hd : (mfderiv 𝓘(ℝ, V) I F p).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ F p := by
  obtain ⟨ψ, hψ, heψ, hψU⟩ := exists_smooth_compression hU hp
  have hg : ContMDiff 𝓘(ℝ, V) I ∞ (F ∘ ψ) :=
    hF.comp_contMDiff hψ.contMDiff hψU
  have he : F ∘ ψ =ᶠ[𝓝 p] F := by
    filter_upwards [heψ] with q hq
    simp only [Function.comp_apply, hq, id_eq]
  have hdg : (mfderiv 𝓘(ℝ, V) I (F ∘ ψ) p).IsInvertible := by
    rwa [he.mfderiv_eq]
  exact Submission.Obl.constant_curvature_sphere.isLocalDiffeomorphAt_congr
    (Submission.Obl.constant_curvature_sphere.isLocalDiffeomorphAt_of_invertible_mfderiv
      hg p hdg) he

lemma isOpen_localDiffeomorph_locus (F : V → M) :
    IsOpen {p | IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ F p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨φ, hp, he⟩
  exact mem_of_superset (φ.open_source.mem_nhds hp) (fun q hq => ⟨φ, hq, he⟩)

theorem disk_local_diffeomorph (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) {p : ℝ × ℝ} (hp : p ∈ parameterDisk) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ F p := by
  have hinj := hF.2.2 p hp
  have hdimeq : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) =
      Module.finrank ℝ (TangentSpace I (F p)) := by
    change Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E
    simpa using hdim.symm
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mp hinj⟩
  exact local_diffeomorph_of_regular_on isOpen_parameterNeighborhood hF.1
    (parameterDisk_subset_neighborhood hp)
    ⟨(LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p).toLinearMap hbij).toContinuousLinearEquiv,
      rfl⟩

/-- An admissible closed disk extends to an injective local diffeomorphism on
an open neighborhood of the whole closed disk. -/
theorem exists_disk_chart_neighborhood [T2Space M] (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ parameterDisk ⊆ U ∧ U ⊆ parameterNeighborhood ∧
      InjOn F U ∧ IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U := by
  have hl (p : ℝ × ℝ) (hp : p ∈ parameterDisk) := disk_local_diffeomorph hdim hF hp
  obtain ⟨V, hVo, hDV, hVi⟩ := hF.2.1.exists_isOpen_superset isCompact_parameterDisk
    (fun p hp => (hl p hp).contMDiffAt.continuousAt) (fun p hp => by
      obtain ⟨φ, hpφ, he⟩ := hl p hp
      refine ⟨φ.source, φ.open_source.mem_nhds hpφ, ?_⟩
      intro a ha b hb hab
      apply φ.toPartialEquiv.injOn ha hb
      rwa [← he ha, ← he hb])
  let U := (V ∩ {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ F p}) ∩ parameterNeighborhood
  refine ⟨U, (hVo.inter (isOpen_localDiffeomorph_locus F)).inter isOpen_parameterNeighborhood,
    ?_, inter_subset_right, hVi.mono (inter_subset_left.trans inter_subset_left), ?_⟩
  · intro p hp
    exact ⟨⟨hDV hp, hl p hp⟩, parameterDisk_subset_neighborhood hp⟩
  · intro p
    exact p.property.1.2

/-- An injective local diffeomorphism on an open set supplies a single smooth
partial chart on that set. -/
theorem exists_partialDiffeomorph_of_injective {F : V → M} {U : Set V}
    (hU : IsOpen U) (hi : InjOn F U) (hF : IsLocalDiffeomorphOn 𝓘(ℝ, V) I ∞ F U) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞,
      (φ : V → M) = F ∧ φ.source = U := by
  have hlr : IsLocalHomeomorph (U.domRestrict F) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hF.isLocalHomeomorphOn.comp
        hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property))
  let e : OpenPartialHomeomorph V M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    hi.toPartialEquiv hF.contMDiffOn.continuousOn hlr.isOpenMap hU
  have hes : e.source = U := rfl
  have hef : (e : V → M) = F := rfl
  have hs : ContMDiffOn I 𝓘(ℝ, V) ∞ e.symm e.target := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    have hFx : F x = y := e.right_inv hy
    have hl := hF ⟨x, hx⟩
    have hli : ContMDiffAt I 𝓘(ℝ, V) ∞ hl.localInverse y := by
      simpa only [hFx] using hl.contMDiffAt_localInverse
    have hlx : hl.localInverse y = x := by
      rw [← hFx]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hls : hl.localInverse.source ∈ 𝓝 y := by
      rw [← hFx]
      exact hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    have hUinv : ∀ᶠ z in 𝓝 y, hl.localInverse z ∈ U :=
      hli.continuousAt.preimage_mem_nhds (by simpa only [hlx] using hU.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hli.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy, hls, hUinv] with z hz hzs hzU
    apply hi (e.map_target hz) hzU
    exact (e.right_inv hz).trans (hl.localInverse_right_inv hzs).symm
  exact ⟨{ e with contMDiffOn_toFun := hF.contMDiffOn, contMDiffOn_invFun := hs }, rfl, rfl⟩

theorem exists_disk_partialDiffeomorph [T2Space M] (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞,
      (φ : (ℝ × ℝ) → M) = F ∧ parameterDisk ⊆ φ.source ∧
      φ.source ⊆ parameterNeighborhood := by
  obtain ⟨U, hU, hDU, hUN, hi, hl⟩ := exists_disk_chart_neighborhood hdim hF
  obtain ⟨φ, he, hs⟩ := exists_partialDiffeomorph_of_injective hU hi hl
  exact ⟨φ, he, hs ▸ hDU, hs ▸ hUN⟩

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
