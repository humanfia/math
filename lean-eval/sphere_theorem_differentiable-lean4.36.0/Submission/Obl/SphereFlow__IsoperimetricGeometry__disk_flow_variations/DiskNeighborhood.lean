import Mathlib
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskFrame

open Set Filter Metric
open scoped Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

/-- Local injectivity and injectivity on a compact set extend to one open
neighborhood of that set. This prevents distant points of a slightly enlarged
parameter disk from colliding. -/
theorem exists_injective_open_neighborhood
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ∀ x ∈ K, ContinuousAt f x)
    (hinj : InjOn f K)
    (hlocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let G := {p : X × X | f p.1 = f p.2 → p.1 = p.2}
  have hKG : K ×ˢ K ⊆ interior G := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hiU⟩ := hlocal x hx
      filter_upwards [continuousAt_fst.preimage_mem_nhds hU,
        continuousAt_snd.preimage_mem_nhds hU] with p hp₁ hp₂
      exact fun heq => hiU hp₁ hp₂ heq
    · have hne : f x ≠ f y := fun heq => hxy (hinj hx hy heq)
      have hcont₁ : ContinuousAt (fun p : X × X => f p.1) (x, y) :=
        (hf x hx).comp continuousAt_fst
      have hcont₂ : ContinuousAt (fun p : X × X => f p.2) (x, y) :=
        (hf y hy).comp continuousAt_snd
      filter_upwards [(hcont₁.ne_iff_eventually_ne hcont₂).mp hne] with p hp
      exact fun heq => False.elim (hp heq)
  obtain ⟨ε, hε, hεG⟩ := (hK.prod hK).exists_thickening_subset_open isOpen_interior hKG
  refine ⟨thickening ε K, isOpen_thickening, self_subset_thickening hε _, ?_⟩
  intro x hx y hy heq
  obtain ⟨x₀, hx₀, hxx₀⟩ := mem_thickening_iff.mp hx
  obtain ⟨y₀, hy₀, hyy₀⟩ := mem_thickening_iff.mp hy
  have hp : (x, y) ∈ thickening ε (K ×ˢ K) := by
    apply mem_thickening_iff.mpr
    refine ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, ?_⟩
    simpa only [Prod.dist_eq] using max_lt hxx₀ hyy₀
  exact interior_subset (hεG hp) heq

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary inverse function theorem, applied in the target chart,
gives local injectivity for a nonsingular two-dimensional disk map. -/
theorem locally_injective_of_disk_derivative (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hF : ContMDiffAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F p)
    (hderiv : Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p)) :
    ∃ U ∈ 𝓝 p, InjOn F U := by
  let J := modelWithCornersSelf ℝ (ℝ × ℝ)
  let φ := writtenInExtChartAt J I p F
  let L : (ℝ × ℝ) →L[ℝ] E := (tangentSpaceCastModel I (F p)) ∘L
    mfderiv J I F p ∘L (tangentSpaceCastModel J p).symm
  have hm : MDifferentiableAt J I F p := hF.mdifferentiableAt (by simp)
  have hφ : ContDiffAt ℝ ∞ φ p := by
    simpa [φ, J, writtenInExtChartAt, mfld_simps, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp hF).2
  have hφ' : HasFDerivAt φ L p := by
    simpa [φ, L, J, writtenInExtChartAt, mfld_simps] using hm.hasMFDerivAt.2
  have hL : Function.Injective L := (tangentSpaceCastModel I (F p)).injective.comp
    (hderiv.comp (tangentSpaceCastModel J p).symm.injective)
  have hdim' : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by simp [hdim]
  have hbij : Function.Bijective L :=
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hL⟩
  let e : (ℝ × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hs : HasStrictFDerivAt φ (e : (ℝ × ℝ) →L[ℝ] E) p :=
    hφ.hasStrictFDerivAt' hφ' (by simp)
  let Ψ := hs.toOpenPartialHomeomorph φ
  refine ⟨Ψ.source, Ψ.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy hxy
  apply Ψ.injOn hx hy
  change φ x = φ y
  simp [φ, J, writtenInExtChartAt, mfld_simps, hxy]

theorem IsEmbeddedDisk.exists_injective_neighborhood [T2Space M]
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      U ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} ∧ InjOn F U := by
  have hU : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hs (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
      ContMDiffAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F p :=
    hF.1.contMDiffAt (hU.mem_nhds (by change p.1 ^ 2 + p.2 ^ 2 < 2; linarith))
  obtain ⟨V, hVo, hDV, hiV⟩ := exists_injective_open_neighborhood isCompact_diskDomain
    (fun p hp => (hs p hp).continuousAt) hF.2.1
    (fun p hp => locally_injective_of_disk_derivative hdim (hs p hp) (hF.2.2 p hp))
  refine ⟨V ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}, hVo.inter hU, ?_,
    inter_subset_right, hiV.mono inter_subset_left⟩
  intro p hp
  refine ⟨hDV hp, ?_⟩
  change p.1 ^ 2 + p.2 ^ 2 < 2
  exact lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num)

set_option backward.isDefEq.respectTransparency false in
lemma disk_mfderiv_injective_of_gram
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p : ℝ × ℝ)
    (hA : 0 < diskGram g F p (1, 0) (1, 0))
    (hdet : 0 < diskGram g F p (1, 0) (1, 0) * diskGram g F p (0, 1) (0, 1) -
      diskGram g F p (1, 0) (0, 1) ^ 2) :
    Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p) := by
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (F p) :=
    mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p
  change Function.Injective L
  intro v w hvw
  by_contra hne
  have hzero : L (v - w) = 0 := by rw [L.map_sub, hvw, sub_self]
  have hcoord : (v - w).1 ≠ 0 ∨ (v - w).2 ≠ 0 := by
    by_contra! hz
    apply hne
    exact sub_eq_zero.mp (Prod.ext hz.1 hz.2)
  have hpos := positive_quadratic_of_principal_minors hA hdet hcoord
  rw [← diskGram_expand g F p (v - w)] at hpos
  change 0 < g.inner (F p) (L (v - w)) (L (v - w)) at hpos
  simp [hzero] at hpos

/-- Every frozen embedded disk has an open neighborhood on which it is still
injective and nonsingular. Both inward and outward boundary variations can
therefore be made in the same parameter chart. -/
theorem IsEmbeddedDisk.exists_regular_neighborhood [T2Space M] [IsManifold I ∞ M]
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      U ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} ∧ InjOn F U ∧
      ∀ p ∈ U, Function.Injective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F p) := by
  let A := fun p => diskGram g F p (1, 0) (1, 0)
  let B := fun p => diskGram g F p (1, 0) (0, 1)
  let C := fun p => diskGram g F p (0, 1) (0, 1)
  let P := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2 ∧ 0 < A p ∧ 0 < A p * C p - B p ^ 2}
  have hUo : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hA := (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).continuousOn
  have hB := (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).continuousOn
  have hC := (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).continuousOn
  have hDP : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ interior P := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    have hUp : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} ∈ 𝓝 p :=
      hUo.mem_nhds (lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num))
    have hAp : 0 < A p := diskGram_pos g hF hp (v := (1, 0)) (by norm_num)
    have hdet : 0 < A p * C p - B p ^ 2 :=
      gram_det_pos_of_injective g _ (hF.2.2 p hp)
    have hAn : {q | 0 < A q} ∈ 𝓝 p := (hA.continuousAt hUp).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hAp))
    have hdn : {q | 0 < A q * C q - B q ^ 2} ∈ 𝓝 p :=
      (((hA.mul hC).sub (hB.pow 2)).continuousAt hUp).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hdet))
    filter_upwards [hUp, hAn, hdn] with q hqU hqA hqd
    exact ⟨hqU, hqA, hqd⟩
  obtain ⟨V, hVo, hDV, hVU, hiV⟩ := (IsEmbeddedDisk.exists_injective_neighborhood (hF := hF)) hdim
  refine ⟨V ∩ interior P, hVo.inter isOpen_interior, ?_,
    fun p hp => hVU hp.1, hiV.mono inter_subset_left, ?_⟩
  · exact fun p hp => ⟨hDV hp, hDP hp⟩
  · intro p hp
    have hpP := interior_subset hp.2
    exact disk_mfderiv_injective_of_gram g F p hpP.2.1 hpP.2.2

end Manifold

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
