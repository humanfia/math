import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskExtension

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

section Perturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma injective_id_add_of_opNorm_lt_one (L : V →L[ℝ] V) (hL : ‖L‖ < 1) :
    Function.Injective (fun x => x + L x) := by
  intro x y hxy
  have hz : (x - y) + L (x - y) = 0 := by
    rw [L.map_sub]
    calc
      _ = (x + L x) - (y + L y) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hn : ‖x - y‖ = ‖L (x - y)‖ := by
    calc
      _ = ‖-L (x - y)‖ := congrArg norm (eq_neg_of_add_eq_zero_left hz)
      _ = _ := norm_neg _
  have hbound := L.le_opNorm (x - y)
  have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma injOn_id_add_of_lipschitz_lt_one {S : Set V} {H : V → V} {C : ℝ}
    (hC : C < 1) (hH : ∀ x ∈ S, ∀ y ∈ S, ‖H x - H y‖ ≤ C * ‖x - y‖) :
    InjOn (fun x => x + H x) S := by
  intro x hx y hy hxy
  have hz : x - y = -(H x - H y) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (x + H x) - (y + H y) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hn : ‖x - y‖ = ‖H x - H y‖ := by
    rw [hz, norm_neg]
  have hbound := hH x hx y hy
  have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

noncomputable def quadraticPerturbation (X Y : V → V) (r : ℝ) (p : V) : V :=
  p + r • X p + (r ^ 2 / 2) • Y p

lemma quadraticPerturbation_dist_le {X Y : V → V} {r C : ℝ} {p : V}
    (hX : ‖X p‖ ≤ C) (hY : ‖Y p‖ ≤ C) :
    dist (quadraticPerturbation X Y r p) p ≤ |r| * C + r ^ 2 / 2 * C := by
  rw [dist_eq_norm]
  have heq : quadraticPerturbation X Y r p - p = r • X p + (r ^ 2 / 2) • Y p := by
    dsimp [quadraticPerturbation]
    abel
  rw [heq]
  calc
    _ ≤ ‖r • X p‖ + ‖(r ^ 2 / 2) • Y p‖ := norm_add_le _ _
    _ = |r| * ‖X p‖ + (r ^ 2 / 2) * ‖Y p‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hY (by positivity))

lemma quadraticPerturbation_injOn {X Y : V → V} {r C : ℝ} {S : Set V}
    (hX : ∀ x ∈ S, ∀ y ∈ S, ‖X x - X y‖ ≤ C * ‖x - y‖)
    (hY : ∀ x ∈ S, ∀ y ∈ S, ‖Y x - Y y‖ ≤ C * ‖x - y‖)
    (hsmall : |r| * C + r ^ 2 / 2 * C < 1) :
    InjOn (quadraticPerturbation X Y r) S := by
  have hbound : ∀ x ∈ S, ∀ y ∈ S,
      ‖(r • X x + (r ^ 2 / 2) • Y x) - (r • X y + (r ^ 2 / 2) • Y y)‖ ≤
        (|r| * C + r ^ 2 / 2 * C) * ‖x - y‖ := by
    intro x hx y hy
    have heq : (r • X x + (r ^ 2 / 2) • Y x) - (r • X y + (r ^ 2 / 2) • Y y) =
        r • (X x - X y) + (r ^ 2 / 2) • (Y x - Y y) := by module
    rw [heq]
    calc
      _ ≤ ‖r • (X x - X y)‖ + ‖(r ^ 2 / 2) • (Y x - Y y)‖ := norm_add_le _ _
      _ = |r| * ‖X x - X y‖ + (r ^ 2 / 2) * ‖Y x - Y y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2)]
      _ ≤ |r| * (C * ‖x - y‖) + (r ^ 2 / 2) * (C * ‖x - y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hX x hx y hy) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hY x hx y hy) (by positivity))
      _ = _ := by ring
  intro x hx y hy hxy
  exact injOn_id_add_of_lipschitz_lt_one hsmall hbound hx hy
    (by simpa only [quadraticPerturbation, add_assoc] using hxy)

lemma quadraticPerturbation_fderiv_injective {X Y : V → V} {r C : ℝ} {p : V}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (hdX : ‖fderiv ℝ X p‖ ≤ C) (hdY : ‖fderiv ℝ Y p‖ ≤ C)
    (hsmall : |r| * C + r ^ 2 / 2 * C < 1) :
    Function.Injective (fderiv ℝ (quadraticPerturbation X Y r) p) := by
  let L := r • fderiv ℝ X p + (r ^ 2 / 2) • fderiv ℝ Y p
  have hL : ‖L‖ < 1 := by
    apply lt_of_le_of_lt _ hsmall
    calc
      _ ≤ ‖r • fderiv ℝ X p‖ + ‖(r ^ 2 / 2) • fderiv ℝ Y p‖ := norm_add_le _ _
      _ = |r| * ‖fderiv ℝ X p‖ + (r ^ 2 / 2) * ‖fderiv ℝ Y p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdX (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hdY (by positivity))
  have hderiv := ((hasFDerivAt_id p).add (hX.hasFDerivAt.const_smul r)).add
    (hY.hasFDerivAt.const_smul (r ^ 2 / 2))
  change Function.Injective (fderiv ℝ (id + r • X + (r ^ 2 / 2) • Y) p)
  rw [hderiv.fderiv]
  change Function.Injective (fun v => v + r • fderiv ℝ X p v + (r ^ 2 / 2) • fderiv ℝ Y p v)
  simpa only [L, add_apply, smul_apply, add_assoc]
    using injective_id_add_of_opNorm_lt_one L hL

end Perturbation

/-- One uniform constant controls the values and derivatives of two smooth
parameter vector fields on the square containing the closed unit disk. -/
lemma exists_disk_perturbation_bound {X Y : (ℝ × ℝ) → (ℝ × ℝ)}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ closedBall (0 : ℝ × ℝ) 1,
      ‖X p‖ ≤ C ∧ ‖Y p‖ ≤ C ∧ ‖fderiv ℝ X p‖ ≤ C ∧ ‖fderiv ℝ Y p‖ ≤ C := by
  have hf : Continuous (fun p => ‖X p‖ + ‖Y p‖ + ‖fderiv ℝ X p‖ + ‖fderiv ℝ Y p‖) :=
    ((hX.continuous.norm.add hY.continuous.norm).add
      (hX.continuous_fderiv (by simp)).norm).add (hY.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro p hp
  have h := hC p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  have hmax : C ≤ max C 1 := le_max_left ..
  have hnX := norm_nonneg (X p)
  have hnY := norm_nonneg (Y p)
  have hndX := norm_nonneg (fderiv ℝ X p)
  have hndY := norm_nonneg (fderiv ℝ Y p)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma diskDomain_subset_closedBall :
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ closedBall (0 : ℝ × ℝ) 1 := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg p.2]
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg p.1]

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- Any two smooth parameter vector fields determine admissible first and second
order disk perturbations for all sufficiently small parameter values. -/
theorem IsEmbeddedDisk.quadraticPerturbation_eventually
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    (hFsmooth : ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F)
    {X Y : (ℝ × ℝ) → (ℝ × ℝ)} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ∀ᶠ r : ℝ in 𝓝 0, IsEmbeddedDisk I (F ∘ quadraticPerturbation X Y r) := by
  obtain ⟨U, hU, hDU, hUU, hinjU, hregU⟩ := (IsEmbeddedDisk.exists_regular_neighborhood (hF := hF)) g hg hdim
  obtain ⟨ε, hε, htU⟩ := isCompact_diskDomain.exists_thickening_subset_open hU hDU
  obtain ⟨C, hC, hbound⟩ := exists_disk_perturbation_bound hX hY
  have hdX : Differentiable ℝ X := hX.differentiable (by simp)
  have hdY : Differentiable ℝ Y := hY.differentiable (by simp)
  have hLX : ∀ x ∈ closedBall (0 : ℝ × ℝ) 1, ∀ y ∈ closedBall (0 : ℝ × ℝ) 1,
      ‖X x - X y‖ ≤ C * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : ℝ × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hdX p) (fun p hp => (hbound p hp).2.2.1) hy hx
  have hLY : ∀ x ∈ closedBall (0 : ℝ × ℝ) 1, ∀ y ∈ closedBall (0 : ℝ × ℝ) 1,
      ‖Y x - Y y‖ ≤ C * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : ℝ × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hdY p) (fun p hp => (hbound p hp).2.2.2) hy hx
  have hc : Continuous (fun r : ℝ => |r| * C + r ^ 2 / 2 * C) := by fun_prop
  have hsmall : {r : ℝ | |r| * C + r ^ 2 / 2 * C < min ε 1} ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds
      (show |(0 : ℝ)| * C + (0 : ℝ) ^ 2 / 2 * C < min ε 1 by simpa using lt_min hε zero_lt_one))
  filter_upwards [hsmall] with r hr
  have hrε : |r| * C + r ^ 2 / 2 * C < ε := lt_of_lt_of_le hr (min_le_left ..)
  have hr1 : |r| * C + r ^ 2 / 2 * C < 1 := lt_of_lt_of_le hr (min_le_right ..)
  have hκ : ContDiff ℝ ∞ (quadraticPerturbation X Y r) := by
    change ContDiff ℝ ∞ (fun p => p + r • X p + (r ^ 2 / 2) • Y p)
    fun_prop
  have himage : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → quadraticPerturbation X Y r p ∈ U := by
    intro p hp
    apply htU
    apply mem_thickening_iff.mpr
    refine ⟨p, hp, lt_of_le_of_lt ?_ hrε⟩
    exact quadraticPerturbation_dist_le (hbound p (diskDomain_subset_closedBall hp)).1
      (hbound p (diskDomain_subset_closedBall hp)).2.1
  refine ⟨(hFsmooth.comp hκ.contMDiff).contMDiffOn, ?_, ?_⟩
  · intro p hp q hq heq
    exact (quadraticPerturbation_injOn hLX hLY hr1)
      (diskDomain_subset_closedBall hp) (diskDomain_subset_closedBall hq)
      (hinjU (himage p hp) (himage q hq) heq)
  · intro p hp
    have hκdiff := (hκ.differentiable (by simp) p).mdifferentiableAt
    rw [mfderiv_comp p (hFsmooth.mdifferentiable (by simp) _) hκdiff]
    apply (hregU _ (himage p hp)).comp
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (quadraticPerturbation X Y r p)).symm.injective.comp
      ((quadraticPerturbation_fderiv_injective (hdX p) (hdY p)
        (hbound p (diskDomain_subset_closedBall hp)).2.2.1
        (hbound p (diskDomain_subset_closedBall hp)).2.2.2 hr1).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective)

end Manifold

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
