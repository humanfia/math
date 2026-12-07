import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.PlanarMetric

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

lemma eventually_smul_mem_of_compact {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K U : Set P} (hK : IsCompact K) (hU : U ∈ 𝓝 (0 : P)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ K, r • p ∈ U := by
  apply hK.eventually_forall_of_forall_eventually
  intro p _
  have hc : ContinuousAt (fun q : ℝ × P => q.1 • q.2) (0, p) :=
    continuous_fst.continuousAt.smul continuous_snd.continuousAt
  apply hc.eventually
  simpa only [zero_smul] using (show ∀ᶠ y in 𝓝 (0 : P), y ∈ U from hU)

lemma norm_le_two_of_sq_add_le_two {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 2) :
    ‖p‖ ≤ 2 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma circle_mem_unitDisk (θ : ℝ) : circle θ ∈ unitDisk := by
  simp only [unitDisk, circle, mem_ofPred_eq]
  rw [Real.cos_sq_add_sin_sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def diskGram (g : RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p a b : ℝ × ℝ) : ℝ :=
  g.inner (F p) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p a) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p b)

def diskArea (g : RiemannianMetric (TangentSpace I : M → Type _)) (F : ℝ × ℝ → M) : ℝ :=
  ∫ p in unitDisk, Real.sqrt (diskGram g F p e₁ e₁ * diskGram g F p e₂ e₂ -
    diskGram g F p e₁ e₂ ^ 2)

def diskLength (g : RiemannianMetric (TangentSpace I : M → Type _)) (F : ℝ × ℝ → M) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.sqrt (diskGram g F (circle θ) (circleTangent θ) (circleTangent θ))

def DiskComparison (g : RiemannianMetric (TangentSpace I : M → Type _)) (k z : ℝ) : Prop :=
  ∀ F : ℝ × ℝ → M,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F {p | p.1 ^ 2 + p.2 ^ 2 < 2} →
    InjOn F unitDisk →
    (∀ p ∈ unitDisk, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p)) →
    16 * Real.pi ^ 2 / k * rosenauProfile z (k * diskArea g F / (4 * Real.pi)) ≤
      diskLength g F ^ 2

def scaledDisk (F : ℝ × ℝ → M) (r : ℝ) (p : ℝ × ℝ) : M := F (r • p)

lemma mfderiv_scaledDisk {F : ℝ × ℝ → M} (r : ℝ) (p : ℝ × ℝ)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F (r • p)) (a : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (scaledDisk F r) p a =
      r • mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) a := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => r • p)
      (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := (hasFDerivAt_id p).const_smul r
  have hh := mfderiv_comp_apply p hF hd.differentiableAt.mdifferentiableAt a
  rw [mfderiv_eq_fderiv, hd.fderiv] at hh
  change mfderiv 𝓘(ℝ, ℝ × ℝ) I (scaledDisk F r) p a =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) (r • a) at hh
  simpa only [map_smul] using hh

lemma diskGram_scaledDisk (g : RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} (r : ℝ) (p : ℝ × ℝ)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I F (r • p)) (a b : ℝ × ℝ) :
    diskGram g (scaledDisk F r) p a b = r ^ 2 * diskGram g F (r • p) a b := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  unfold diskGram
  rw [mfderiv_scaledDisk r p hF, mfderiv_scaledDisk r p hF]
  change g.inner (F (r • p)) (r • mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) a)
    (r • mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) b) =
      r ^ 2 * g.inner (F (r • p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) a)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r • p) b)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

lemma diskGram_pair_expand (g : RiemannianMetric (TangentSpace I : M → Type _))
    (F : ℝ × ℝ → M) (p v : ℝ × ℝ) :
    diskGram g F p v v = diskGram g F p e₁ e₁ * v.1 ^ 2 +
      2 * diskGram g F p e₁ e₂ * (v.1 * v.2) + diskGram g F p e₂ e₂ * v.2 ^ 2 := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let D : (ℝ × ℝ) →L[ℝ] TangentSpace I (F p) :=
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap
  let B := (g.inner (F p)).bilinearComp D D
  have hs : B e₂ e₁ = B e₁ e₂ := g.symm _ _ _
  change B v v = B e₁ e₁ * v.1 ^ 2 + 2 * B e₁ e₂ * (v.1 * v.2) + B e₂ e₂ * v.2 ^ 2
  rw [bilinear_pair_expand, hs]
  ring

lemma scaledDisk_smooth {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U) {r : ℝ}
    (hr : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 2 → r • p ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (scaledDisk F r) {p | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => r • p) := by fun_prop
  change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (F ∘ (fun p => r • p)) _
  apply hF.comp hs.contMDiff.contMDiffOn
  intro p hp
  exact hr p (le_of_lt hp)

lemma scaledDisk_injective {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hF : InjOn F U)
    {r : ℝ} (hr₀ : r ≠ 0) (hr : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 2 → r • p ∈ U) :
    InjOn (scaledDisk F r) unitDisk := by
  intro p hp q hq he
  apply smul_right_injective (M := ℝ × ℝ) hr₀
  exact hF (hr p (le_trans hp (by norm_num))) (hr q (le_trans hq (by norm_num))) he

lemma scaledDisk_deriv_injective {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U)
    (hD : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p))
    {r : ℝ} (hr₀ : r ≠ 0) (hr : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 2 → r • p ∈ U) :
    ∀ p ∈ unitDisk, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (scaledDisk F r) p) := by
  intro p hp a b hab
  have hpr := hr p (le_trans hp (by norm_num))
  have hd := (hF.contMDiffAt (hU.mem_nhds hpr)).mdifferentiableAt (by simp)
  rw [mfderiv_scaledDisk r p hd, mfderiv_scaledDisk r p hd] at hab
  exact hD _ hpr (smul_right_injective _ hr₀ hab)

lemma diskArea_scaledDisk (g : RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U) (J : PlanarMetricJet)
    (h₁₁ : ∀ p ∈ U, diskGram g F p e₁ e₁ = J.g₁₁ p)
    (h₁₂ : ∀ p ∈ U, diskGram g F p e₁ e₂ = J.g₁₂ p)
    (h₂₂ : ∀ p ∈ U, diskGram g F p e₂ e₂ = J.g₂₂ p)
    {r : ℝ} (hr : ∀ p ∈ unitDisk, r • p ∈ U) :
    diskArea g (scaledDisk F r) = r ^ 2 * J.reducedArea r := by
  rw [diskArea, PlanarMetricJet.reducedArea, ← integral_const_mul]
  apply setIntegral_congr_fun unitDisk_isClosed.measurableSet
  intro p hp
  dsimp only
  have hpr := hr p hp
  have hd := (hF.contMDiffAt (hU.mem_nhds hpr)).mdifferentiableAt (by simp)
  rw [diskGram_scaledDisk g r p hd, diskGram_scaledDisk g r p hd, diskGram_scaledDisk g r p hd,
    h₁₁ _ hpr, h₁₂ _ hpr, h₂₂ _ hpr]
  change Real.sqrt ((r ^ 2 * J.g₁₁ (r • p)) * (r ^ 2 * J.g₂₂ (r • p)) -
    (r ^ 2 * J.g₁₂ (r • p)) ^ 2) =
      r ^ 2 * Real.sqrt (J.g₁₁ (r • p) * J.g₂₂ (r • p) - J.g₁₂ (r • p) ^ 2)
  rw [show (r ^ 2 * J.g₁₁ (r • p)) * (r ^ 2 * J.g₂₂ (r • p)) -
    (r ^ 2 * J.g₁₂ (r • p)) ^ 2 =
      (r ^ 2) ^ 2 * (J.g₁₁ (r • p) * J.g₂₂ (r • p) - J.g₁₂ (r • p) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg r)]

lemma diskLength_scaledDisk (g : RiemannianMetric (TangentSpace I : M → Type _))
    {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U) (J : PlanarMetricJet)
    (h₁₁ : ∀ p ∈ U, diskGram g F p e₁ e₁ = J.g₁₁ p)
    (h₁₂ : ∀ p ∈ U, diskGram g F p e₁ e₂ = J.g₁₂ p)
    (h₂₂ : ∀ p ∈ U, diskGram g F p e₂ e₂ = J.g₂₂ p)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : ∀ p ∈ unitDisk, r • p ∈ U) :
    diskLength g (scaledDisk F r) = r * J.reducedLength r := by
  rw [diskLength, PlanarMetricJet.reducedLength, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have hpr := hr (circle θ) (circle_mem_unitDisk θ)
  have hd := (hF.contMDiffAt (hU.mem_nhds hpr)).mdifferentiableAt (by simp)
  rw [diskGram_scaledDisk g r (circle θ) hd, diskGram_pair_expand,
    h₁₁ _ hpr, h₁₂ _ hpr, h₂₂ _ hpr, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr₀]
  congr 1
  unfold PlanarMetricJet.lengthFamily circleTangent
  congr 1
  ring

/-- A first-order normal patch suffices for extracting curvature from the
comparison; all maps used below are scaled restrictions of this one patch. -/
theorem curvature_le_of_normal_patch
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {k z : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hc : DiskComparison g k z)
    {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ F U) (hi : InjOn F U)
    (hD : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F p))
    (J : PlanarMetricJet)
    (h₁₁ : ∀ p ∈ U, diskGram g F p e₁ e₁ = J.g₁₁ p)
    (h₁₂ : ∀ p ∈ U, diskGram g F p e₁ e₂ = J.g₁₂ p)
    (h₂₂ : ∀ p ∈ U, diskGram g F p e₂ e₂ = J.g₂₂ p) :
    J.curvature ≤ k * (z * Real.cosh z / Real.sinh z) := by
  have hsmall := eventually_smul_mem_of_compact (isCompact_closedBall (0 : ℝ × ℝ) 2)
    (hU.mem_nhds h0)
  apply J.curvature_le_of_comparison hk hz
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrpos
  have hm : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 2 → r • p ∈ U := by
    intro p hp
    apply hr p
    simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_two_of_sq_add_le_two hp
  have hm₁ : ∀ p ∈ unitDisk, r • p ∈ U := fun p hp => hm p (le_trans hp (by norm_num))
  have hh := hc (scaledDisk F r) (scaledDisk_smooth hF hm)
    (scaledDisk_injective hi (ne_of_gt hrpos) hm)
    (scaledDisk_deriv_injective hU hF hD (ne_of_gt hrpos) hm)
  rwa [diskArea_scaledDisk g hU hF J h₁₁ h₁₂ h₂₂ hm₁,
    diskLength_scaledDisk g hU hF J h₁₁ h₁₂ h₂₂ (le_of_lt hrpos) hm₁] at hh

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
