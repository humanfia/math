-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity.FourierProduct

/-! # Freezing smooth principal coefficients on a small coordinate ball -/

noncomputable section
namespace Submission.Lib.FourierEllipticRegularity

open Set Filter Function MeasureTheory Module FourierTransform
open scoped Topology SchwartzMap ContDiff

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_partial_iteratedFDeriv (b : ℝ → V → F)
    (hb : ContDiff ℝ ∞ (uncurry b)) (n : ℕ) :
    Continuous fun p : ℝ × V ↦ iteratedFDeriv ℝ n (b p.1) p.2 := by
  let j := ContinuousLinearMap.inr ℝ ℝ V
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin n ↦ j)
  have h := L.continuous.comp (hb.continuous_iteratedFDeriv (m := n) (by simp))
  apply h.congr
  rintro ⟨r, x⟩
  let f := fun y : ℝ × V ↦ uncurry b ((r,0) + y)
  have hf : ContDiff ℝ ∞ f := hb.comp (contDiff_const.add contDiff_id)
  have hder := j.iteratedFDeriv_comp_right hf x (i := n) (by simp)
  have he : f ∘ j = b r := by ext; simp [f, j, uncurry]
  rw [he] at hder
  dsimp [f] at hder
  rw [iteratedFDeriv_comp_add_left] at hder
  simpa [L, j] using hder.symm

/-- For a jointly smooth family with supports in one compact set, convergence
to the zero slice holds in the Schwartz topology. -/
theorem tendsto_schwartz_slice (b : ℝ → 𝓢(V, F)) {K : Set V} (hK : IsCompact K)
    (hs : ∀ r, tsupport (b r) ⊆ K) (hb : ContDiff ℝ ∞ (fun p : ℝ × V ↦ b p.1 p.2))
    (h₀ : b 0 = 0) : Tendsto b (𝓝 0) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ V F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  let f (p : ℝ × V) := ‖p.2‖^k * ‖iteratedFDeriv ℝ n (b p.1) p.2‖
  have hf : Continuous f := (continuous_snd.norm.pow _).mul
    (continuous_partial_iteratedFDeriv (fun r ↦ ⇑(b r)) hb n).norm
  obtain ⟨U, W, hU, _, hU₀, hKW, hull⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    hK (isOpen_lt hf (continuous_const (y := ε/2))) (fun p hp ↦ by
      have hp₀ : p.1 = 0 := hp.1
      change f p < ε / 2
      simpa [f, hp₀, h₀] using half_pos hε)
  filter_upwards [hU.mem_nhds (hU₀ (mem_singleton _))] with r hr
  simp only [sub_zero]
  change SchwartzMap.seminorm ℝ k n (b r) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (b r) (half_pos hε).le (fun x ↦ ?_))
    (half_lt_self hε)
  by_cases hx : x ∈ K
  · have ht : f (r,x) < ε/2 := hull ⟨hr, hKW hx⟩
    exact ht.le
  · have hz : iteratedFDeriv ℝ n (b r) x = 0 :=
      notMem_support.mp fun h ↦ hx (hs r (support_iteratedFDeriv_subset n h))
    simpa only [hz, norm_zero, mul_zero] using (half_pos hε).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem tendsto_moment {ι : Type*} {l : Filter ι} {b : ι → 𝓢(V, G)}
    (hb : Tendsto b l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i ↦ ∫ ξ, ‖ξ‖^n * ‖b i ξ‖) l (𝓝 0) := by
  have h (a : ℕ) : Tendsto (fun i ↦ SchwartzMap.seminorm ℝ a 0 (b i)) l (𝓝 0) := by
    simpa [Function.comp_def] using (((schwartz_withSeminorms ℝ V G).continuous_seminorm (a,0)).tendsto 0).comp hb
  let μ := (volume : Measure V)
  let C := 2 ^ μ.integrablePower * (∫ x : V, (1 + ‖x‖) ^ (-(μ.integrablePower : ℝ)) ∂μ)
  apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    (g := fun i ↦ C * (SchwartzMap.seminorm ℝ 0 0 (b i) + SchwartzMap.seminorm ℝ (n+μ.integrablePower) 0 (b i)))
  · intro i
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ (b i) n 0
  · simpa using ((h 0).add (h (n+μ.integrablePower))).const_mul C

theorem tendsto_weighted_fourier_integral {ι : Type*} {l : Filter ι} {b : ι → 𝓢(V, G)}
    (hb : Tendsto b l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i ↦ ∫ ξ, ‖𝓕 (b i) ξ‖ * freqWeight 1 n ξ) l (𝓝 0) := by
  have hf : Tendsto (fun i ↦ 𝓕 (b i)) l (𝓝 (0 : 𝓢(V, G))) := by
    simpa [Function.comp_def] using ((FourierTransform.continuous_fourier (E := 𝓢(V,G))).tendsto 0).comp hb
  have h₀ : Tendsto (fun i ↦ ∫ ξ, ‖𝓕 (b i) ξ‖) l (𝓝 0) := by simpa using tendsto_moment hf 0
  let C := (2 : ℝ) ^ (n-1)
  apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) ((one_le_freqWeight zero_le_one _ _).trans' zero_le_one))
    (g := fun i ↦ C * ((∫ ξ, ‖𝓕 (b i) ξ‖) + ∫ ξ, ‖ξ‖^n * ‖𝓕 (b i) ξ‖))
  · intro i
    have hm := (𝓕 (b i)).integrable_pow_mul volume n
    rw [← integral_add (𝓕 (b i)).integrable.norm hm, ← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun ξ ↦ by dsimp [freqWeight]; positivity)
      (((𝓕 (b i)).integrable.norm.add hm).const_mul C) (Eventually.of_forall fun ξ ↦ ?_)
    have h := add_pow_le (zero_le_one : (0:ℝ) ≤ 1) (norm_nonneg ξ) n
    dsimp [freqWeight, C]
    simp only [one_pow, one_mul] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (𝓕 (b i) ξ))]
  · simpa using (h₀.add (tendsto_moment hf n)).const_mul C


/-- Every principal coefficient can be replaced near a point by its value
there plus a compactly supported error. One scale works for all the
coefficients, with arbitrarily small weighted Fourier L¹ error. -/
theorem freeze_coefficients {ι : Type*} [Finite ι] (A : ι → V → G)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (x₀ : V) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ b : ι → 𝓢(V,G),
      (∀ᶠ x in 𝓝 x₀, ∀ j, b j x = A j x - A j x₀) ∧
      ∀ j, (∫ ξ, ‖𝓕 (b j) ξ‖ * freqWeight ρ n ξ) < ε := by
  let χ : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  let k (j : ι) (ρ : ℝ) (x : V) := χ x • (A j (x₀ + ρ • x) - A j x₀)
  have hk (j) (ρ) : ContDiff ℝ ∞ (k j ρ) :=
    χ.contDiff.smul (((hA j).comp (contDiff_const.add (contDiff_const.smul contDiff_id))).sub contDiff_const)
  have hkc (j) (ρ) : HasCompactSupport (k j ρ) := χ.hasCompactSupport.smul_right
  let K (j : ι) (ρ : ℝ) := (hkc j ρ).toSchwartzMap (hk j ρ)
  have hlim (j) : Tendsto (K j) (𝓝 0) (𝓝 0) := by
    refine tendsto_schwartz_slice _ χ.hasCompactSupport (fun r ↦ tsupport_smul_subset_left _ _) ?_ ?_
    · exact (χ.contDiff.comp contDiff_snd).smul (((hA j).comp
        (contDiff_const.add (contDiff_fst.smul contDiff_snd))).sub contDiff_const)
    · ext x
      change χ x • (A j (x₀ + (0 : ℝ) • x) - A j x₀) = 0
      simp
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j, (∫ ξ, ‖𝓕 (K j ρ) ξ‖ * freqWeight 1 n ξ) < ε :=
    eventually_all.mpr fun j ↦ ((tendsto_weighted_fourier_integral (hlim j) n).eventually
      (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hall] with ρ hρ hr
  change 0 < ρ at hρ
  let q (x : V) := ρ⁻¹ • (x-x₀)
  have hq : ContDiff ℝ ∞ q := contDiff_const.smul (contDiff_id.sub contDiff_const)
  have hbc (j : ι) : HasCompactSupport (fun x ↦ K j ρ (q x)) := by
    change HasCompactSupport (fun x ↦ k j ρ (ρ⁻¹ • (x - x₀)))
    simp only [sub_eq_add_neg]
    exact (((hkc j ρ).comp_smul (inv_ne_zero hρ.ne')).comp_homeomorph (Homeomorph.addRight (-x₀)))
  let b (j : ι) : 𝓢(V,G) := (hbc j).toSchwartzMap (((K j ρ).smooth ⊤).comp hq)
  refine ⟨b, ?_, ?_⟩
  · have hq₀ : Tendsto q (𝓝 x₀) (𝓝 0) := by simpa [q] using hq.continuous.tendsto x₀
    filter_upwards [hq₀ (Metric.closedBall_mem_nhds (0 : V) χ.rIn_pos)] with x hx j
    change χ (q x) • (A j (x₀ + ρ • (ρ⁻¹ • (x-x₀))) - A j x₀) = _
    rw [χ.one_of_mem_closedBall hx, one_smul, smul_inv_smul₀ hρ.ne', add_sub_cancel]
  · intro j
    exact (integral_rescale_weight (K j ρ : V → G) x₀ hρ n).trans_lt (hr j)

end Submission.Lib.FourierEllipticRegularity
