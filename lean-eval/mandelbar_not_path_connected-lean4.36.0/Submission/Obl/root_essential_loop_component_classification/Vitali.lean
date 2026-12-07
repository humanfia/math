import Submission.Port.RealIrreducible
import Mathlib

/-!
# A Vitali–Montel type convergence lemma

A uniformly bounded sequence of holomorphic functions on a connected open set `D` that
converges uniformly to a constant `z₀` on a set `S ⊆ D` having an accumulation point in `D`
converges to `z₀` uniformly on every compact subset of `D`.

Proof (no Arzelà–Ascoli needed): put `φ k = h k - z₀`, bounded by `M + ‖z₀‖`.
* Local lemma `vitali_local`: if every `φ k` is holomorphic on `closedBall q ρ` and bounded by
  `B` there, and `φ k → 0` pointwise on a set `T` accumulating at `q`, then `φ k → 0` uniformly
  on `ball q (ρ / 2)`. Expand `φ k` in its Cauchy power series at `q`
  (`vitali_hasSum`); the Cauchy estimates bound the `n`-th coefficient by `B / ρ ^ n`
  (`vitali_coeff_bound`), so the remainder after `N` terms is at most `2 B (‖y‖/ρ) ^ N` on the
  half disc (`vitali_tail`). By strong induction every coefficient tends to `0` (evaluate at
  points of `T` close to `q`), and finitely many coefficients plus the geometric tail give
  uniform convergence.
* Let `G` be the set of points near which `φ k → 0` uniformly. `G` is open, contains `p`
  (local lemma with `T = S`), and is relatively closed in `D` (local lemma centred at a good
  point close to a limit point, with `T` a neighbourhood of that good point).
* `D` is preconnected, so `D ⊆ G`; compactness of `C` finishes
  (`tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact`).
-/

open Complex Filter Topology Set Metric

namespace Submission.Obl.root_essential_loop_component_classification

/-- Power series expansion on a disc, with coefficients from the Cauchy power series. -/
theorem vitali_hasSum {f : ℂ → ℂ} {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (closedBall q ρ)) {y : ℂ} (hy : ‖y‖ < ρ) :
    HasSum (fun n => (cauchyPowerSeries f q ρ).coeff n * y ^ n) (f (q + y)) := by
  lift ρ to NNReal using hρ.le
  have hps := hf.hasFPowerSeriesOnBall (by exact_mod_cast hρ)
  have hy' : y ∈ Metric.eball (0 : ℂ) (ρ : ENNReal) := by
    rw [mem_eball_zero_iff]
    exact_mod_cast hy
  have := hps.hasSum hy'
  simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using this

/-- Cauchy estimate for the coefficients. -/
theorem vitali_coeff_bound {f : ℂ → ℂ} {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ w ∈ sphere q ρ, ‖f w‖ ≤ B) (n : ℕ) :
    ‖(cauchyPowerSeries f q ρ).coeff n‖ ≤ B * ρ⁻¹ ^ n := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le f q ρ n).trans ?_
  rw [abs_of_pos hρ]
  have hint : ∫ θ in (0:ℝ)..2 * Real.pi, ‖f (circleMap q ρ θ)‖ ≤ B * |2 * Real.pi - 0| := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [norm_norm]
    exact hB _ (circleMap_mem_sphere q hρ.le θ)
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [sub_zero, abs_of_pos h2π] at hint
  have : (2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, ‖f (circleMap q ρ θ)‖ ≤ B := by
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, ‖f (circleMap q ρ θ)‖
        ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) := by gcongr
      _ = B := by field_simp
  gcongr

/-- Tail estimate for the Taylor expansion on the half disc. -/
theorem vitali_tail {f : ℂ → ℂ} {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (closedBall q ρ)) {B : ℝ}
    (hB : ∀ w ∈ sphere q ρ, ‖f w‖ ≤ B) {y : ℂ} (hy : ‖y‖ ≤ ρ / 2) (N : ℕ) :
    ‖f (q + y) - ∑ n ∈ Finset.range N, (cauchyPowerSeries f q ρ).coeff n * y ^ n‖
      ≤ 2 * B * (‖y‖ / ρ) ^ N := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (q + ρ) (by simp [abs_of_pos hρ]))
  set r := ‖y‖ / ρ with hr
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hρ.le
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hρ]; linarith
  have hsum := vitali_hasSum hρ hf (y := y) (by linarith [norm_nonneg y])
  have htail := (hasSum_nat_add_iff' N).2 hsum
  have hg : HasSum (fun n => B * r ^ N * r ^ n) (B * r ^ N * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left (B * r ^ N)
  refine (htail.norm_le_of_bounded hg ?_).trans ?_
  · intro n
    rw [norm_mul, norm_pow]
    calc ‖(cauchyPowerSeries f q ρ).coeff (n + N)‖ * ‖y‖ ^ (n + N)
        ≤ B * ρ⁻¹ ^ (n + N) * ‖y‖ ^ (n + N) := by
          gcongr; exact vitali_coeff_bound hρ hB _
      _ = B * r ^ N * r ^ n := by
          rw [hr, div_eq_mul_inv]; ring
  · have h1 : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc B * r ^ N * (1 - r)⁻¹ ≤ B * r ^ N * 2 := by gcongr
      _ = 2 * B * r ^ N := by ring

/-- The local lemma: uniformly bounded holomorphic functions on a closed disc that tend to zero
pointwise on a set accumulating at the centre tend to zero uniformly on the half disc. -/
theorem vitali_local {φ : ℕ → ℂ → ℂ} {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (closedBall q ρ)) {B : ℝ}
    (hB : ∀ k, ∀ w ∈ closedBall q ρ, ‖φ k w‖ ≤ B)
    {T : Set ℂ} (hT : AccPt q (𝓟 T)) (hTc : ∀ w ∈ T, Tendsto (fun k => φ k w) atTop (𝓝 0)) :
    TendstoUniformlyOn φ 0 atTop (ball q (ρ / 2)) := by
  have hBs : ∀ k, ∀ w ∈ sphere q ρ, ‖φ k w‖ ≤ B :=
    fun k w hw => hB k w (sphere_subset_closedBall hw)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 q (mem_closedBall_self hρ.le))
  set a : ℕ → ℕ → ℂ := fun k n => (cauchyPowerSeries (φ k) q ρ).coeff n with ha
  have htail : ∀ k, ∀ y : ℂ, ‖y‖ ≤ ρ / 2 → ∀ N,
      ‖φ k (q + y) - ∑ n ∈ Finset.range N, a k n * y ^ n‖ ≤ 2 * B * (‖y‖ / ρ) ^ N :=
    fun k y hy N => vitali_tail hρ (hd k) (hBs k) hy N
  -- all coefficients tend to zero
  have hlim : ∀ n, Tendsto (fun k => a k n) atTop (𝓝 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := min (ρ / 2) (ε * ρ ^ (n + 1) / (4 * (B + 1))) with hδ
    have hδpos : 0 < δ := by
      apply lt_min (by linarith)
      positivity
    obtain ⟨w, ⟨hwδ, hwT⟩, hwq⟩ := accPt_iff_nhds.1 hT (ball q δ) (ball_mem_nhds q hδpos)
    obtain ⟨y, rfl⟩ : ∃ y, w = q + y := ⟨w - q, by ring⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp at hwq
    have hyδ : ‖y‖ < δ := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left] at hwδ
    have hyρ : ‖y‖ ≤ ρ / 2 := hyδ.le.trans (min_le_left _ _)
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hc : Tendsto (fun k => (φ k (q + y) - ∑ i ∈ Finset.range n, a k i * y ^ i) / y ^ n)
        atTop (𝓝 0) := by
      have h1 := hTc (q + y) hwT
      have h2 : Tendsto (fun k => ∑ i ∈ Finset.range n, a k i * y ^ i) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.range n)
          (fun i hi => (ih i (Finset.mem_range.1 hi)).mul_const (y ^ i))
        simpa using this
      simpa using (h1.sub h2).div_const (y ^ n)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hc (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk => ?_⟩
    have hKk := hK k hk
    rw [dist_zero_right] at hKk ⊢
    have ht := htail k y hyρ (n + 1)
    rw [Finset.sum_range_succ] at ht
    have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy0
    have hid : a k n = (φ k (q + y) - ∑ i ∈ Finset.range n, a k i * y ^ i) / y ^ n
        - (φ k (q + y) - (∑ i ∈ Finset.range n, a k i * y ^ i + a k n * y ^ n)) / y ^ n := by
      field_simp
      ring
    have ht' : ‖y‖ * (4 * (B + 1)) ≤ ε * ρ ^ (n + 1) := by
      have := hyδ.le.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    rw [hid]
    calc ‖(φ k (q + y) - ∑ i ∈ Finset.range n, a k i * y ^ i) / y ^ n
          - (φ k (q + y) - (∑ i ∈ Finset.range n, a k i * y ^ i + a k n * y ^ n)) / y ^ n‖
        ≤ ‖(φ k (q + y) - ∑ i ∈ Finset.range n, a k i * y ^ i) / y ^ n‖
          + ‖(φ k (q + y) - (∑ i ∈ Finset.range n, a k i * y ^ i + a k n * y ^ n)) / y ^ n‖ :=
          norm_sub_le _ _
      _ < ε / 2 + ε / 2 := by
          apply add_lt_add_of_lt_of_le hKk
          rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
          calc _ ≤ 2 * B * (‖y‖ / ρ) ^ (n + 1) := ht
            _ = (2 * B * ‖y‖ / ρ ^ (n + 1)) * ‖y‖ ^ n := by
                rw [div_pow, pow_succ]; field_simp
            _ ≤ ε / 2 * ‖y‖ ^ n := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [div_le_iff₀ (by positivity)]
                nlinarith
      _ = ε := by ring
  -- conclusion
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * B * (1 / 2 : ℝ) ^ N < ε / 2 := by
    have : Tendsto (fun N : ℕ => 2 * B * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * B)
    exact (this.eventually (gt_mem_nhds (half_pos hε))).exists
  have hfin : Tendsto (fun k => ∑ i ∈ Finset.range N, ‖a k i‖ * (ρ / 2) ^ i) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range N)
      (fun i _ => ((hlim i).norm).mul_const ((ρ / 2) ^ i))
    simpa using this
  filter_upwards [hfin.eventually (gt_mem_nhds (half_pos hε))] with k hk
  intro x hx
  rw [Pi.zero_apply, dist_zero_left]
  obtain ⟨y, rfl⟩ : ∃ y, x = q + y := ⟨x - q, by ring⟩
  have hyρ : ‖y‖ < ρ / 2 := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left] at hx
  have ht := htail k y hyρ.le N
  calc ‖φ k (q + y)‖ ≤ ‖∑ n ∈ Finset.range N, a k n * y ^ n‖
        + ‖φ k (q + y) - ∑ n ∈ Finset.range N, a k n * y ^ n‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ∑ i ∈ Finset.range N, ‖a k i‖ * (ρ / 2) ^ i + 2 * B * (1 / 2) ^ N := by
        gcongr
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, norm_pow]
          gcongr
        · calc _ ≤ 2 * B * (‖y‖ / ρ) ^ N := ht
            _ ≤ 2 * B * (1 / 2) ^ N := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_iff₀ hρ]; linarith
    _ < ε / 2 + ε / 2 := add_lt_add hk hN
    _ = ε := by ring

theorem tendstoUniformlyOn_const_of_accPt
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {h : ℕ → ℂ → ℂ} (hd : ∀ k, DifferentiableOn ℂ (h k) D) {M : ℝ}
    (hb : ∀ k, ∀ ω ∈ D, ‖h k ω‖ ≤ M)
    {S : Set ℂ} (hSD : S ⊆ D) {p : ℂ} (hpD : p ∈ D) (hp : AccPt p (𝓟 S))
    {z₀ : ℂ} (hconv : TendstoUniformlyOn h (fun _ => z₀) atTop S)
    {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ D) :
    TendstoUniformlyOn h (fun _ => z₀) atTop C := by
  -- `S ⊆ D` is not needed: the local lemma only uses that `S` accumulates at `p ∈ D`.
  have _ := hSD
  set φ : ℕ → ℂ → ℂ := fun k w => h k w - z₀ with hφ
  have key : ∀ U : Set ℂ, TendstoUniformlyOn h (fun _ => z₀) atTop U ↔
      TendstoUniformlyOn φ 0 atTop U := by
    intro U
    simp only [Metric.tendstoUniformlyOn_iff, hφ, Pi.zero_apply, dist_comm z₀, dist_eq_norm,
      zero_sub, norm_neg]
  rw [key] at hconv ⊢
  have hφd : ∀ k, DifferentiableOn ℂ (φ k) D := fun k => (hd k).sub_const z₀
  have hφb : ∀ k, ∀ ω ∈ D, ‖φ k ω‖ ≤ M + ‖z₀‖ := fun k ω hω =>
    (norm_sub_le _ _).trans (by linarith [hb k ω hω])
  have loc : ∀ q : ℂ, ∀ ρ > 0, closedBall q ρ ⊆ D → ∀ T : Set ℂ, AccPt q (𝓟 T) →
      (∀ w ∈ T, Tendsto (fun k => φ k w) atTop (𝓝 0)) →
      TendstoUniformlyOn φ 0 atTop (ball q (ρ / 2)) := by
    intro q ρ hρ hρD T hT hTc
    exact vitali_local hρ (fun k => (hφd k).mono hρD) (fun k w hw => hφb k w (hρD hw)) hT hTc
  set G : Set ℂ := {x | ∃ U ∈ 𝓝 x, TendstoUniformlyOn φ 0 atTop U} with hG
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, hUc⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    exact ⟨U, hy, hUc⟩
  have hpG : p ∈ G := by
    obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.1 hDo p hpD
    have hsub : closedBall p (R / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hRD
    exact ⟨_, ball_mem_nhds p (by linarith),
      loc p (R / 2) (by linarith) hsub S hp (fun w hw => by simpa using hconv.tendsto_at hw)⟩
  have hcl : closure G ∩ D ⊆ G := by
    rintro x ⟨hxG, hxD⟩
    obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.1 hDo x hxD
    obtain ⟨y, hyG, hxy⟩ := Metric.mem_closure_iff.1 hxG (R / 4) (by linarith)
    obtain ⟨U, hU, hUc⟩ := hyG
    have hyD : closedBall y (R / 2) ⊆ D := by
      refine (closedBall_subset_ball' ?_).trans hRD
      rw [dist_comm]; linarith
    have hT : AccPt y (𝓟 U) := by
      rw [accPt_iff_frequently_nhdsNE]
      exact (eventually_nhdsWithin_of_eventually_nhds hU).frequently
    have := loc y (R / 2) (by linarith) hyD U hT
      (fun w hw => by simpa using hUc.tendsto_at hw)
    refine ⟨ball y (R / 2 / 2), isOpen_ball.mem_nhds ?_, this⟩
    rw [mem_ball]
    linarith
  have hDG : D ⊆ G := hDc.subset_of_closure_inter_subset hGo ⟨p, hpD, hpG⟩ hcl
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC]
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  obtain ⟨U, hU, hUc⟩ := hDG (hCD hx)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUc⟩

end Submission.Obl.root_essential_loop_component_classification
