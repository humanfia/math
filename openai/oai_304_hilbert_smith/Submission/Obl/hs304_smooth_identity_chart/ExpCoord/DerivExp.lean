import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.Ad
import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.Riemann

/-!
# The derivative of the exponential map

With `Ψ W = ∫₀¹ Ad (exp (-s • W)) ds`, we show
`‖mu (-W) (W + V) - Ψ W V‖ ≤ K * ‖V‖ ^ 2` for small `W, V`: write
`exp (-W) * exp (W + V)` as the limit (Trotter) of `exp (-W) * (exp (W / n) * exp (V / n)) ^ n`,
which is the product of the `n` conjugates `exp (Ad (exp (-(k / n) • W)) (V / n))`; the product
estimate compares it with the Riemann sum of `s ↦ Ad (exp (-s • W)) V`.
-/

open Filter Topology Metric Set MeasureTheory

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

lemma list_sum_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [Finset.sum_eq_multiset_sum]; rfl

lemma mul_pow_eq_pow_mul_prod {M : Type*} [Group M] (a b : M) (n : ℕ) :
    (a * b) ^ n =
      a ^ n * ((List.range n).reverse.map (fun k => (a ^ k)⁻¹ * b * a ^ k)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons]
    group

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ L]
variable (E : LocalExp L G)

/-- `Ψ W = ∫₀¹ Ad (exp (-s • W)) ds`, the left-trivialised derivative of `exp` at `W`. -/
noncomputable def Psi (W : L) : L →L[ℝ] L := ∫ s in (0 : ℝ)..1, E.alpha ((-s) • W)

lemma continuous_Psi : Continuous E.Psi := by
  have h : Continuous (Function.uncurry fun (W : L) (s : ℝ) => E.alpha ((-s) • W)) :=
    E.continuous_alpha.comp (continuous_snd.neg.smul continuous_fst)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

lemma Psi_apply (W V : L) : E.Psi W V = ∫ s in (0 : ℝ)..1, E.alpha ((-s) • W) V := by
  rw [Psi, ContinuousLinearMap.intervalIntegral_apply]
  exact (E.continuous_alpha.comp (continuous_neg.smul continuous_const)).intervalIntegrable _ _

lemma Psi_zero : E.Psi 0 = 1 := by simp [Psi, E.alpha_zero]

/-- The conjugates in the Trotter product. -/
lemma conj_pow_exp (W V : L) (n k : ℕ) :
    ((E.exp ((n : ℝ)⁻¹ • W)) ^ k)⁻¹ * E.exp ((n : ℝ)⁻¹ • V) * (E.exp ((n : ℝ)⁻¹ • W)) ^ k =
      E.exp ((n : ℝ)⁻¹ • E.alpha ((-((k : ℝ) / n)) • W) V) := by
  have hk : (E.exp ((n : ℝ)⁻¹ • W)) ^ k = E.exp (((k : ℝ) / n) • W) := by
    rw [← E.exp_nsmul, smul_smul, div_eq_mul_inv]
  rw [hk, ← E.exp_neg, ← neg_smul, show E.exp (((k : ℝ) / n) • W) =
    (E.exp ((-((k : ℝ) / n)) • W))⁻¹ by rw [← E.exp_neg, neg_smul, neg_neg],
    E.conj_exp_Ad, map_smul]
  rfl

/-- **Derivative of the exponential map.** -/
theorem exists_deriv_exp_bound : ∃ ρ > 0, ρ ≤ E.δ / 2 ∧ ∃ K : ℝ, ∀ W V : L, ‖W‖ < ρ → ‖V‖ < ρ →
    ‖E.mu (-W) (W + V) - E.Psi W V‖ ≤ K * ‖V‖ ^ 2 := by
  have hδ := E.δ_pos
  have hδr := E.δ_le
  have hr := E.r_pos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : L) E.δ).exists_bound_of_continuousOn
    E.continuous_alpha.continuousOn
  set M' := max M 1 with hM'def
  have hM' : 1 ≤ M' := le_max_right _ _
  have hM'pos : 0 < M' := by linarith
  have hρle : E.δ / (2 * M') ≤ E.δ / 2 := by
    apply div_le_div_of_nonneg_left hδ.le (by norm_num); linarith
  refine ⟨E.δ / (2 * M'), by positivity, hρle, 2 * E.C * M' ^ 2, ?_⟩
  intro W V hW hV
  have hWδ : ‖W‖ < E.δ / 2 := lt_of_lt_of_le hW hρle
  have hMV : M' * ‖V‖ < E.δ / 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M')] at hV
    linarith
  have hαb : ∀ s ∈ Icc (0 : ℝ) 1, ‖E.alpha ((-s) • W)‖ ≤ M' := by
    intro s hs
    refine (hM _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hs.1]
    calc s * ‖W‖ ≤ 1 * ‖W‖ := by gcongr; exact hs.2
      _ ≤ E.δ := by linarith
  set c : ℕ → ℕ → L := fun n k => (n : ℝ)⁻¹ • E.alpha ((-((k : ℝ) / n)) • W) V with hc
  have hcn : ∀ n : ℕ, 0 < n → ∀ k < n, ‖c n k‖ ≤ (n : ℝ)⁻¹ * (M' * ‖V‖) := by
    intro n hn k hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hc]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    apply hαb
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn']; exact_mod_cast hk.le
  -- the Trotter products as products of conjugates
  have hQ : ∀ n : ℕ, 0 < n →
      E.exp (-W) * (E.exp ((n : ℝ)⁻¹ • W) * E.exp ((n : ℝ)⁻¹ • V)) ^ n =
        (((List.range n).reverse.map (c n)).map E.exp).prod := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_pow_eq_pow_mul_prod, ← E.exp_nsmul, smul_smul, mul_inv_cancel₀ hn', one_smul,
      ← mul_assoc, E.exp_neg, inv_mul_cancel, one_mul, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp, hc]
    exact E.conj_pow_exp W V n k
  -- the product estimate
  have hP : ∀ n : ℕ, 0 < n → ∃ P : L,
      (((List.range n).reverse.map (c n)).map E.exp).prod = E.exp P ∧
      ‖P‖ ≤ 2 * (M' * ‖V‖) ∧
      ‖P - ∑ k ∈ Finset.range n, c n k‖ ≤ 2 * E.C * (M' * ‖V‖) ^ 2 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum : (((List.range n).reverse.map (c n)).map (‖·‖)).sum ≤ M' * ‖V‖ := by
      rw [List.map_map, List.map_reverse, List.sum_reverse, list_sum_range_eq]
      calc ∑ k ∈ Finset.range n, ((‖·‖) ∘ c n) k
          ≤ ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ * (M' * ‖V‖) :=
            Finset.sum_le_sum fun k hk => hcn n hn k (Finset.mem_range.mp hk)
        _ = M' * ‖V‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    have hsum0 : 0 ≤ (((List.range n).reverse.map (c n)).map (‖·‖)).sum :=
      List.sum_nonneg (by simp)
    obtain ⟨P, hPe, hPn, hPest⟩ := E.exists_prod_exp _ (lt_of_le_of_lt hsum hMV)
    refine ⟨P, hPe, hPn.trans (by linarith), ?_⟩
    have hs : ((List.range n).reverse.map (c n)).sum = ∑ k ∈ Finset.range n, c n k := by
      rw [List.map_reverse, List.sum_reverse, list_sum_range_eq]
    rw [← hs]
    refine hPest.trans ?_
    have := E.C_pos
    gcongr
  choose! P hPexp hPn hPest using hP
  -- `P n → mu (-W) (W + V)`
  have hnegW : ‖-W‖ < E.δ := by rw [norm_neg]; linarith
  have hWV : ‖W + V‖ < E.δ := by
    have : ‖V‖ < E.δ / 2 := lt_of_lt_of_le hV hρle
    calc ‖W + V‖ ≤ ‖W‖ + ‖V‖ := norm_add_le _ _
      _ < E.δ := by linarith
  have hmu := E.mu_spec hnegW hWV
  have hq : E.exp (-W) * E.exp (W + V) ∈ E.exp '' ball 0 E.r :=
    ⟨E.mu (-W) (W + V), by rw [mem_ball, dist_zero_right]; linarith [hmu.1], hmu.2.1⟩
  have hlogcont : ContinuousAt E.log (E.exp (-W) * E.exp (W + V)) :=
    E.continuousOn_log.continuousAt (E.isOpen_target.mem_nhds hq)
  have hQlim : Tendsto (fun n : ℕ =>
      E.exp (-W) * (E.exp ((n : ℝ)⁻¹ • W) * E.exp ((n : ℝ)⁻¹ • V)) ^ n) atTop
      (𝓝 (E.exp (-W) * E.exp (W + V))) :=
    tendsto_const_nhds.mul (E.trotter W V)
  have hPlim : Tendsto P atTop (𝓝 (E.mu (-W) (W + V))) := by
    have h1 := hlogcont.tendsto.comp hQlim
    rw [show E.log (E.exp (-W) * E.exp (W + V)) = E.mu (-W) (W + V) from rfl] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp]
    rw [hQ n hn, hPexp n hn, E.log_exp]
    linarith [hPn n hn]
  -- the Riemann sums
  have hSlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c n k) atTop (𝓝 (E.Psi W V)) := by
    rw [E.Psi_apply]
    have h := tendsto_riemann_sum (f := fun s : ℝ => E.alpha ((-s) • W) V)
      ((E.continuous_alpha.comp (continuous_neg.smul continuous_const)).clm_apply
        continuous_const)
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [hc, Finset.smul_sum]
  have hlim := (hPlim.sub hSlim).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (hPest n hn).trans (le_of_eq ?_)
  ring

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
