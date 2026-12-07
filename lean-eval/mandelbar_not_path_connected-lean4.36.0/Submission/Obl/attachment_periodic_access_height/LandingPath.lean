import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingContinuation
import Submission.Obl.attachment_periodic_access_height.RootSeparation
import Submission.Obl.attachment_periodic_access_height.CycleMultiplier

/-!
# Green-parametrized landing paths near repelling landing points

Let the ray of angle `k / 1023` of a Mandelbar parameter `c₀` land at a repelling fixed point `p`
of `F_{c₀} = f_{c₀}^10`. For every parameter `a` near `c₀`, escaping or not, and the fixed point
`q` of `F_a` near `p`, there is a continuous path `γ : [0, U] → ℂ` with

* `γ 0 = q`, and `green a (γ u) = u` for `u ∈ [0, U]`;
* `γ u = bpt a u (k / 1023)` wherever the ray is defined (`green a 0 < u ≤ U`).

So `γ` continues the ray below the critical level of `a` by pullback along the inverse branch of
`F_a` near `p` (`landing_path`), and it lands at `q`. Rays landing together at `p` for `c₀` give
paths with a common endpoint for `a`. The landing points of consecutive angles of a cycle
correspond under `f_a` (`tantibar_continuation`).
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

variable {c₀ p : ℂ}

/-- **Landing paths.** -/
theorem landing_path (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ U > 0, ∀ᶠ a in 𝓝 c₀, ∀ q ∈ closedBall p r, (Tantibar a)^[10] q = q →
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 U) ∧ γ 0 = q ∧
        (∀ u ∈ Icc 0 U, green a (γ u) = u) ∧
        (∀ u ∈ Ioc 0 U, green a 0 < u → γ u = bpt a u (k / 1023)) := by
  obtain ⟨r, hr, μ, hμ, hev⟩ := exists_repelling_inverse hp hrep
  obtain ⟨S, hS⟩ := ray_tail_near_repelling hc₀ k hland hp hrep hr
  refine ⟨r, hr, (1024 : ℝ) ^ (S - 1), by positivity, ?_⟩
  have hg0 : ∀ᶠ a in 𝓝 c₀, green a 0 < (1024 : ℝ) ^ (S - 3) := by
    have h0 : green c₀ 0 < (1024 : ℝ) ^ (S - 3) := by
      rw [(mem_mandelbar_iff_green c₀).mp hc₀]
      positivity
    exact continuous_green_zero.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [hev, hS, hg0] with a ⟨hexp, _, G, hG, hcon⟩ htail hga q hqB hFq
  have hμ0 : 0 < μ := by linarith
  -- `G` fixes `q`: `F_a` is injective on the ball
  have hGq : G q = q := by
    have hv := hG q hqB
    have h1 := hexp (G q) (ball_subset_closedBall hv.1) q hqB
    rw [hv.2, hFq, sub_self, norm_zero] at h1
    have h2 : ‖G q - q‖ = 0 := by
      have := norm_nonneg (G q - q)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  have hmapsB : ∀ v ∈ closedBall p r, G v ∈ closedBall p r :=
    fun v hv => ball_subset_closedBall (hG v hv).1
  have hiterB : ∀ n : ℕ, ∀ v ∈ closedBall p r, G^[n] v ∈ closedBall p r := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih => intro v hv; rw [Function.iterate_succ_apply']; exact hmapsB _ (ih v hv)
  have hiterq : ∀ n : ℕ, ∀ v ∈ closedBall p r, μ ^ n * ‖G^[n] v - q‖ ≤ ‖v - q‖ := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      have h1 := hcon (G^[n] v) (hiterB n v hv) q hqB
      rw [hGq, ← Function.iterate_succ_apply' G n v] at h1
      have h2 := ih v hv
      rw [pow_succ]
      nlinarith [norm_nonneg (G^[n + 1] v - q), pow_pos hμ0 n]
  have hGcont : ContinuousOn G (closedBall p r) := by
    rw [Metric.continuousOn_iff]
    intro v hv ε hε
    refine ⟨ε, hε, fun w hw hwv => ?_⟩
    have := hcon w hw v hv
    rw [dist_eq_norm] at hwv ⊢
    nlinarith [norm_nonneg (G w - G v)]
  have hiterCont : ∀ n : ℕ, ContinuousOn (G^[n]) (closedBall p r) := by
    intro n
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hGcont.comp ih (fun v hv => hiterB n v hv)
  have hdom : ∀ s : ℝ, S - 3 ≤ s → green a 0 < (1024 : ℝ) ^ s := fun s hs =>
    lt_of_lt_of_le hga (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs)
  have hinB : ∀ s : ℝ, S - 3 ≤ s → s ≤ S → ray (bchart a) k s ∈ closedBall p r := by
    intro s hs1 hs2
    rw [mem_closedBall, dist_eq_norm]
    exact (htail s hs2 (hdom s hs1)).le
  have hpull := ray_eq_inverse_iterate hμ hexp hG htail
  -- the number of pullbacks bringing time `t` into `[S - 1, S)`
  set N : ℝ → ℕ := fun t => ⌈S - 1 - t⌉₊ with hNdef
  have hN1 : ∀ t : ℝ, S - 1 ≤ t + N t := by
    intro t
    have := Nat.le_ceil (S - 1 - t)
    simp only [hNdef]
    linarith
  have hN2 : ∀ t : ℝ, t ≤ S - 1 → t + N t < S := by
    intro t ht
    have := Nat.ceil_lt_add_one (show 0 ≤ S - 1 - t by linarith)
    simp only [hNdef]
    linarith
  -- independence of the number of pullbacks
  have hindep : ∀ t : ℝ, ∀ m m' : ℕ, m ≤ m' → S - 3 ≤ t + m → t + m' ≤ S →
      G^[m] (ray (bchart a) k (t + m)) = G^[m'] (ray (bchart a) k (t + m')) := by
    intro t m m' hmm hm hm'
    have h := hpull (m' - m) (t + m) (by push_cast [Nat.cast_sub hmm]; linarith)
      (hdom _ hm)
    rw [h, ← Function.iterate_add_apply]
    congr 2
    · omega
    · push_cast [Nat.cast_sub hmm]; ring
  -- the path in the time parameter
  set γt : ℝ → ℂ := fun t => G^[N t] (ray (bchart a) k (t + N t)) with hγtdef
  have hN3 : ∀ t : ℝ, t ≤ S → t + N t ≤ S := by
    intro t ht
    by_cases h : t ≤ S - 1
    · exact (hN2 t h).le
    · push Not at h
      have : N t = 0 := Nat.ceil_eq_zero.mpr (by linarith)
      rw [this]
      simpa using ht
  -- the continuous pullback near a time `t₀`
  have hloc : ∀ t₀ : ℝ, t₀ ≤ S - 1 →
      ContinuousAt (fun t => G^[N t₀] (ray (bchart a) k (t + N t₀))) t₀ ∧
      ∀ᶠ t in 𝓝 t₀, γt t = G^[N t₀] (ray (bchart a) k (t + N t₀)) := by
    intro t₀ ht₀
    set m := N t₀
    have hlt : t₀ + m < S := hN2 t₀ ht₀
    have hge : S - 1 ≤ t₀ + m := hN1 t₀
    have hf : Tendsto (fun t : ℝ => t + (m : ℝ)) (𝓝 t₀) (𝓝 (t₀ + m)) :=
      tendsto_id.add tendsto_const_nhds
    have h1 : ∀ᶠ t in 𝓝 t₀, t + m < S := hf.eventually (Iio_mem_nhds hlt)
    have h2 : ∀ᶠ t in 𝓝 t₀, S - 2 < t + m := hf.eventually (Ioi_mem_nhds (by linarith))
    have h3 : ∀ᶠ t in 𝓝 t₀, t < S := Iio_mem_nhds (by linarith)
    refine ⟨?_, ?_⟩
    · have hray : ContinuousAt (ray (bchart a) k) (t₀ + m) := by
        have hmem : t₀ + m ∈ {s : ℝ | green a 0 < (1024 : ℝ) ^ s} := hdom _ (by linarith)
        exact (continuousOn_bchart_ray a k).continuousAt ((isOpen_ray_domain a).mem_nhds hmem)
      have hr' : Tendsto (fun t : ℝ => ray (bchart a) k (t + m)) (𝓝 t₀)
          (𝓝[closedBall p r] (ray (bchart a) k (t₀ + m))) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hray.tendsto.comp hf, ?_⟩
        filter_upwards [h1, h2] with t h1t h2t
        exact hinB _ (by linarith) h1t.le
      exact ((hiterCont m _ (hinB _ (by linarith) hlt.le)).tendsto.comp hr')
    · filter_upwards [h1, h2, h3] with t h1t h2t h3t
      simp only [hγtdef]
      rcases le_total (N t) m with h | h
      · exact hindep t (N t) m h (by linarith [hN1 t]) h1t.le
      · exact (hindep t m (N t) h (by linarith) (hN3 t h3t.le)).symm
  have hγt_cont : ∀ t₀ : ℝ, t₀ ≤ S - 1 → ContinuousAt γt t₀ := fun t₀ ht₀ =>
    (hloc t₀ ht₀).1.congr (Filter.EventuallyEq.symm (hloc t₀ ht₀).2)
  -- convergence to `q`
  have hγt_bound : ∀ t : ℝ, t ≤ S - 1 → μ ^ (N t) * ‖γt t - q‖ ≤ 2 * r := by
    intro t ht
    have hv := hinB (t + N t) (by linarith [hN1 t]) (hN2 t ht).le
    have h1 := hiterq (N t) _ hv
    have h2 : ‖ray (bchart a) k (t + N t) - q‖ ≤ 2 * r := by
      have hv' := hv
      rw [mem_closedBall, dist_eq_norm] at hv' hqB
      calc ‖ray (bchart a) k (t + N t) - q‖ = ‖(ray (bchart a) k (t + N t) - p) - (q - p)‖ := by
            ring_nf
        _ ≤ ‖ray (bchart a) k (t + N t) - p‖ + ‖q - p‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    simp only [hγtdef]
    linarith
  have hγt_lim : ∀ ε > 0, ∃ T : ℝ, T ≤ S - 1 ∧ ∀ t ≤ T, ‖γt t - q‖ < ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (2 * r / ε) hμ
    refine ⟨min (S - 1) (S - 1 - n₀), min_le_left _ _, fun t ht => ?_⟩
    have ht1 : t ≤ S - 1 := ht.trans (min_le_left _ _)
    have ht2 : t ≤ S - 1 - n₀ := ht.trans (min_le_right _ _)
    have hNn : n₀ ≤ N t := by
      have := Nat.le_ceil (S - 1 - t)
      have h' : (n₀ : ℝ) ≤ N t := by simp only [hNdef]; linarith
      exact_mod_cast h'
    have hpow : μ ^ n₀ ≤ μ ^ (N t) := pow_le_pow_right₀ hμ.le hNn
    have hb := hγt_bound t ht1
    rw [div_lt_iff₀ hε] at hn₀
    by_contra hcon
    push Not at hcon
    have hμn : 0 < μ ^ n₀ := pow_pos hμ0 n₀
    nlinarith [norm_nonneg (γt t - q)]
  -- Green function along the path
  have hgreenG : ∀ n : ℕ, ∀ v ∈ closedBall p r, green a (G^[n] v) * (1024 : ℝ) ^ n = green a v := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      have hw := hiterB n v hv
      have h1 := green_iterate a (G (G^[n] v)) 10
      rw [(hG _ hw).2] at h1
      rw [pow_succ, ← ih v hv, h1]
      ring
  have hγt_green : ∀ t : ℝ, t ≤ S - 1 → green a (γt t) = (1024 : ℝ) ^ t := by
    intro t ht
    have hv := hinB (t + N t) (by linarith [hN1 t]) (hN2 t ht).le
    have h1 := hgreenG (N t) _ hv
    rw [green_ray a k (hdom _ (by linarith [hN1 t])), Real.rpow_add (by norm_num),
      Real.rpow_natCast] at h1
    have hpos : (0 : ℝ) < (1024 : ℝ) ^ (N t) := by positivity
    simp only [hγtdef]
    exact mul_right_cancel₀ hpos.ne' h1
  have hγt_ray : ∀ t : ℝ, t ≤ S - 1 → green a 0 < (1024 : ℝ) ^ t →
      γt t = ray (bchart a) k t := by
    intro t ht hd
    simp only [hγtdef]
    exact (hpull (N t) t (hN2 t ht).le hd).symm
  have hq0 : green a q = 0 := by
    have h1 := green_iterate a q 10
    rw [hFq] at h1
    have : (2 : ℝ) ^ 10 ≠ 1 := by norm_num
    have h2 : ((2 : ℝ) ^ 10 - 1) * green a q = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  -- the path in the potential parameter
  have hU : (0 : ℝ) < (1024 : ℝ) ^ (S - 1) := by positivity
  have hlogb_le : ∀ u : ℝ, 0 < u → u ≤ (1024 : ℝ) ^ (S - 1) → Real.logb 1024 u ≤ S - 1 := by
    intro u hu huU
    have := Real.logb_le_logb_of_le (b := 1024) (by norm_num) hu huU
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  refine ⟨fun u => if u ≤ 0 then q else γt (Real.logb 1024 u), ?_, by simp, ?_, ?_⟩
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · -- at `u = 0`
      subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨T, -, hT⟩ := hγt_lim ε hε
      refine ⟨(1024 : ℝ) ^ T, by positivity, fun v hv hvd => ?_⟩
      simp only [le_refl, ite_true]
      by_cases hv0 : v ≤ 0
      · simp only [hv0, ite_true, dist_self]
        exact hε
      · push Not at hv0
        simp only [not_le.mpr hv0, ite_false]
        rw [dist_eq_norm]
        apply hT
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hv0] at hvd
        have := (Real.logb_lt_logb_iff (b := 1024) (by norm_num) hv0 (by positivity)).mpr hvd
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
        exact this.le
    · -- at `u > 0`
      have hlu : Real.logb 1024 u ≤ S - 1 := hlogb_le u hpos hu.2
      have hc : ContinuousAt (fun u => γt (Real.logb 1024 u)) u :=
        ContinuousAt.comp (g := γt) (f := Real.logb 1024) (hγt_cont _ hlu)
          (Real.continuousAt_logb hpos.ne')
      have heq : (fun u => if u ≤ 0 then q else γt (Real.logb 1024 u)) =ᶠ[𝓝 u]
          fun u => γt (Real.logb 1024 u) := by
        filter_upwards [Ioi_mem_nhds hpos] with v hv
        simp only [not_le.mpr (show (0 : ℝ) < v from hv), ite_false]
      exact (hc.congr heq.symm).continuousWithinAt
  · intro u hu
    by_cases hu0 : u ≤ 0
    · have : u = 0 := le_antisymm hu0 hu.1
      subst this
      simp only [le_refl, ite_true]
      exact hq0
    · push Not at hu0
      simp only [not_le.mpr hu0, ite_false]
      rw [hγt_green _ (hlogb_le u hu0 hu.2), Real.rpow_logb (by norm_num) (by norm_num) hu0]
  · intro u hu hd
    simp only [not_le.mpr hu.1, ite_false]
    have hlu := hlogb_le u hu.1 hu.2
    have hd' : green a 0 < (1024 : ℝ) ^ (Real.logb 1024 u) := by
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hu.1]
    rw [hγt_ray _ hlu hd', ray_bchart_eq_bpt, Real.rpow_logb (by norm_num) (by norm_num) hu.1]

/-- **Orbit compatibility of continued fixed points.** If `p` is a repelling fixed point of
`F_{c₀}`, then for `a` near `c₀` the fixed points of `F_a` near `p` and near `f_{c₀} p` correspond
under `f_a`. -/
theorem tantibar_continuation (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∀ᶠ a in 𝓝 c₀, ∀ q ∈ closedBall p r, ∀ q' ∈ closedBall (Tantibar c₀ p) r,
      (Tantibar a)^[10] q = q → (Tantibar a)^[10] q' = q' → Tantibar a q = q' := by
  obtain ⟨hp', hrep'⟩ := repelling_iterate hp hrep 1
  simp only [Function.iterate_one] at hp' hrep'
  obtain ⟨r₁, hr₁, huniq⟩ := fixed_unique_near hrep'
  -- `f_a` moves points near `p` to points near `f_{c₀} p`
  have hjoint : Continuous fun q : ℂ × ℂ => Tantibar q.1 q.2 := by
    have := Submission.Seed.Mandelbar.continuous_iterate_tantibar 1
    simpa using this
  have hca : ContinuousAt (fun q : ℂ × ℂ => Tantibar q.1 q.2) (c₀, p) := hjoint.continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hca r₁ hr₁
  refine ⟨min δ r₁ / 2, by positivity, ?_⟩
  filter_upwards [huniq, Metric.ball_mem_nhds c₀ hδ] with a ha hab q hq q' hq' hFq hFq'
  have hqd : dist q p < δ := by
    rw [mem_closedBall] at hq
    have := min_le_left δ r₁
    linarith
  have hfq : dist (Tantibar a q) (Tantibar c₀ p) < r₁ := by
    have hd : dist (a, q) (c₀, p) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hab hqd
    have h := hδ' hd
    simp only at h
    exact h
  have hFfq : (Tantibar a)^[10] (Tantibar a q) = Tantibar a q := by
    rw [iterate_ten_tantibar_comm, hFq]
  apply ha _ (by rw [mem_closedBall]; exact hfq.le) q' _ hFfq hFq'
  rw [mem_closedBall] at hq' ⊢
  have := min_le_right δ r₁
  linarith

end Submission.Obl.attachment_periodic_access_height
