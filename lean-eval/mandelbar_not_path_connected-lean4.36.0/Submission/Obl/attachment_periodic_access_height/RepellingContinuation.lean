import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.PortraitStability

/-!
# Continuation of a repelling fixed point and its inverse branch

Let `p` be a repelling fixed point of `F_{c₀} = f_{c₀}^10`. On a fixed closed ball `B̄(p, r)` the
maps `F_a`, for `a` near `c₀`, expand distances by a uniform factor `μ > 1`
(`exists_uniform_expansion`). An expanding holomorphic map whose centre moves little covers the
ball (`closedBall_subset_image_of_expanding`, open mapping theorem plus connectedness), so `F_a`
has an inverse branch `G_a : B̄(p, r) → B(p, r)` contracting by `μ⁻¹`
(`exists_repelling_inverse`), and a unique fixed point `p(a)` in the ball with
`(μ - 1) ‖p(a) - p‖ ≤ ‖F_a p - p‖` (`exists_repelling_continuation`). Iterates of `G_a` converge to
`p(a)` uniformly on the ball (`norm_iterate_inverse_sub_le`). Rays of escaping parameters near
`c₀` are pulled back by `G_a` below their critical level; the pulled back rays land at `p(a)`.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- An expanding holomorphic map of a closed ball whose centre moves little covers the ball. -/
theorem closedBall_subset_image_of_expanding {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ}
    {r μ : ℝ} (hr : 0 < r) (hμ : 1 < μ)
    (hexp : ∀ w ∈ closedBall p r, ∀ w' ∈ closedBall p r, μ * ‖w - w'‖ ≤ ‖F w - F w'‖)
    (hp : ‖F p - p‖ < min ((μ - 1) * r) r) :
    closedBall p r ⊆ F '' ball p r := by
  have hp1 : ‖F p - p‖ < (μ - 1) * r := lt_of_lt_of_le hp (min_le_left _ _)
  have hp2 : ‖F p - p‖ < r := lt_of_lt_of_le hp (min_le_right _ _)
  -- the image of the open ball is open
  have hopen : IsOpen (F '' ball p r) := by
    have han : AnalyticOnNhd ℂ F (ball p r) := fun z _ => hF.analyticAt z
    rcases han.is_constant_or_isOpen (convex_ball p r).isPreconnected with ⟨w, hw⟩ | h
    · exfalso
      have hq : p + (r / 2 : ℝ) ∈ ball p r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith
      have h1 := hexp (p + (r / 2 : ℝ)) (ball_subset_closedBall hq) p
        (mem_closedBall_self hr.le)
      rw [hw _ hq, hw p (mem_ball_self hr), sub_self, norm_zero, add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
      nlinarith
    · exact h _ subset_rfl isOpen_ball
  -- points of the closed ball in the closure of the image are in the image
  have hclosed : ∀ v ∈ closedBall p r, v ∈ closure (F '' ball p r) → v ∈ F '' ball p r := by
    intro v hv hcl
    have hcpt : IsCompact (F '' closedBall p r) := (isCompact_closedBall p r).image hF.continuous
    have hv' : v ∈ F '' closedBall p r :=
      (hcpt.isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)) hcl
    obtain ⟨w, hw, rfl⟩ := hv'
    by_cases hwb : w ∈ ball p r
    · exact ⟨w, hwb, rfl⟩
    · exfalso
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, not_lt] at hwb
      have hwr : ‖w - p‖ = r := le_antisymm hw hwb
      have h1 := hexp w (by rw [mem_closedBall, dist_eq_norm]; exact hw) p
        (mem_closedBall_self hr.le)
      rw [hwr] at h1
      have h2 : ‖F w - F p‖ ≤ ‖F w - p‖ + ‖F p - p‖ := by
        calc ‖F w - F p‖ = ‖(F w - p) - (F p - p)‖ := by ring_nf
          _ ≤ ‖F w - p‖ + ‖F p - p‖ := norm_sub_le _ _
      rw [mem_closedBall, dist_eq_norm] at hv
      nlinarith
  have hsub : closedBall p r ⊆ F '' ball p r ∪ (closure (F '' ball p r))ᶜ := by
    intro v hv
    by_cases h : v ∈ closure (F '' ball p r)
    · exact Or.inl (hclosed v hv h)
    · exact Or.inr h
  have hdisj : closedBall p r ∩ (F '' ball p r ∩ (closure (F '' ball p r))ᶜ) = ∅ := by
    ext v
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro _ h1
    exact subset_closure h1
  have hFp : F p ∈ closedBall p r ∩ F '' ball p r :=
    ⟨by rw [mem_closedBall, dist_eq_norm]; exact hp2.le, p, mem_ball_self hr, rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp (convex_closedBall p r).isPreconnected _ _
    hopen isClosed_closure.isOpen_compl hsub hdisj with h | h
  · exact h
  · exact absurd (subset_closure hFp.2) (h hFp.1)

variable {c₀ p : ℂ}

/-- Inverse branches of `F_a` on a fixed ball around a repelling fixed point of `F_{c₀}`. -/
theorem exists_repelling_inverse (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∀ᶠ a in 𝓝 c₀,
      (∀ w ∈ closedBall p r, ∀ w' ∈ closedBall p r,
        μ * ‖w - w'‖ ≤ ‖(Tantibar a)^[10] w - (Tantibar a)^[10] w'‖) ∧
      ‖(Tantibar a)^[10] p - p‖ < min ((μ - 1) * r) r ∧
      ∃ G : ℂ → ℂ, (∀ v ∈ closedBall p r, G v ∈ ball p r ∧ (Tantibar a)^[10] (G v) = v) ∧
        ∀ v ∈ closedBall p r, ∀ v' ∈ closedBall p r, μ * ‖G v - G v'‖ ≤ ‖v - v'‖ := by
  obtain ⟨r, hr, μ, hμ, hexp⟩ := exists_uniform_expansion hrep
  refine ⟨r, hr, μ, hμ, ?_⟩
  have hmin : 0 < min ((μ - 1) * r) r := lt_min (by nlinarith) hr
  have hFp : ∀ᶠ a in 𝓝 c₀, ‖(Tantibar a)^[10] p - p‖ < min ((μ - 1) * r) r := by
    have hc : ContinuousAt (fun a : ℂ => (Tantibar a)^[10] p - p) c₀ :=
      ((Submission.Seed.Mandelbar.continuous_iterate_tantibar 10).comp
        (continuous_id.prodMk continuous_const)).continuousAt.sub continuousAt_const
    have h0 : ‖(fun a : ℂ => (Tantibar a)^[10] p - p) c₀‖ < min ((μ - 1) * r) r := by
      simp only [hp, sub_self, norm_zero]
      exact hmin
    exact hc.norm.eventually_lt continuousAt_const h0
  filter_upwards [hexp, hFp] with a ha hap
  refine ⟨ha, hap, ?_⟩
  have hcover := closedBall_subset_image_of_expanding
    (Submission.Obl.attachment_periodic_access_height.differentiable_iterate_ten a) hr hμ ha hap
  choose! G hG using fun v (hv : v ∈ closedBall p r) => hcover hv
  refine ⟨G, fun v hv => hG v hv, fun v hv v' hv' => ?_⟩
  have h := ha (G v) (ball_subset_closedBall (hG v hv).1) (G v') (ball_subset_closedBall (hG v' hv').1)
  rwa [(hG v hv).2, (hG v' hv').2] at h

/-- A map of a closed ball into itself contracting by `μ⁻¹` has a fixed point to which its
iterates converge geometrically. -/
theorem exists_fixed_of_contracting {G : ℂ → ℂ} {p : ℂ} {r μ : ℝ} (hμ : 1 < μ)
    (hmaps : ∀ v ∈ closedBall p r, G v ∈ closedBall p r)
    (hcon : ∀ v ∈ closedBall p r, ∀ v' ∈ closedBall p r, μ * ‖G v - G v'‖ ≤ ‖v - v'‖)
    (hp : p ∈ closedBall p r) :
    ∃ q ∈ closedBall p r, G q = q ∧
      ∀ n : ℕ, ∀ v ∈ closedBall p r, μ ^ n * ‖G^[n] v - q‖ ≤ ‖v - q‖ := by
  have hμ0 : 0 < μ := by linarith
  have hiter : ∀ n, ∀ v ∈ closedBall p r, G^[n] v ∈ closedBall p r := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact hmaps _ (ih v hv)
  set x : ℕ → ℂ := fun n => G^[n] p with hxdef
  have hx : ∀ n, x n ∈ closedBall p r := fun n => hiter n p hp
  have hxs : ∀ n, x (n + 1) = G (x n) := by
    intro n
    simp only [hxdef]
    rw [Function.iterate_succ_apply']
  have hstep : ∀ n, dist (x n) (x (n + 1)) ≤ dist (x 0) (x 1) * (1 / μ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := hcon (x n) (hx n) (x (n + 1)) (hx (n + 1))
      rw [← hxs n, ← hxs (n + 1)] at h3
      simp only [dist_eq_norm] at ih ⊢
      rw [pow_succ]
      have h4 : ‖x (n + 1) - x (n + 1 + 1)‖ ≤ ‖x n - x (n + 1)‖ / μ := by
        rw [le_div_iff₀ hμ0]
        linarith
      calc ‖x (n + 1) - x (n + 1 + 1)‖ ≤ ‖x n - x (n + 1)‖ / μ := h4
        _ ≤ ‖x 0 - x 1‖ * (1 / μ) ^ n / μ := by gcongr
        _ = ‖x 0 - x 1‖ * ((1 / μ) ^ n * (1 / μ)) := by ring
  have hcauchy : CauchySeq x :=
    cauchySeq_of_le_geometric (1 / μ) (dist (x 0) (x 1))
      (by rw [div_lt_one hμ0]; exact hμ) hstep
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hqB : q ∈ closedBall p r :=
    isClosed_closedBall.mem_of_tendsto hq (Eventually.of_forall hx)
  have hGq : G q = q := by
    have h1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 q) := hq.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => x (n + 1)) atTop (𝓝 (G q)) := by
      have : (fun n => x (n + 1)) = fun n => G (x n) := funext hxs
      rw [this]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h3 := hcon (x n) (hx n) q hqB
      have h4 := hN n hn
      rw [dist_eq_norm] at h4 ⊢
      have : ‖G (x n) - G q‖ ≤ ‖x n - q‖ / μ := by
        rw [le_div_iff₀ hμ0]
        linarith
      calc ‖G (x n) - G q‖ ≤ ‖x n - q‖ / μ := this
        _ ≤ ‖x n - q‖ := div_le_self (norm_nonneg _) hμ.le
        _ < ε := h4
    exact tendsto_nhds_unique h2 h1
  refine ⟨q, hqB, hGq, fun n => ?_⟩
  induction n with
  | zero => intro v _; simp
  | succ n ih =>
    intro v hv
    have h1 := hcon (G^[n] v) (hiter n v hv) q hqB
    rw [hGq, ← Function.iterate_succ_apply' G n v] at h1
    have h2 := ih v hv
    rw [pow_succ]
    nlinarith [norm_nonneg (G^[n + 1] v - q), pow_pos hμ0 n]

/-- **Continuation of a repelling fixed point.** For parameters `a` near `c₀`, `F_a` has a fixed
point `q` near the repelling fixed point `p` of `F_{c₀}`, with `(μ - 1) ‖q - p‖ ≤ ‖F_a p - p‖`,
and an inverse branch `G` on `B̄(p, r)` fixing `q` whose iterates converge to `q` geometrically. -/
theorem exists_repelling_continuation (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∀ᶠ a in 𝓝 c₀, ∃ q ∈ closedBall p r, (Tantibar a)^[10] q = q ∧
      (μ - 1) * ‖q - p‖ ≤ ‖(Tantibar a)^[10] p - p‖ ∧
      ∃ G : ℂ → ℂ, (∀ v ∈ closedBall p r, G v ∈ ball p r ∧ (Tantibar a)^[10] (G v) = v) ∧
        G q = q ∧ ∀ n : ℕ, ∀ v ∈ closedBall p r, μ ^ n * ‖G^[n] v - q‖ ≤ ‖v - q‖ := by
  obtain ⟨r, hr, μ, hμ, hev⟩ := exists_repelling_inverse hp hrep
  refine ⟨r, hr, μ, hμ, ?_⟩
  filter_upwards [hev] with a ⟨hexp, _, G, hG, hcon⟩
  obtain ⟨q, hqB, hGq, hiter⟩ := exists_fixed_of_contracting hμ
    (fun v hv => ball_subset_closedBall (hG v hv).1) hcon (mem_closedBall_self hr.le)
  have hFq : (Tantibar a)^[10] q = q := by
    have := (hG q hqB).2
    rwa [hGq] at this
  refine ⟨q, hqB, hFq, ?_, G, hG, hGq, hiter⟩
  have h1 := hexp q hqB p (mem_closedBall_self hr.le)
  rw [hFq] at h1
  have h2 : ‖q - (Tantibar a)^[10] p‖ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := by
    calc ‖q - (Tantibar a)^[10] p‖ = ‖(q - p) - ((Tantibar a)^[10] p - p)‖ := by ring_nf
      _ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := norm_sub_le _ _
  nlinarith

/-- **Rays approach the continued repelling point.** If the ray of angle `k / 1023` of a
Mandelbar parameter `c₀` lands at a repelling fixed point `p` of `F_{c₀}`, then for every
parameter `a` near `c₀` (escaping or not) `F_a` has a fixed point `q` near `p`, and the ray of `a`
approaches `q` geometrically as far down as it is defined: `μ^n ‖ray_a(s) - q‖ ≤ 2r` whenever
`s + n ≤ S` and `s` is above the critical level of `a`. -/
theorem ray_near_continuation (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∃ S : ℝ, ∀ᶠ a in 𝓝 c₀, ∃ q ∈ closedBall p r,
      (Tantibar a)^[10] q = q ∧ (μ - 1) * ‖q - p‖ ≤ ‖(Tantibar a)^[10] p - p‖ ∧
      ∀ n : ℕ, ∀ s : ℝ, s + n ≤ S → green a 0 < (1024 : ℝ) ^ s →
        μ ^ n * ‖ray (bchart a) k s - q‖ ≤ 2 * r := by
  obtain ⟨r, hr, μ, hμ, hev⟩ := exists_repelling_inverse hp hrep
  obtain ⟨S, hS⟩ := ray_tail_near_repelling hc₀ k hland hp hrep hr
  refine ⟨r, hr, μ, hμ, S, ?_⟩
  filter_upwards [hev, hS] with a ⟨hexp, _, G, hG, hcon⟩ htail
  obtain ⟨q, hqB, hGq, hiter⟩ := exists_fixed_of_contracting hμ
    (fun v hv => ball_subset_closedBall (hG v hv).1) hcon (mem_closedBall_self hr.le)
  have hFq : (Tantibar a)^[10] q = q := by
    have := (hG q hqB).2
    rwa [hGq] at this
  refine ⟨q, hqB, hFq, ?_, ?_⟩
  · have h1 := hexp q hqB p (mem_closedBall_self hr.le)
    rw [hFq] at h1
    have h2 : ‖q - (Tantibar a)^[10] p‖ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := by
      calc ‖q - (Tantibar a)^[10] p‖ = ‖(q - p) - ((Tantibar a)^[10] p - p)‖ := by ring_nf
        _ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := norm_sub_le _ _
    nlinarith
  · -- the ray is in the ball below `S`, and each unit step back is the inverse branch
    have hdom : ∀ s t : ℝ, s ≤ t → green a 0 < (1024 : ℝ) ^ s → green a 0 < (1024 : ℝ) ^ t :=
      fun s t hst hs => lt_of_lt_of_le hs (Real.rpow_le_rpow_of_exponent_le (by norm_num) hst)
    have hinB : ∀ s : ℝ, s ≤ S → green a 0 < (1024 : ℝ) ^ s →
        ray (bchart a) k s ∈ closedBall p r := by
      intro s hs hsd
      rw [mem_closedBall, dist_eq_norm]
      exact (htail s hs hsd).le
    have hback : ∀ s : ℝ, s + 1 ≤ S → green a 0 < (1024 : ℝ) ^ s →
        ray (bchart a) k s = G (ray (bchart a) k (s + 1)) := by
      intro s hs hsd
      have hsd1 := hdom s (s + 1) (by linarith) hsd
      have hv := hinB (s + 1) hs hsd1
      have hw := hinB s (by linarith) hsd
      have h1 := hexp (ray (bchart a) k s) hw (G (ray (bchart a) k (s + 1)))
        (ball_subset_closedBall (hG _ hv).1)
      rw [bchart_ray_ten k hsd, (hG _ hv).2, sub_self, norm_zero] at h1
      have h2 : ‖ray (bchart a) k s - G (ray (bchart a) k (s + 1))‖ = 0 := by
        have := norm_nonneg (ray (bchart a) k s - G (ray (bchart a) k (s + 1)))
        nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp h2)
    have hpull : ∀ n : ℕ, ∀ s : ℝ, s + n ≤ S → green a 0 < (1024 : ℝ) ^ s →
        ray (bchart a) k s = G^[n] (ray (bchart a) k (s + n)) := by
      intro n
      induction n with
      | zero => intro s _ _; simp
      | succ n ih =>
        intro s hs hsd
        push_cast at hs
        rw [hback s (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) hsd,
          ih (s + 1) (by linarith) (hdom s (s + 1) (by linarith) hsd),
          Function.iterate_succ_apply']
        congr 2
        push_cast
        ring_nf
    intro n s hs hsd
    rw [hpull n s hs hsd]
    have hv := hinB (s + n) hs (hdom s (s + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hsd)
    have h1 := hiter n _ hv
    have h2 : ‖ray (bchart a) k (s + n) - q‖ ≤ 2 * r := by
      rw [mem_closedBall, dist_eq_norm] at hv hqB
      calc ‖ray (bchart a) k (s + n) - q‖ = ‖(ray (bchart a) k (s + n) - p) - (q - p)‖ := by
            ring_nf
        _ ≤ ‖ray (bchart a) k (s + n) - p‖ + ‖q - p‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    linarith

/-- For Mandelbar parameters near `c₀` the ray lands exactly at the continued fixed point. -/
theorem ray_lands_at_continuation (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∀ᶠ a in 𝓝 c₀, ∃ q ∈ closedBall p r,
      (Tantibar a)^[10] q = q ∧ (μ - 1) * ‖q - p‖ ≤ ‖(Tantibar a)^[10] p - p‖ ∧
      (a ∈ Mandelbar → Tendsto (ray (bchart a) k) atBot (𝓝 q)) := by
  obtain ⟨r, hr, μ, hμ, S, hev⟩ := ray_near_continuation hc₀ k hland hp hrep
  refine ⟨r, hr, μ, hμ, ?_⟩
  filter_upwards [hev] with a ⟨q, hqB, hFq, hqp, hray⟩
  refine ⟨q, hqB, hFq, hqp, fun haM => ?_⟩
  have h0 : green a 0 = 0 := (mem_mandelbar_iff_green a).mp haM
  have hpos : ∀ s : ℝ, green a 0 < (1024 : ℝ) ^ s := fun s => by rw [h0]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `n` with `2r / μ^n < ε`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * r < ε * μ ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * r / ε) hμ
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hε] at hn
    linarith
  filter_upwards [Iic_mem_atBot (S - n)] with s hs
  have h1 := hray n s (by simp only [mem_Iic] at hs; linarith) (hpos s)
  rw [dist_eq_norm]
  have hμn : 0 < μ ^ n := pow_pos (by linarith) n
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The Green function along a ray, where the ray is defined. -/
lemma green_ray (a : ℂ) (k : ℤ) {s : ℝ} (hs : green a 0 < (1024 : ℝ) ^ s) :
    green a (ray (bchart a) k s) = (1024 : ℝ) ^ s := by
  have hm := bchart_ray_mem_bdom k hs
  rw [green_eq_log_bchart a _ (by rw [bchart_source]; exact hm), ray,
    (bchart a).right_inv (rayPoint_mem_bchart_target k hs), norm_rayPoint, Real.log_exp]

/-- Below a fixed time the ray is the image of a later piece under iterates of the inverse
branch. -/
lemma ray_eq_inverse_iterate {a : ℂ} {k : ℤ} {G : ℂ → ℂ} {r μ S : ℝ} (hμ : 1 < μ)
    (hexp : ∀ w ∈ closedBall p r, ∀ w' ∈ closedBall p r,
      μ * ‖w - w'‖ ≤ ‖(Tantibar a)^[10] w - (Tantibar a)^[10] w'‖)
    (hG : ∀ v ∈ closedBall p r, G v ∈ ball p r ∧ (Tantibar a)^[10] (G v) = v)
    (htail : ∀ s ≤ S, green a 0 < (1024 : ℝ) ^ s → ‖ray (bchart a) k s - p‖ < r) :
    ∀ n : ℕ, ∀ s : ℝ, s + n ≤ S → green a 0 < (1024 : ℝ) ^ s →
      ray (bchart a) k s = G^[n] (ray (bchart a) k (s + n)) := by
  have hdom : ∀ s t : ℝ, s ≤ t → green a 0 < (1024 : ℝ) ^ s → green a 0 < (1024 : ℝ) ^ t :=
    fun s t hst hs => lt_of_lt_of_le hs (Real.rpow_le_rpow_of_exponent_le (by norm_num) hst)
  have hinB : ∀ s : ℝ, s ≤ S → green a 0 < (1024 : ℝ) ^ s →
      ray (bchart a) k s ∈ closedBall p r := by
    intro s hs hsd
    rw [mem_closedBall, dist_eq_norm]
    exact (htail s hs hsd).le
  have hback : ∀ s : ℝ, s + 1 ≤ S → green a 0 < (1024 : ℝ) ^ s →
      ray (bchart a) k s = G (ray (bchart a) k (s + 1)) := by
    intro s hs hsd
    have hsd1 := hdom s (s + 1) (by linarith) hsd
    have hv := hinB (s + 1) hs hsd1
    have hw := hinB s (by linarith) hsd
    have h1 := hexp (ray (bchart a) k s) hw (G (ray (bchart a) k (s + 1)))
      (ball_subset_closedBall (hG _ hv).1)
    rw [bchart_ray_ten k hsd, (hG _ hv).2, sub_self, norm_zero] at h1
    have h2 : ‖ray (bchart a) k s - G (ray (bchart a) k (s + 1))‖ = 0 := by
      have := norm_nonneg (ray (bchart a) k s - G (ray (bchart a) k (s + 1)))
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  intro n
  induction n with
  | zero => intro s _ _; simp
  | succ n ih =>
    intro s hs hsd
    push_cast at hs
    rw [hback s (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) hsd,
      ih (s + 1) (by linarith) (hdom s (s + 1) (by linarith) hsd),
      Function.iterate_succ_apply']
    congr 2
    push_cast
    ring_nf

/-- **Pulled back rays.** For parameters `a` near `c₀` (escaping or not) the fundamental segment
`ray_a([S - 1, S])` lies in the ball around the repelling landing point `p`, and its images under
the iterates `G^[n]` of the inverse branch continue the ray below its critical level. The pieces
glue (`G^[n+1] (ray_a S) = G^[n] (ray_a (S - 1))`), have Green function `1024^(s - n)`, agree
with the ray wherever it is defined, and converge geometrically to the continued fixed point `q`:
the pulled back ray lands at `q`. -/
theorem pulled_back_ray (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∃ S : ℝ, ∀ᶠ a in 𝓝 c₀, ∃ q ∈ closedBall p r,
      (Tantibar a)^[10] q = q ∧ (μ - 1) * ‖q - p‖ ≤ ‖(Tantibar a)^[10] p - p‖ ∧
      ∃ G : ℂ → ℂ, (∀ v ∈ closedBall p r, G v ∈ ball p r ∧ (Tantibar a)^[10] (G v) = v) ∧
        (∀ v ∈ closedBall p r, ∀ v' ∈ closedBall p r, μ * ‖G v - G v'‖ ≤ ‖v - v'‖) ∧
        G q = q ∧
        (∀ s ∈ Icc (S - 1) S, green a 0 < (1024 : ℝ) ^ s ∧
          ray (bchart a) k s ∈ closedBall p r) ∧
        (∀ n : ℕ, ∀ s ∈ Icc (S - 1) S, μ ^ n * ‖G^[n] (ray (bchart a) k s) - q‖ ≤ 2 * r) ∧
        (∀ n : ℕ, ∀ s ∈ Icc (S - 1) S,
          green a (G^[n] (ray (bchart a) k s)) = (1024 : ℝ) ^ (s - n)) ∧
        (∀ n : ℕ, G^[n + 1] (ray (bchart a) k S) = G^[n] (ray (bchart a) k (S - 1))) ∧
        (∀ n : ℕ, ∀ s : ℝ, s + n ≤ S → green a 0 < (1024 : ℝ) ^ s →
          ray (bchart a) k s = G^[n] (ray (bchart a) k (s + n))) := by
  obtain ⟨r, hr, μ, hμ, hev⟩ := exists_repelling_inverse hp hrep
  obtain ⟨S, hS⟩ := ray_tail_near_repelling hc₀ k hland hp hrep hr
  refine ⟨r, hr, μ, hμ, S, ?_⟩
  have hg0 : ∀ᶠ a in 𝓝 c₀, green a 0 < (1024 : ℝ) ^ (S - 1) := by
    have h0 : green c₀ 0 < (1024 : ℝ) ^ (S - 1) := by
      rw [(mem_mandelbar_iff_green c₀).mp hc₀]
      positivity
    exact continuous_green_zero.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [hev, hS, hg0] with a ⟨hexp, _, G, hG, hcon⟩ htail hga
  obtain ⟨q, hqB, hGq, hiter⟩ := exists_fixed_of_contracting hμ
    (fun v hv => ball_subset_closedBall (hG v hv).1) hcon (mem_closedBall_self hr.le)
  have hFq : (Tantibar a)^[10] q = q := by
    have := (hG q hqB).2
    rwa [hGq] at this
  have hdomI : ∀ s ∈ Icc (S - 1) S, green a 0 < (1024 : ℝ) ^ s := fun s hs =>
    lt_of_lt_of_le hga (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.1)
  have hinI : ∀ s ∈ Icc (S - 1) S, ray (bchart a) k s ∈ closedBall p r := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm]
    exact (htail s hs.2 (hdomI s hs)).le
  have hpull := ray_eq_inverse_iterate hμ hexp hG htail
  have hmaps : ∀ n : ℕ, ∀ v ∈ closedBall p r, G^[n] v ∈ closedBall p r := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact ball_subset_closedBall (hG _ (ih v hv)).1
  have hgreenG : ∀ v ∈ closedBall p r, green a (G v) = green a v / 1024 := by
    intro v hv
    have h := green_iterate a (G v) 10
    rw [(hG v hv).2] at h
    rw [h]
    norm_num
  refine ⟨q, hqB, hFq, ?_, G, hG, hcon, hGq, fun s hs => ⟨hdomI s hs, hinI s hs⟩, ?_, ?_, ?_,
    hpull⟩
  · have h1 := hexp q hqB p (mem_closedBall_self hr.le)
    rw [hFq] at h1
    have h2 : ‖q - (Tantibar a)^[10] p‖ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := by
      calc ‖q - (Tantibar a)^[10] p‖ = ‖(q - p) - ((Tantibar a)^[10] p - p)‖ := by ring_nf
        _ ≤ ‖q - p‖ + ‖(Tantibar a)^[10] p - p‖ := norm_sub_le _ _
    nlinarith
  · intro n s hs
    have hv := hinI s hs
    have h1 := hiter n _ hv
    have h2 : ‖ray (bchart a) k s - q‖ ≤ 2 * r := by
      rw [mem_closedBall, dist_eq_norm] at hv hqB
      calc ‖ray (bchart a) k s - q‖ = ‖(ray (bchart a) k s - p) - (q - p)‖ := by ring_nf
        _ ≤ ‖ray (bchart a) k s - p‖ + ‖q - p‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    linarith
  · intro n s hs
    induction n with
    | zero => simp [green_ray a k (hdomI s hs)]
    | succ n ih =>
      rw [Function.iterate_succ_apply', hgreenG _ (hmaps n _ (hinI s hs)), ih]
      push_cast
      rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_one]
      field_simp
  · intro n
    rw [Function.iterate_succ_apply]
    congr 1
    have := hpull 1 (S - 1) (by norm_num) (hdomI (S - 1) ⟨le_rfl, by linarith⟩)
    rw [this]
    norm_num

end Submission.Obl.attachment_periodic_access_height
