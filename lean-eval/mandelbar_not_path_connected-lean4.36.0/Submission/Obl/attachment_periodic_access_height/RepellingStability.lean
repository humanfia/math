import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherRays
import Submission.Obl.attachment_periodic_access_height.ParameterUnique

/-!
# Stability of ray landing at a repelling point

If the ray of angle `k / 1023` of a Mandelbar parameter `c₀` lands at a repelling fixed point
`p` of `f_{c₀}^10`, then for all parameters `a` near `c₀` (escaping or not) the whole tail of the
ray of `a` below a fixed potential stays near `p`. Consequently `c₀` cannot be an accumulation
point of the parameter ray of that angle (the critical value would have to be `p`, making the
critical point periodic).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma differentiable_iterate_two_mul (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Tantibar c)^[2 * n]) := by
  rw [iterate_two_mul]
  exact (Polynomial.differentiable _).iterate n

lemma differentiable_iterate_ten (c : ℂ) : Differentiable ℂ ((Tantibar c)^[10]) := by
  simpa using differentiable_iterate_two_mul c 5

/-! ### Uniform expansion near a repelling fixed point -/

theorem exists_uniform_expansion {c₀ p : ℂ} (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∃ μ > 1, ∀ᶠ a in 𝓝 c₀, ∀ w ∈ closedBall p r, ∀ w' ∈ closedBall p r,
      μ * ‖w - w'‖ ≤ ‖(Tantibar a)^[10] w - (Tantibar a)^[10] w'‖ := by
  set F₀ := (Tantibar c₀)^[10]
  set L₀ := deriv F₀ p
  set η := (‖L₀‖ - 1) / 2
  have hη : 0 < η := by simp only [η]; linarith
  -- continuity of the derivative of `F₀` at `p`
  have hcd : ContinuousAt (deriv F₀) p :=
    ((differentiable_iterate_ten c₀).analyticAt p |>.deriv).continuousAt
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp
    (hcd.eventually (Metric.ball_mem_nhds L₀ (half_pos hη)))
  set r := r₁ / 3
  have hr : 0 < r := by simp only [r]; positivity
  -- uniform closeness of `F_a` to `F₀` on a compact ball
  have hK : IsCompact (closedBall p (2 * r)) := isCompact_closedBall p (2 * r)
  have hunif : ∀ᶠ a in 𝓝 c₀, ∀ w ∈ closedBall p (2 * r),
      ‖(Tantibar a)^[10] w - F₀ w‖ ≤ η * r / 2 := by
    refine hK.eventually_forall_of_forall_eventually (x₀ := c₀)
      (P := fun a w => ‖(Tantibar a)^[10] w - F₀ w‖ ≤ η * r / 2) fun w _ => ?_
    have hc : ContinuousAt (fun q : ℂ × ℂ => (Tantibar q.1)^[10] q.2 - F₀ q.2) (c₀, w) :=
      ((continuous_iterate_tantibar 10).continuousAt).sub
        ((differentiable_iterate_ten c₀).continuous.continuousAt.comp continuous_snd.continuousAt)
    have ht : Tendsto (fun q : ℂ × ℂ => (Tantibar q.1)^[10] q.2 - F₀ q.2) (𝓝 (c₀, w)) (𝓝 0) := by
      convert hc.tendsto using 2; simp [F₀]
    exact (ht.eventually (Metric.closedBall_mem_nhds (0 : ℂ)
      (show (0 : ℝ) < η * r / 2 by positivity))).mono fun q hq => mem_closedBall_zero_iff.mp hq
  refine ⟨r, hr, ‖L₀‖ - η, by simp only [η]; linarith, ?_⟩
  filter_upwards [hunif] with a ha
  -- derivative estimate on `closedBall p r`
  set g := fun w => (Tantibar a)^[10] w - L₀ * w
  have hgd : ∀ w ∈ closedBall p r, DifferentiableAt ℂ g w := fun w _ =>
    ((differentiable_iterate_ten a) w).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hgder : ∀ w ∈ closedBall p r, ‖deriv g w‖ ≤ η := by
    intro w hw
    have hderiv_g : deriv g w = deriv ((Tantibar a)^[10]) w - L₀ := by
      have h := ((differentiable_iterate_ten a) w).hasDerivAt.sub ((hasDerivAt_id w).const_mul L₀)
      simp only [mul_one] at h
      exact h.deriv
    -- Cauchy estimate for `F_a - F₀`
    have hdiff : Differentiable ℂ (fun v => (Tantibar a)^[10] v - F₀ v) :=
      (differentiable_iterate_ten a).sub (differentiable_iterate_ten c₀)
    have hsph : ∀ z ∈ sphere w r, ‖(Tantibar a)^[10] z - F₀ z‖ ≤ η * r / 2 := by
      intro z hz
      apply ha z
      rw [mem_closedBall]
      rw [mem_sphere] at hz
      have := dist_triangle z w p
      rw [mem_closedBall] at hw
      linarith
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff.diffContOnCl hsph
    have hsplit : deriv (fun v => (Tantibar a)^[10] v - F₀ v) w =
        deriv ((Tantibar a)^[10]) w - deriv F₀ w :=
      deriv_sub ((differentiable_iterate_ten a) w) ((differentiable_iterate_ten c₀) w)
    rw [hsplit] at hC
    have hwball : w ∈ ball p r₁ := by
      rw [mem_ball]; rw [mem_closedBall] at hw; simp only [r] at hw; linarith
    have hnear : dist (deriv F₀ w) L₀ < η / 2 := hball hwball
    rw [dist_eq_norm] at hnear
    rw [hderiv_g]
    calc ‖deriv ((Tantibar a)^[10]) w - L₀‖
        ≤ ‖deriv ((Tantibar a)^[10]) w - deriv F₀ w‖ + ‖deriv F₀ w - L₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η * r / 2 / r + η / 2 := add_le_add hC hnear.le
      _ = η := by field_simp; ring
  intro w hw w' hw'
  have hmv := (convex_closedBall p r).norm_image_sub_le_of_norm_deriv_le hgd hgder hw' hw
  simp only [g] at hmv
  have : ‖(Tantibar a)^[10] w - (Tantibar a)^[10] w'‖ ≥ ‖L₀‖ * ‖w - w'‖ - η * ‖w - w'‖ := by
    have h1 : (Tantibar a)^[10] w - (Tantibar a)^[10] w' =
        L₀ * (w - w') + (((Tantibar a)^[10] w - L₀ * w) - ((Tantibar a)^[10] w' - L₀ * w')) := by
      ring
    rw [h1]
    have h2 := norm_add_le (L₀ * (w - w') + (((Tantibar a)^[10] w - L₀ * w) -
      ((Tantibar a)^[10] w' - L₀ * w'))) (-(((Tantibar a)^[10] w - L₀ * w) -
      ((Tantibar a)^[10] w' - L₀ * w')))
    rw [norm_neg, add_neg_cancel_right, norm_mul] at h2
    linarith
  nlinarith [norm_nonneg (w - w')]

/-! ### Rays of nearby parameters -/

lemma rayPoint_mem_bchart_target {a : ℂ} (k : ℤ) {s : ℝ} (hs : green a 0 < (1024 : ℝ) ^ s) :
    rayPoint k s ∈ (bchart a).target := by
  rw [bchart_target, mem_ofPred_eq, norm_rayPoint]
  exact Real.exp_lt_exp.mpr hs

lemma bchart_ray_mem_bdom {a : ℂ} (k : ℤ) {s : ℝ} (hs : green a 0 < (1024 : ℝ) ^ s) :
    ray (bchart a) k s ∈ bdom a := by
  have h : ray (bchart a) k s ∈ (bchart a).source :=
    (bchart a).map_target (rayPoint_mem_bchart_target k hs)
  rw [bchart_source] at h
  exact h

lemma bott_iterate_ten {a w : ℂ} (hw : w ∈ bdom a) :
    bott a ((Tantibar a)^[10] w) = bott a w ^ 1024 := by
  rw [bott_iterate hw 10]
  have := antiholomorphic_square_even (bott a w) 5
  simpa using this

/-- The rays of every parameter are `f^10`-equivariant where defined. -/
theorem bchart_ray_ten {a : ℂ} (k : ℤ) {s : ℝ} (hs : green a 0 < (1024 : ℝ) ^ s) :
    (Tantibar a)^[10] (ray (bchart a) k s) = ray (bchart a) k (s + 1) := by
  have hs1 : green a 0 < (1024 : ℝ) ^ (s + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1024 by norm_num) s
    nlinarith [green_nonneg a 0]
  have hm := bchart_ray_mem_bdom k hs
  have hm1 := bchart_ray_mem_bdom k hs1
  have hF : (Tantibar a)^[10] (ray (bchart a) k s) ∈ bdom a := iterate_mem_bdom hm 10
  apply injOn_bott a hF hm1
  rw [bott_iterate_ten hm, ← bchart_apply, ← bchart_apply]
  unfold ray
  rw [(bchart a).right_inv (rayPoint_mem_bchart_target k hs),
    (bchart a).right_inv (rayPoint_mem_bchart_target k hs1), rayPoint_pow]

lemma continuousOn_bchart_ray (a : ℂ) (k : ℤ) :
    ContinuousOn (ray (bchart a) k) {s : ℝ | green a 0 < (1024 : ℝ) ^ s} := by
  apply (bchart a).continuousOn_symm.comp (continuous_rayPoint k).continuousOn
  intro s hs
  exact rayPoint_mem_bchart_target k hs

lemma isOpen_ray_domain (a : ℂ) : IsOpen {s : ℝ | green a 0 < (1024 : ℝ) ^ s} :=
  isOpen_lt continuous_const (Real.continuous_const_rpow (by norm_num))

lemma ordConnected_ray_domain (a : ℂ) : OrdConnected {s : ℝ | green a 0 < (1024 : ℝ) ^ s} := by
  constructor
  intro x hx y _ t ht
  exact lt_of_lt_of_le hx (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.1)

/-- Tails of nearby rays stay near a repelling landing point. -/
theorem ray_tail_near_repelling {c₀ : ℂ} (hc₀ : c₀ ∈ Mandelbar) (k : ℤ) {p : ℂ}
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, ∀ᶠ a in 𝓝 c₀, ∀ s ≤ S, green a 0 < (1024 : ℝ) ^ s →
      ‖ray (bchart a) k s - p‖ < ε := by
  obtain ⟨r, hr, μ, hμ, hexp⟩ := exists_uniform_expansion hrep
  set ρ := min (r / 2) (ε / 2)
  have hρ : 0 < ρ := by simp only [ρ]; positivity
  have hρr : ρ ≤ r := by simp only [ρ]; linarith [min_le_left (r / 2) (ε / 2)]
  have hρε : ρ < ε := by simp only [ρ]; linarith [min_le_right (r / 2) (ε / 2)]
  -- `F_a p` is close to `p`
  have hFp : ∀ᶠ a in 𝓝 c₀, ‖(Tantibar a)^[10] p - p‖ < (μ - 1) * ρ := by
    have hc : ContinuousAt (fun a : ℂ => (Tantibar a)^[10] p - p) c₀ :=
      ((continuous_iterate_tantibar 10).comp (continuous_id.prodMk continuous_const)).continuousAt.sub
        continuousAt_const
    have ht : Tendsto (fun a : ℂ => (Tantibar a)^[10] p - p) (𝓝 c₀) (𝓝 0) := by
      convert hc.tendsto using 2; simp [hp]
    have hpos : (0 : ℝ) < (μ - 1) * ρ := by
      have : 0 < μ - 1 := by linarith
      positivity
    exact (ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos)).mono
      fun a ha => mem_ball_zero_iff.mp ha
  -- the base interval
  obtain ⟨S₀, -, hS₀⟩ := (atBot_basis.tendsto_iff Metric.nhds_basis_ball).mp hland (ρ / 2)
    (half_pos hρ)
  set S := S₀
  have hbase : ∀ᶠ a in 𝓝 c₀, ∀ t ∈ Icc (S - 1) S, ‖ray (bchart a) k t - p‖ < ρ := by
    have hu := bchart_ray_tendstoUniformlyOn k hc₀ (isCompact_Icc (a := S - 1) (b := S))
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu (ρ / 2) (half_pos hρ)] with a ha t ht
    have h1 := ha t ht
    have h2 := hS₀ t (by simp only [mem_Iic]; exact ht.2)
    rw [mem_ball, dist_eq_norm] at h2
    rw [dist_eq_norm] at h1
    calc ‖ray (bchart a) k t - p‖
        ≤ ‖ray (bchart a) k t - ray (bchart c₀) k t‖ + ‖ray (bchart c₀) k t - p‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ / 2 + ρ / 2 := by
          rw [norm_sub_rev] at h1; exact add_lt_add h1 h2
      _ = ρ := by ring
  refine ⟨S, ?_⟩
  filter_upwards [hexp, hFp, hbase] with a ha hap hab
  -- induction over unit intervals
  have key : ∀ m : ℕ, ∀ t ∈ Icc (S - 1 - m) (S - m), green a 0 < (1024 : ℝ) ^ t →
      ‖ray (bchart a) k t - p‖ < ρ := by
    intro m
    induction m with
    | zero => intro t ht _; exact hab t (by simpa using ht)
    | succ m ih =>
      intro t ht hdom
      set J := Icc (S - 1 - (m + 1 : ℕ)) (S - (m + 1 : ℕ)) ∩ {s : ℝ | green a 0 < (1024 : ℝ) ^ s}
      set O := {s : ℝ | green a 0 < (1024 : ℝ) ^ s}
      set u := O ∩ (ray (bchart a) k) ⁻¹' ball p ρ
      have hJc : IsPreconnected J :=
        ((ordConnected_Icc).inter (ordConnected_ray_domain a)).isPreconnected
      have hu : IsOpen u := (continuousOn_bchart_ray a k).isOpen_inter_preimage
        (isOpen_ray_domain a) isOpen_ball
      have htop : S - (m + 1 : ℕ) ∈ J := by
        refine ⟨⟨by push_cast; linarith, le_rfl⟩, ?_⟩
        show green a 0 < (1024 : ℝ) ^ (S - ((m + 1 : ℕ) : ℝ))
        exact lt_of_lt_of_le hdom (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2)
      have hstep : ∀ s ∈ J, ‖ray (bchart a) k s - p‖ ≤ ρ → ‖ray (bchart a) k s - p‖ < ρ := by
        intro s hs hsle
        have hs1 : s + 1 ∈ Icc (S - 1 - m) (S - m) := by
          obtain ⟨⟨h1, h2⟩, _⟩ := hs
          push_cast at h1 h2
          constructor <;> linarith
        have hdom1 : green a 0 < (1024 : ℝ) ^ (s + 1) := by
          have := hs.2
          exact lt_of_lt_of_le this (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hnext := ih (s + 1) hs1 hdom1
        rw [← bchart_ray_ten k hs.2] at hnext
        have hw : ray (bchart a) k s ∈ closedBall p r := by
          rw [mem_closedBall, dist_eq_norm]; linarith
        have hexp' := ha _ hw p (mem_closedBall_self hr.le)
        have : ‖(Tantibar a)^[10] (ray (bchart a) k s) - (Tantibar a)^[10] p‖ < μ * ρ := by
          calc ‖(Tantibar a)^[10] (ray (bchart a) k s) - (Tantibar a)^[10] p‖
              ≤ ‖(Tantibar a)^[10] (ray (bchart a) k s) - p‖ + ‖p - (Tantibar a)^[10] p‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ρ + (μ - 1) * ρ := by
                rw [norm_sub_rev p]; exact add_lt_add hnext hap
            _ = μ * ρ := by ring
        have := lt_of_le_of_lt hexp' this
        exact lt_of_mul_lt_mul_left this (by linarith)
      have hsub : J ⊆ u := by
        apply hJc.subset_of_closure_inter_subset hu
        · refine ⟨_, htop, htop.2, ?_⟩
          show ray (bchart a) k (S - ((m + 1 : ℕ) : ℝ)) ∈ ball p ρ
          rw [mem_ball, dist_eq_norm]
          have hm' : S - ((m + 1 : ℕ) : ℝ) ∈ Icc (S - 1 - m) (S - m) := by
            push_cast; constructor <;> linarith
          exact ih _ hm' htop.2
        · rintro s ⟨hscl, hsJ⟩
          refine ⟨hsJ.2, ?_⟩
          have hcont : ContinuousAt (ray (bchart a) k) s :=
            (continuousOn_bchart_ray a k).continuousAt ((isOpen_ray_domain a).mem_nhds hsJ.2)
          have hle : ‖ray (bchart a) k s - p‖ ≤ ρ := by
            have hmem : ray (bchart a) k s ∈ closure (ball p ρ) := by
              have h1 := hcont.continuousWithinAt.mem_closure_image hscl
              refine closure_mono ?_ h1
              rintro _ ⟨x, hx, rfl⟩
              have hx' : x ∈ O ∩ (ray (bchart a) k) ⁻¹' ball p ρ := hx
              exact hx'.2
            rw [closure_ball p hρ.ne'] at hmem
            rwa [mem_closedBall, dist_eq_norm] at hmem
          rw [mem_preimage, mem_ball, dist_eq_norm]
          exact hstep s hsJ hle
      have := hsub ⟨ht, hdom⟩
      rw [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm] at this
      exact this.2
  intro s hs hdom
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s ∈ Icc (S - 1 - m) (S - m) := by
    refine ⟨⌊S - s⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (S - s); linarith
    · have := Nat.floor_le (show 0 ≤ S - s by linarith); linarith
  exact (key m s hm hdom).trans hρε

/-! ### Accumulation points of periodic parameter rays -/

lemma ray_eq_param {a : ℂ} (ha : a ∉ Mandelbar) {k : ℤ} {s : ℝ} (hs : ppar a = rayPoint k s) :
    ray (bchart a) k s = a ∧ (1024 : ℝ) ^ s = 2 * green a 0 := by
  have hmem := param_mem_bdom ha
  constructor
  · unfold ray
    rw [← hs, ppar, ← bchart_apply]
    exact (bchart a).left_inv (by rw [bchart_source]; exact hmem)
  · have h1 := norm_ppar ha
    rw [hs, norm_rayPoint, Real.exp_eq_exp] at h1
    exact h1

/-- A Mandelbar parameter fixed by its own tenth iterate has `f^10` superattracting there:
the expansion estimate fails at such a point. -/
lemma not_expanding_at_param {c₀ : ℂ} (hfix : (Tantibar c₀)^[10] c₀ = c₀) {r μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) (hexp : ∀ w ∈ closedBall c₀ r, ∀ w' ∈ closedBall c₀ r,
      μ * ‖w - w'‖ ≤ ‖(Tantibar c₀)^[10] w - (Tantibar c₀)^[10] w'‖) : False := by
  -- `f^9 c₀ = 0`
  set v₀ := (Tantibar c₀)^[8] c₀
  have h9 : (Tantibar c₀)^[9] c₀ = 0 := by
    have h := hfix
    rw [show 10 = 1 + 9 by rfl, iterate_add_apply] at h
    simp only [iterate_one, Tantibar] at h
    have : (conj ((Tantibar c₀)^[9] c₀)) ^ 2 = 0 := by linear_combination h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simpa using this
  -- Lipschitz bound for `f^8` at `c₀`
  have hd8 : DifferentiableAt ℂ ((Tantibar c₀)^[8]) c₀ := by
    simpa using differentiable_iterate_two_mul c₀ 4 c₀
  obtain ⟨L₁, hL₁⟩ := hd8.isBigO_sub.bound
  set L := (|L₁| + 1) * (2 * ‖v₀‖ + 1)
  have hcont8 : ContinuousAt ((Tantibar c₀)^[8]) c₀ := hd8.continuousAt
  have hnear : ∀ᶠ w in 𝓝 c₀, ‖(Tantibar c₀)^[8] w - v₀‖ ≤ 1 :=
    hcont8.eventually (Metric.closedBall_mem_nhds v₀ one_pos) |>.mono fun w hw => by
      rwa [dist_eq_norm] at hw
  have hquad : ∀ᶠ w in 𝓝 c₀,
      ‖(Tantibar c₀)^[10] w - (Tantibar c₀)^[10] c₀‖ ≤ L ^ 2 * ‖w - c₀‖ ^ 2 := by
    filter_upwards [hL₁, hnear] with w hw1 hw2
    have hf9 : (Tantibar c₀)^[9] w = Tantibar c₀ ((Tantibar c₀)^[8] w) := by
      rw [iterate_succ_apply']
    have hv9 : Tantibar c₀ v₀ = 0 := by
      rw [← h9, show (9 : ℕ) = 8 + 1 by rfl, iterate_succ_apply']
    have hnorm9 : ‖(Tantibar c₀)^[9] w‖ ≤ L * ‖w - c₀‖ := by
      rw [hf9, ← sub_zero (Tantibar c₀ _), ← hv9, norm_tantibar_sub]
      have ha : ‖(Tantibar c₀)^[8] w + v₀‖ ≤ 2 * ‖v₀‖ + 1 := by
        calc ‖(Tantibar c₀)^[8] w + v₀‖ = ‖((Tantibar c₀)^[8] w - v₀) + 2 * v₀‖ := by ring_nf
          _ ≤ ‖(Tantibar c₀)^[8] w - v₀‖ + ‖2 * v₀‖ := norm_add_le _ _
          _ ≤ 1 + 2 * ‖v₀‖ := by rw [norm_mul, Complex.norm_two]; linarith
          _ = 2 * ‖v₀‖ + 1 := by ring
      have hb : ‖(Tantibar c₀)^[8] w - v₀‖ ≤ (|L₁| + 1) * ‖w - c₀‖ := by
        calc ‖(Tantibar c₀)^[8] w - v₀‖ ≤ L₁ * ‖w - c₀‖ := hw1
          _ ≤ (|L₁| + 1) * ‖w - c₀‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            linarith [le_abs_self L₁]
      calc ‖(Tantibar c₀)^[8] w - v₀‖ * ‖(Tantibar c₀)^[8] w + v₀‖
          ≤ ((|L₁| + 1) * ‖w - c₀‖) * (2 * ‖v₀‖ + 1) :=
            mul_le_mul hb ha (norm_nonneg _) (by positivity)
        _ = L * ‖w - c₀‖ := by ring
    have hF : (Tantibar c₀)^[10] w - (Tantibar c₀)^[10] c₀ = conj ((Tantibar c₀)^[9] w) ^ 2 := by
      rw [hfix, show (10 : ℕ) = 9 + 1 by rfl, iterate_succ_apply']
      simp [Tantibar]
    rw [hF, norm_pow, Complex.norm_conj]
    have := norm_nonneg ((Tantibar c₀)^[9] w)
    calc ‖(Tantibar c₀)^[9] w‖ ^ 2 ≤ (L * ‖w - c₀‖) ^ 2 := by gcongr
      _ = L ^ 2 * ‖w - c₀‖ ^ 2 := by ring
  -- choose a nearby point
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hquad
  have hL : 0 < L := by positivity
  set t : ℝ := min (r / 2) (min (δ / 2) (μ / (2 * L ^ 2)))
  have ht : 0 < t := by simp only [t]; positivity
  set w : ℂ := c₀ + t
  have hwd : ‖w - c₀‖ = t := by simp [w, abs_of_pos ht]
  have hwr : w ∈ closedBall c₀ r := by
    rw [mem_closedBall, dist_eq_norm, hwd]; simp only [t]; linarith [min_le_left (r / 2) (min (δ / 2) (μ / (2 * L ^ 2)))]
  have hwδ : w ∈ ball c₀ δ := by
    rw [mem_ball, dist_eq_norm, hwd]; simp only [t]
    have := min_le_right (r / 2) (min (δ / 2) (μ / (2 * L ^ 2)))
    have := min_le_left (δ / 2) (μ / (2 * L ^ 2))
    linarith
  have h1 := hexp w hwr c₀ (mem_closedBall_self hr.le)
  have h2 := hball hwδ
  simp only [mem_ofPred_eq] at h2
  rw [hwd] at h1 h2
  have htμ : t ≤ μ / (2 * L ^ 2) := by
    simp only [t]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have : μ * t ≤ L ^ 2 * t ^ 2 := h1.trans h2
  have hL2 : 0 < L ^ 2 := by positivity
  have : μ ≤ L ^ 2 * t := by nlinarith
  have : L ^ 2 * t ≤ μ / 2 := by
    calc L ^ 2 * t ≤ L ^ 2 * (μ / (2 * L ^ 2)) := by gcongr
      _ = μ / 2 := by field_simp
  linarith

/-- Accumulation points of the parameter ray of angle `k / 1023` do not have the dynamic ray
of that angle landing at a repelling point (IM2016, Lemma 4.1, first step). -/
theorem not_repelling_of_accumulation {c₀ : ℂ} (hc₀ : c₀ ∈ Mandelbar) (k : ℤ) {p : ℂ}
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hacc : ∃ᶠ a in 𝓝 c₀, a ∉ Mandelbar ∧ ∃ s : ℝ, ppar a = rayPoint k s) :
    ¬ 1 < ‖deriv ((Tantibar c₀)^[10]) p‖ := by
  intro hrep
  -- the critical value accumulates at `p`
  have hcp : c₀ = p := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨S, hS⟩ := ray_tail_near_repelling hc₀ k hland hp hrep (half_pos hε)
    have hg : ∀ᶠ a in 𝓝 c₀, 2 * green a 0 < (1024 : ℝ) ^ S := by
      have hc : ContinuousAt (fun a : ℂ => 2 * green a 0) c₀ :=
        (continuous_const.mul continuous_green_zero).continuousAt
      have h0 : 2 * green c₀ 0 = 0 := by rw [(mem_mandelbar_iff_green c₀).mp hc₀, mul_zero]
      have := hc.tendsto
      rw [h0] at this
      exact this.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (by norm_num) S))
    have hd : ∀ᶠ a in 𝓝 c₀, dist a c₀ < ε / 2 := Metric.ball_mem_nhds c₀ (half_pos hε)
    obtain ⟨a, ⟨haM, s, hs⟩, haS, hag, had⟩ := (hacc.and_eventually (hS.and (hg.and hd))).exists
    obtain ⟨hray, hpot⟩ := ray_eq_param haM hs
    have hga : 0 < green a 0 := green_zero_pos haM
    have hsS : s ≤ S := by
      have : (1024 : ℝ) ^ s < (1024 : ℝ) ^ S := by rw [hpot]; exact hag
      exact ((Real.rpow_lt_rpow_left_iff (by norm_num)).mp this).le
    have hdom : green a 0 < (1024 : ℝ) ^ s := by rw [hpot]; linarith
    have := haS s hsS hdom
    rw [hray] at this
    rw [dist_comm] at had
    calc dist c₀ p ≤ dist c₀ a + dist a p := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by
          rw [dist_eq_norm a p]; exact add_le_add had.le this.le
      _ = ε := by ring
  subst hcp
  obtain ⟨r, hr, μ, hμ, hexp⟩ := exists_uniform_expansion hrep
  exact not_expanding_at_param hp hr (by linarith) hexp.self_of_nhds

end Submission.Obl.attachment_periodic_access_height
