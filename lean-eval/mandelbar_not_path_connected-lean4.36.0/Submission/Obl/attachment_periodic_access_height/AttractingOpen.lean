import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingRepelling
import Submission.Obl.attachment_periodic_access_height.RepellingContinuation

/-!
# The attracting period-five locus is open

Near an attracting fixed point `p` of `F_{c₀} = f_{c₀}^10` the derivatives of `F_a` are uniformly
smaller than some `λ < 1` on a fixed ball, for all `a` near `c₀` (`exists_uniform_deriv_bound`,
Cauchy estimates). So `F_a` contracts a small ball around `p` into itself and has a fixed point
`q` there. `f_a^5 q` is another fixed point of `F_a` in the ball, hence equal to `q`. The exact
period five and `‖F_a'(q)‖ < 1` persist by continuity (`isOpen_attractingFive`).

With `EscapingRepelling.attractingFive_subset_mandelbar` the marked component lies in the interior
of the Mandelbar set (`component_subset_interior_mandelbar`). It is therefore disjoint from the
closure of the escape locus (`disjoint_component_closure_compl`): the `Disjoint H C` clause of
`SeparatorCoreStatement` for every separator `C ⊆ closure Mandelbarᶜ`.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- Uniform derivative bound near an attracting fixed point of `f_{c₀}^10`. -/
theorem exists_uniform_deriv_bound {c₀ p : ℂ} (hatt : ‖deriv ((Tantibar c₀)^[10]) p‖ < 1) :
    ∃ r > 0, ∃ lam : ℝ, lam < 1 ∧ 0 < lam ∧ ∀ᶠ a in 𝓝 c₀, ∀ w ∈ closedBall p r,
      ‖deriv ((Tantibar a)^[10]) w‖ ≤ lam := by
  set F₀ := (Tantibar c₀)^[10]
  set L₀ := deriv F₀ p
  set η := (1 - ‖L₀‖) / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hcd : ContinuousAt (deriv F₀) p :=
    ((differentiable_iterate_ten c₀).analyticAt p |>.deriv).continuousAt
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp
    (hcd.eventually (Metric.ball_mem_nhds L₀ (half_pos hη)))
  set r := r₁ / 3 with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hK : IsCompact (closedBall p (2 * r)) := isCompact_closedBall p (2 * r)
  have hunif : ∀ᶠ a in 𝓝 c₀, ∀ w ∈ closedBall p (2 * r),
      ‖(Tantibar a)^[10] w - F₀ w‖ ≤ η * r / 2 := by
    refine hK.eventually_forall_of_forall_eventually (x₀ := c₀)
      (P := fun a w => ‖(Tantibar a)^[10] w - F₀ w‖ ≤ η * r / 2) fun w _ => ?_
    have hc : ContinuousAt (fun q : ℂ × ℂ => (Tantibar q.1)^[10] q.2 - F₀ q.2) (c₀, w) :=
      ((Submission.Seed.Mandelbar.continuous_iterate_tantibar 10).continuousAt).sub
        ((differentiable_iterate_ten c₀).continuous.continuousAt.comp continuous_snd.continuousAt)
    have ht : Tendsto (fun q : ℂ × ℂ => (Tantibar q.1)^[10] q.2 - F₀ q.2) (𝓝 (c₀, w)) (𝓝 0) := by
      convert hc.tendsto using 2; simp [F₀]
    exact (ht.eventually (Metric.closedBall_mem_nhds (0 : ℂ)
      (show (0 : ℝ) < η * r / 2 by positivity))).mono fun q hq => mem_closedBall_zero_iff.mp hq
  refine ⟨r, hr, ‖L₀‖ + η, by rw [hηdef]; linarith, by positivity, ?_⟩
  filter_upwards [hunif] with a ha w hw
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
    rw [mem_ball]; rw [mem_closedBall] at hw; rw [hrdef] at hw; linarith
  have hnear : dist (deriv F₀ w) L₀ < η / 2 := hball hwball
  rw [dist_eq_norm] at hnear
  have h1 : ‖deriv ((Tantibar a)^[10]) w - deriv F₀ w‖ ≤ η / 2 := by
    calc _ ≤ η * r / 2 / r := hC
      _ = η / 2 := by field_simp
  calc ‖deriv ((Tantibar a)^[10]) w‖
      ≤ ‖deriv ((Tantibar a)^[10]) w - deriv F₀ w‖ + ‖deriv F₀ w - L₀‖ + ‖L₀‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (deriv ((Tantibar a)^[10]) w) (deriv F₀ w) L₀
        have h2 := norm_le_insert' (deriv ((Tantibar a)^[10]) w) L₀
        linarith [norm_sub_norm_le (deriv ((Tantibar a)^[10]) w) L₀]
    _ ≤ η / 2 + η / 2 + ‖L₀‖ := by linarith
    _ = ‖L₀‖ + η := by ring

/-- **The attracting period-five locus is open.** -/
theorem isOpen_attractingFive : IsOpen AttractingFive := by
  rw [isOpen_iff_mem_nhds]
  rintro c₀ ⟨p, hp5, hper, hatt⟩
  obtain ⟨r, hr, lam, hlam1, hlam0, hder⟩ := exists_uniform_deriv_bound hatt
  have hjoint : ∀ m : ℕ, Continuous fun q : ℂ × ℂ => (Tantibar q.1)^[m] q.2 :=
    Submission.Seed.Mandelbar.continuous_iterate_tantibar
  -- `f^5` keeps points near `p` within `r` of `p`
  have hca : ContinuousAt (fun q : ℂ × ℂ => (Tantibar q.1)^[5] q.2) (c₀, p) :=
    (hjoint 5).continuousAt
  obtain ⟨δ₁, hδ₁, h5⟩ := Metric.continuousAt_iff.mp hca r hr
  -- the exact period persists
  have hperiod : ∀ m : ℕ, 0 < m → m < 5 → ∃ δ > 0, ∀ a w : ℂ, dist a c₀ < δ → dist w p < δ →
      (Tantibar a)^[m] w ≠ w := by
    intro m hm hm5
    have hne : (Tantibar c₀)^[m] p - p ≠ 0 := sub_ne_zero.mpr (hper m hm hm5)
    have hc : ContinuousAt (fun q : ℂ × ℂ => (Tantibar q.1)^[m] q.2 - q.2) (c₀, p) :=
      ((hjoint m).sub continuous_snd).continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc _ (norm_pos_iff.mpr hne)
    refine ⟨δ, hδ, fun a w ha hw heq => ?_⟩
    have hd : dist (a, w) (c₀, p) < δ := by
      rw [Prod.dist_eq]
      exact max_lt ha hw
    have h := hδ' hd
    simp only [heq, sub_self, dist_eq_norm, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  choose δs hδs hδs' using hperiod
  set δ := min (min δ₁ r) (min (min (δs 1 (by norm_num) (by norm_num))
    (δs 2 (by norm_num) (by norm_num))) (min (δs 3 (by norm_num) (by norm_num))
    (δs 4 (by norm_num) (by norm_num)))) with hδdef
  have hδ : 0 < δ := by
    simp only [hδdef]
    exact lt_min (lt_min hδ₁ hr) (lt_min (lt_min (hδs _ _ _) (hδs _ _ _))
      (lt_min (hδs _ _ _) (hδs _ _ _)))
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : ∀ m (hm : 0 < m) (hm5 : m < 5), δ ≤ δs m hm hm5 := by
    intro m hm hm5
    interval_cases m
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set ρ := δ / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  -- `F_a p` is close to `p`
  have hFp : ∀ᶠ a in 𝓝 c₀, ‖(Tantibar a)^[10] p - p‖ < (1 - lam) * ρ := by
    have hc : ContinuousAt (fun a : ℂ => (Tantibar a)^[10] p - p) c₀ :=
      ((hjoint 10).comp (continuous_id.prodMk continuous_const)).continuousAt.sub
        continuousAt_const
    have h0 : ‖(fun a : ℂ => (Tantibar a)^[10] p - p) c₀‖ < (1 - lam) * ρ := by
      have : (Tantibar c₀)^[10] p = p := by
        rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hp5, hp5]
      simp only [this, sub_self, norm_zero]
      have : 0 < 1 - lam := by linarith
      positivity
    exact hc.norm.eventually_lt continuousAt_const h0
  filter_upwards [hder, hFp, Metric.ball_mem_nhds c₀ hδ] with a hda hFpa hab
  rw [mem_ball] at hab
  -- contraction on `closedBall p r`
  have hcon : ∀ w ∈ closedBall p r, ∀ w' ∈ closedBall p r,
      ‖(Tantibar a)^[10] w - (Tantibar a)^[10] w'‖ ≤ lam * ‖w - w'‖ := by
    intro w hw w' hw'
    have := (convex_closedBall p r).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (differentiable_iterate_ten a) x) hda hw' hw
    exact this
  have hρr : ρ ≤ r := by rw [hρdef]; linarith
  have hsub : closedBall p ρ ⊆ closedBall p r := closedBall_subset_closedBall hρr
  -- the contraction maps the small ball into itself
  have hmaps : ∀ v ∈ closedBall p ρ, (Tantibar a)^[10] v ∈ closedBall p ρ := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv ⊢
    have h1 := hcon v (hsub (by rw [mem_closedBall, dist_eq_norm]; exact hv)) p
      (mem_closedBall_self hr.le)
    calc ‖(Tantibar a)^[10] v - p‖
        ≤ ‖(Tantibar a)^[10] v - (Tantibar a)^[10] p‖ + ‖(Tantibar a)^[10] p - p‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ lam * ρ + (1 - lam) * ρ := by
          have : lam * ‖v - p‖ ≤ lam * ρ := mul_le_mul_of_nonneg_left hv hlam0.le
          linarith
      _ = ρ := by ring
  obtain ⟨q, hqB, hFq, -⟩ := exists_fixed_of_contracting (μ := 1 / lam)
    (by rw [lt_div_iff₀ hlam0]; linarith) hmaps
    (fun v hv v' hv' => by
      have := hcon v (hsub hv) v' (hsub hv')
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hlam0]
      linarith [mul_comm lam ‖v - v'‖])
    (mem_closedBall_self hρ.le)
  have hqp : dist q p < δ := by
    rw [mem_closedBall] at hqB
    rw [hρdef] at hqB
    linarith
  -- `f^5 q` is another fixed point in the contraction ball
  have h5q : dist ((Tantibar a)^[5] q) p < r := by
    have hd : dist (a, q) (c₀, p) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt (hab.trans_le hδ₁') (hqp.trans_le hδ₁')
    have := h5 hd
    simpa [hp5] using this
  have hF5 : (Tantibar a)^[10] ((Tantibar a)^[5] q) = (Tantibar a)^[5] q := by
    rw [← Function.iterate_add_apply, show 10 + 5 = 5 + 10 from rfl, Function.iterate_add_apply,
      hFq]
  have hfix5 : (Tantibar a)^[5] q = q := by
    have h1 := hcon ((Tantibar a)^[5] q) (ball_subset_closedBall (by rw [mem_ball]; exact h5q))
      q (hsub hqB)
    rw [hF5, hFq] at h1
    have h2 : ‖(Tantibar a)^[5] q - q‖ = 0 := by
      have := norm_nonneg ((Tantibar a)^[5] q - q)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  refine ⟨q, hfix5, fun m hm hm5 => ?_, ?_⟩
  · exact hδs' m hm hm5 a q (hab.trans_le (hδm m hm hm5)) (hqp.trans_le (hδm m hm hm5))
  · exact (hda q (hsub hqB)).trans_lt hlam1

/-- The marked component lies in the interior of the Mandelbar set. -/
theorem component_subset_interior_mandelbar {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : H ⊆ interior Mandelbar := by
  apply interior_maximal
  · rw [hH]
    exact (connectedComponentIn_subset _ _).trans attractingFive_subset_mandelbar
  · rw [hH]
    exact isOpen_attractingFive.connectedComponentIn

/-- The marked component is disjoint from the closure of the escape locus. -/
theorem disjoint_component_closure_compl {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : Disjoint H (closure Mandelbarᶜ) := by
  rw [closure_compl]
  exact Set.disjoint_left.mpr fun x hx hx' => hx' (component_subset_interior_mandelbar hH hx)

/-- Small parameters are in the Mandelbar set: `f_c` maps `B̄(0, 1/2)` into itself. -/
theorem closedBall_quarter_subset_mandelbar : closedBall (0 : ℂ) (1 / 4) ⊆ Mandelbar := by
  intro c hc
  rw [mem_closedBall_zero_iff] at hc
  have hinv : ∀ n : ℕ, ‖(Tantibar c)^[n] 0‖ ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := Submission.Seed.Mandelbar.norm_tantibar_le c ((Tantibar c)^[n] 0)
      nlinarith [norm_nonneg ((Tantibar c)^[n] 0)]
  exact ⟨1 / 2, hinv⟩

/-- `0` is an interior point of the Mandelbar set. -/
theorem zero_mem_interior_mandelbar : (0 : ℂ) ∈ interior Mandelbar :=
  interior_mono closedBall_quarter_subset_mandelbar
    (by rw [interior_closedBall _ (by norm_num)]; exact mem_ball_self (by norm_num))

/-- `0` is not in the closure of the escape locus. -/
theorem zero_not_mem_closure_compl : (0 : ℂ) ∉ closure Mandelbarᶜ := by
  rw [closure_compl]
  exact fun h => h zero_mem_interior_mandelbar

end Submission.Obl.attachment_periodic_access_height
