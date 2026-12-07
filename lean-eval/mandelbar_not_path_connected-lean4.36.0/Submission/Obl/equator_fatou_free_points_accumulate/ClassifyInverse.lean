import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Fatou

/-!
# Inverse-branch obstructions for periodic Fatou components

Two analytic obstructions used in the classification of the components of `interior K`.
Both use holomorphic inverse branches of even iterates on discs that avoid the critical tail
(`parabolic_basin_jordan_boundary.even_iterate_inverse_on_ball`,
`polynomial_inverse_on_ball_at`).

* No attracting periodic point lies in `interior K`: inverse branches fixing it would have
  derivatives tending to infinity while staying bounded (Cauchy estimate).
* No periodic Fatou component carries a subsequence of return maps converging to the
  identity (rotation-domain case): inverse branches near a boundary point converge to a
  constant (`inverse_iterates_limit_constant`), which contradicts convergence to the identity.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The points of the marked cycle are not interior points of `K`. -/
private lemma ci_iterate_z_not_mem_interior {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) (j : ℕ) :
    (Tantibar c)^[j] z ∉ interior (filledJulia c) := by
  intro h
  have h5 : (Tantibar c)^[5 * j] z = z := by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate hfix j
  have h' := iterate_mem_interior h (4 * j)
  rw [← Function.iterate_add_apply, show 4 * j + j = 5 * j by ring, h5] at h'
  rw [← filledSet_eq_filledJulia] at h'
  exact parabolic_not_mem_interior_filledSet hfix hd hd2 h'

/-- A periodic point is not on the critical tail when the critical orbit is injective. -/
private lemma ci_periodic_not_mem_criticalTail {c a : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0)) {N : ℕ} (hN : 0 < N)
    (hfa : (Tantibar c)^[N] a = a) :
    a ∉ Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c := by
  rintro ⟨m, hm⟩
  have h0 : Tantibar c 0 = c := by simp [Tantibar]
  have hm' : (Tantibar c)^[m + 1] 0 = a := by
    rw [Function.iterate_succ_apply, h0]
    exact hm
  have h : (Tantibar c)^[N + (m + 1)] 0 = (Tantibar c)^[m + 1] 0 := by
    rw [Function.iterate_add_apply, hm', hfa]
  have := hinj h
  omega

/-- Even iterates are holomorphic. -/
private lemma ci_differentiable_even_iterate (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Tantibar c)^[2 * n]) := by
  have he : (fun w => (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c n).eval w)
      = (Tantibar c)^[2 * n] :=
    funext (Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial c n)
  rw [← he]
  exact Polynomial.differentiable _

/-- Inverse branch of an even iterate on a disc avoiding the critical tail, with a prescribed
base point. -/
private lemma ci_inverse_branch_at {c b y a : ℂ} {r : ℝ} (n : ℕ) (hr : 0 < r)
    (hy : y ∈ ball b r) (ha : (Tantibar c)^[2 * n] a = y)
    (hball : Disjoint (ball b r) (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball b r) ∧ g y = a ∧
      ∀ w ∈ ball b r, (Tantibar c)^[2 * n] (g w) = w := by
  obtain ⟨g, hgd, hga, hgi, -⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.polynomial_inverse_on_ball_at
      (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c n) hr hy
      ((Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial c n a).trans ha) (by
        intro w hw hcrit
        exact Set.disjoint_left.mp hball hw
          (Submission.Obl.parabolic_basin_jordan_boundary.critical_evenPolynomial_value_mem_criticalTail
            hcrit))
  refine ⟨g, hgd, hga, ?_⟩
  intro w hw
  simpa only [Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial] using hgi w hw

/-- The frontier of a Fatou component is not contained in the marked cycle. -/
private lemma ci_exists_frontier_not_mem_cycle {c z v : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hv : v ∈ interior (filledJulia c)) :
    ∃ b ∈ frontier (fcomp c v),
      b ∉ Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z := by
  by_contra hcon'
  have hcon : ∀ x ∈ frontier (fcomp c v),
      x ∈ Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z := fun x hx => by
    by_contra h
    exact hcon' ⟨x, hx, h⟩
  have hKc := Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c
  have hCK : Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z ⊆
      filledJulia c := by
    intro w hw
    have hw' : w ∈ closure (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c) := by
      rw [Submission.Obl.parabolic_basin_jordan_boundary.closure_criticalTail ht]
      exact Or.inr hw
    exact closure_minimal (fun x hx => interior_subset
      (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
        hinj hfix hd hd2 ht hx)) hKc hw'
  have hCcount : (Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z).Countable :=
    (Set.finite_range _).countable
  have hconn : IsPreconnected
      (Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z)ᶜ :=
    (hCcount.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hvC : v ∉ Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z := by
    rintro ⟨i, hi⟩
    have hi' : (Tantibar c)^[i.val] z = v := hi
    exact ci_iterate_z_not_mem_interior hfix hd hd2 i.val (by rw [hi']; exact hv)
  have hsub : (Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z)ᶜ ⊆ fcomp c v := by
    apply hconn.subset_of_closure_inter_subset (isOpen_fcomp c v) ⟨v, hvC, mem_fcomp hv⟩
    rintro x ⟨hxcl, hxC⟩
    by_contra hxV
    apply hxC
    apply hcon x
    rw [(isOpen_fcomp c v).frontier_eq]
    exact ⟨hxcl, hxV⟩
  let w : ℂ := ((‖c‖ + 3 : ℝ) : ℂ)
  have hw : ‖w‖ = ‖c‖ + 3 := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hwK : w ∉ filledJulia c := fun h => by
    have := Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_mem_filledJulia h
    linarith
  exact hwK (fcomp_subset c v (hsub fun h => hwK (hCK h)))

/-- There is no attracting periodic point of `f^10` in `interior K`. -/
theorem no_attracting_periodic_interior {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {p : ℕ} (hp : 0 < p) {a : ℂ} (ha : a ∈ interior (filledJulia c))
    (hfa : (Tantibar c)^[10 * p] a = a)
    (hder : ‖deriv ((Tantibar c)^[10 * p]) a‖ < 1) : False := by
  -- `a` is not in the closure of the critical tail
  have hnot : a ∉ closure (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c) := by
    rw [Submission.Obl.parabolic_basin_jordan_boundary.closure_criticalTail ht]
    rintro (h | ⟨i, hi⟩)
    · exact ci_periodic_not_mem_criticalTail hinj (by omega : 0 < 10 * p) hfa h
    · have hi' : (Tantibar c)^[i.val] z = a := hi
      exact ci_iterate_z_not_mem_interior hfix hd hd2 i.val (by rw [hi']; exact ha)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl a hnot
  have hdisj : Disjoint (ball a r)
      (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c) :=
    Set.disjoint_left.mpr fun w hw hwT => hball hw (subset_closure hwT)
  -- the bound on inverse branches
  set B : ℝ := max (‖c‖ + 2) (‖a‖ + r) with hB
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- choose `n` with `‖G'(a)‖ ^ n < (r / 2) / B`
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hr) hBpos) hder
  -- the inverse branch of `f^[10 p n]` fixing `a`
  have hfan : (Tantibar c)^[2 * (5 * p * n)] a = a := by
    rw [show 2 * (5 * p * n) = 10 * p * n by ring, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hfa n
  obtain ⟨g, hgd, hga, hgi⟩ := ci_inverse_branch_at (5 * p * n) hr (mem_ball_self hr) hfan hdisj
  -- derivative of the iterate at `a`
  have hG : Differentiable ℂ ((Tantibar c)^[10 * p]) := by
    rw [show 10 * p = 2 * (5 * p) by ring]
    exact ci_differentiable_even_iterate c (5 * p)
  have hGn : HasDerivAt ((Tantibar c)^[2 * (5 * p * n)])
      ((deriv ((Tantibar c)^[10 * p]) a) ^ n) a := by
    rw [show 2 * (5 * p * n) = 10 * p * n by ring, Function.iterate_mul]
    exact (hG a).hasDerivAt.iterate a hfa n
  have hgdiff : HasDerivAt g (deriv g a) a :=
    (hgd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
  have hcomp : HasDerivAt ((Tantibar c)^[2 * (5 * p * n)] ∘ g)
      ((deriv ((Tantibar c)^[10 * p]) a) ^ n * deriv g a) a := by
    have hGn' : HasDerivAt ((Tantibar c)^[2 * (5 * p * n)])
        ((deriv ((Tantibar c)^[10 * p]) a) ^ n) (g a) := by
      rw [hga]; exact hGn
    exact hGn'.comp a hgdiff
  have hid : HasDerivAt ((Tantibar c)^[2 * (5 * p * n)] ∘ g) 1 a := by
    apply (hasDerivAt_id a).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    exact hgi w hw
  have hone : (deriv ((Tantibar c)^[10 * p]) a) ^ n * deriv g a = 1 := hcomp.unique hid
  -- Cauchy estimate
  have hcauchy : ‖deriv g a‖ ≤ B / (r / 2) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    · exact hgd.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hr))
    · intro w hw
      have hwb : w ∈ ball a r := by
        rw [mem_sphere] at hw
        rw [mem_ball]
        linarith [half_lt_self hr]
      apply Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_iterate_norm_le
        (le_max_left _ _) (2 * (5 * p * n))
      rw [hgi w hwb]
      have : ‖w‖ ≤ ‖a‖ + r := by
        have h1 : ‖w - a‖ < r := by rw [← dist_eq_norm]; exact hwb
        calc ‖w‖ = ‖(w - a) + a‖ := by ring_nf
          _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ ‖a‖ + r := by linarith
      exact this.trans (le_max_right _ _)
  have hnorm : ‖deriv ((Tantibar c)^[10 * p]) a‖ ^ n * ‖deriv g a‖ = 1 := by
    rw [← norm_pow, ← norm_mul, hone, norm_one]
  have hr2 : 0 < r / 2 := half_pos hr
  have h1 : ‖deriv ((Tantibar c)^[10 * p]) a‖ ^ n * ‖deriv g a‖ ≤
      ‖deriv ((Tantibar c)^[10 * p]) a‖ ^ n * (B / (r / 2)) :=
    mul_le_mul_of_nonneg_left hcauchy (by positivity)
  have h2 : ‖deriv ((Tantibar c)^[10 * p]) a‖ ^ n * (B / (r / 2)) < 1 := by
    rw [lt_div_iff₀ hBpos] at hn
    rw [mul_div_assoc']
    rw [div_lt_one hr2]
    linarith
  linarith

/-- A periodic Fatou component admits no subsequence of return maps converging locally
uniformly to the identity. -/
theorem no_rotation_component {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {p : ℕ} (hp : 0 < p) {v : ℂ} (hv : v ∈ interior (filledJulia c))
    (hmaps : MapsTo ((Tantibar c)^[10 * p]) (fcomp c v) (fcomp c v))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hid : TendstoLocallyUniformlyOn (fun k => (Tantibar c)^[10 * p * m k]) id atTop
      (fcomp c v)) : False := by
  -- a frontier point off the marked cycle
  obtain ⟨b, hbV, hbC⟩ := ci_exists_frontier_not_mem_cycle hinj hfix hd hd2 ht hv
  have hbK : b ∈ frontier (filledJulia c) :=
    frontier_interior_subset
      (Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
        isOpen_interior v hbV)
  have hbT : b ∉ closure (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c) :=
    fun h => hbC
      (Submission.Obl.parabolic_basin_jordan_boundary.closure_criticalTail_inter_frontier_subset_cycle
        hinj hfix hd hd2 ht ⟨h, hbK⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl b hbT
  have hdisj : Disjoint (ball b r)
      (Submission.Obl.parabolic_basin_jordan_boundary.criticalTail c) :=
    Set.disjoint_left.mpr fun w hw hwT => hball hw (subset_closure hwT)
  -- a point of the component close to `b`
  obtain ⟨w₁, hw₁V, hw₁b⟩ := Metric.mem_closure_iff.mp hbV.1 r hr
  have hw₁D : w₁ ∈ ball b r := by rw [mem_ball, dist_comm]; exact hw₁b
  -- a second point of the component in the disc
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.isOpen_iff.mp ((isOpen_fcomp c v).inter isOpen_ball) w₁ ⟨hw₁V, hw₁D⟩
  set w₂ : ℂ := w₁ + ((ε / 2 : ℝ) : ℂ) with hw₂def
  have hw₂mem : w₂ ∈ fcomp c v ∩ ball b r := by
    apply hεsub
    rw [mem_ball, dist_eq_norm]
    simp only [w₂, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hw₂ne : w₂ ≠ w₁ := by
    intro h
    have h' : ((ε / 2 : ℝ) : ℂ) = 0 := by
      have := congrArg (fun x => x - w₁) h
      simpa [w₂] using this
    have : ε / 2 = 0 := by exact_mod_cast h'
    linarith
  -- eventually the orbit of `w₁` is in the disc
  have hy : Tendsto (fun k => (Tantibar c)^[10 * p * m k] w₁) atTop (𝓝 w₁) :=
    hid.tendsto_at hw₁V
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hy.eventually (isOpen_ball.mem_nhds hw₁D))
  -- inverse branches
  have hbr : ∀ k : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball b r) ∧
      g ((Tantibar c)^[10 * p * m (k + k₀)] w₁) = w₁ ∧
      ∀ w ∈ ball b r, (Tantibar c)^[2 * (5 * p * m (k + k₀))] (g w) = w := by
    intro k
    exact ci_inverse_branch_at (5 * p * m (k + k₀)) hr (hk₀ (k + k₀) (by omega))
      (by rw [show 2 * (5 * p * m (k + k₀)) = 10 * p * m (k + k₀) by ring]) hdisj
  choose g hgd hgy hgi using hbr
  -- uniform bound
  set R : ℝ := max (‖c‖ + 2) (‖b‖ + r) with hR
  have hbound : ∀ k : ℕ, ∀ w ∈ ball b r, ‖g k w‖ ≤ R := by
    intro k w hw
    apply Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_iterate_norm_le
      (le_max_left _ _) (2 * (5 * p * m (k + k₀)))
    rw [hgi k w hw]
    have h1 : ‖w - b‖ < r := by rw [← dist_eq_norm]; exact hw
    have : ‖w‖ ≤ ‖b‖ + r := by
      calc ‖w‖ = ‖(w - b) + b‖ := by ring_nf
        _ ≤ ‖w - b‖ + ‖b‖ := norm_add_le _ _
        _ ≤ ‖b‖ + r := by linarith
    exact this.trans (le_max_right _ _)
  -- Montel: a limit along an ultrafilter
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let Fm : ℕ → 𝓒 (ball b r) := g
  have hFn : ∀ k, Fm k ∈ 𝓑 (ball b r) (fun _ => closedBall (0 : ℂ) R) := by
    intro k
    rw [𝓑_const]
    refine ⟨hgd k, fun w hw => ?_⟩
    simpa using hbound k w hw
  have hcompact : IsCompact (𝓑 (ball b r) (fun _ => closedBall (0 : ℂ) R)) :=
    isCompact_𝓑 isOpen_ball (fun _ _ => isCompact_closedBall _ _)
  obtain ⟨G, -, hLG⟩ := hcompact.ultrafilter_le_nhds (Ultrafilter.map Fm L)
    (by
      apply le_principal_iff.mpr
      change ∀ᶠ k in (L : Filter ℕ), Fm k ∈ 𝓑 (ball b r) (fun _ => closedBall (0 : ℂ) R)
      exact Eventually.of_forall hFn)
  have hFt : Tendsto Fm (L : Filter ℕ) (𝓝 G) := hLG
  have hconv := (tendsto_𝓒_iff isOpen_ball).mp hFt
  -- the limit is constant
  have hν : Tendsto (fun k => 5 * p * m (k + k₀)) (L : Filter ℕ) atTop := by
    apply Tendsto.mono_left _ hL
    apply tendsto_atTop_mono (fun k => ?_) (hm.comp (tendsto_add_atTop_nat k₀))
    simp only [Function.comp_apply]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have houtside : (ball b r ∩ (filledJulia c)ᶜ).Nonempty := by
    have hb' : b ∈ closure (filledJulia c)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hbK
      exact hbK.2
    obtain ⟨u, hu, hub⟩ := Metric.mem_closure_iff.mp hb' r hr
    exact ⟨u, by rw [mem_ball, dist_comm]; exact hub, hu⟩
  obtain ⟨β, hβ⟩ := Submission.Obl.parabolic_basin_jordan_boundary.inverse_iterates_limit_constant
    isOpen_ball (convex_ball b r).isPreconnected houtside hν hgd hgi hconv
  -- the constant is `w₁`
  have hGw₁ : G w₁ = w₁ := by
    have hcont : ContinuousWithinAt G (ball b r) w₁ :=
      (continuousOn_const.congr hβ) w₁ hw₁D
    have htend : Tendsto (fun k => (Tantibar c)^[10 * p * m (k + k₀)] w₁) (L : Filter ℕ)
        (𝓝[ball b r] w₁) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hy.comp (tendsto_add_atTop_nat k₀)).mono_left hL, ?_⟩
      exact Eventually.of_forall fun k => hk₀ (k + k₀) (by omega)
    have h1 := hconv.tendsto_comp hcont hw₁D htend
    have h1' : Tendsto (fun _ : ℕ => w₁) (L : Filter ℕ) (𝓝 (G w₁)) :=
      h1.congr (fun k => hgy k)
    exact tendsto_nhds_unique h1' tendsto_const_nhds
  have h5 : G w₁ = β := hβ hw₁D
  have hβw : β = w₁ := h5.symm.trans hGw₁
  -- `g k w₂ → w₁`
  have hgw₂ : Tendsto (fun k => g k w₂) (L : Filter ℕ) (𝓝 w₁) := by
    have h6 : G w₂ = w₁ := (hβ hw₂mem.2).trans hβw
    have := hconv.tendsto_at hw₂mem.2
    rw [h6] at this
    exact this
  -- the return maps near `w₁`
  have hid' : TendstoLocallyUniformlyOn (fun k => (Tantibar c)^[10 * p * m (k + k₀)]) id
      (L : Filter ℕ) (fcomp c v) := by
    intro u hu x hx
    obtain ⟨t, ht', h⟩ := hid u hu x hx
    exact ⟨t, ht', hL ((tendsto_add_atTop_nat k₀).eventually h)⟩
  have hw₁nhds : Tendsto (fun k => g k w₂) (L : Filter ℕ) (𝓝[fcomp c v] w₁) := by
    rw [(isOpen_fcomp c v).nhdsWithin_eq hw₁V]
    exact hgw₂
  have h3 := hid'.tendsto_comp continuousWithinAt_id hw₁V hw₁nhds
  have h3' : Tendsto (fun _ : ℕ => w₂) (L : Filter ℕ) (𝓝 (id w₁)) := by
    refine h3.congr (fun k => ?_)
    have := hgi k w₂ hw₂mem.2
    rwa [show 2 * (5 * p * m (k + k₀)) = 10 * p * m (k + k₀) by ring] at this
  exact hw₂ne (tendsto_nhds_unique h3' tendsto_const_nhds).symm

end Submission.Obl.equator_fatou_free_points_accumulate
