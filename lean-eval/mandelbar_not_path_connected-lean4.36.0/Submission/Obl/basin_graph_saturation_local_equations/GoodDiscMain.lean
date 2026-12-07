import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.GoodDisc

/-!
# Existence of a good disc

The assembly of `GoodDisc.lean`: from the facts that every access to `z` is fixed, that escaping
points near `z` lie in boxes, and that `E` is a Böttcher rotation on each box, we get a Julia
point `y` and a disc around it on which `E = b'⁻¹ (θ b)` at every escaping point.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Petal Outgoing Access exists_lift)

/-- **A good disc for the Böttcher conjugacy.** -/
theorem exists_good_disc {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {b b' : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    (hF : Differentiable ℂ ((Tantibar c)^[10]))
    (hzJ : z ∈ frontier (filledJulia c))
    {E : ℂ → ℂ} {N : Set ℂ} (hNo : IsOpen N) (hzN : z ∈ N)
    (hfixA : ∀ ξ ∈ anglesAt b z, ξ ^ 1024 = ξ)
    (hcover : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ v ∈ ball z r, Escapes c v →
      ∃ ξ ∈ anglesAt b z, ∃ Z : ℂ, 0 < Z.re ∧ ‖Z‖ < δ ∧ b v = ξ * Complex.exp Z)
    (hbox : ∃ δ > (0 : ℝ), ∀ ξ ∈ anglesAt b z, ∃ θ : ℂ, θ ^ 1023 = 1 ∧
      ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
        E (b.symm (ξ * Complex.exp Z)) = b'.symm (θ * (ξ * Complex.exp Z))) :
    ∃ q₀ ∈ frontier (filledJulia c), ∃ r₀ > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧
      ball q₀ r₀ ⊆ N ∧ ∀ w ∈ ball q₀ r₀, Escapes c w → E w = bconj b b' θ w := by
  classical
  set A := anglesAt b z with hA
  have hKc := Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c
  have hzK : ¬ Escapes c z := mem_filledJulia_iff.mp (hKc.frontier_subset hzJ)
  have hAfin : A.Finite := (hb.anglesAt_finite_periodic hinj hfix hper hd hd2 ht hF).1
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- petal and outgoing coordinate
  obtain ⟨P⟩ := nonempty_returnPetal hfix hd hd2
  obtain ⟨Ψ, R, hΨ⟩ := exists_outgoing hinj hfix hd hd2 ht
  have hg : Continuous ((Tantibar c)^[5]) := continuous_tantibar_iterate c 5
  have hγ : ∀ ξ ∈ A, Access ((Tantibar c)^[5]) z (rayCurve b ξ) := fun ξ hξ =>
    rayCurve_access hb hξ.1 (hfixA ξ hξ) hξ.2 hzK
  -- lifts of the rays and their loops
  have hlift : ∀ ξ : ℂ, ∃ (a : ℝ) (η : ℝ → ℂ), Continuous η ∧ (∀ s, η (s + 1) = η s + 1) ∧
      (ξ ∈ A → ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = rayCurve b ξ s) := by
    intro ξ
    by_cases hξ : ξ ∈ A
    · obtain ⟨a, η, hηc, hη1, -, hηa⟩ := exists_lift hg hfix P hΨ (hγ ξ hξ)
      exact ⟨a, η, hηc, hη1, fun _ => hηa⟩
    · exact ⟨0, fun s => (s : ℂ), by fun_prop, fun s => by push_cast; ring,
        fun h => absurd h hξ⟩
  choose a η hηc hη1 hηa using hlift
  set Γ : ℂ → C(Circle, ℂ) := fun ξ => periodLoop (η ξ) (hηc ξ) (hη1 ξ) with hΓ
  have hfarlift : ∀ ξ ∈ A, ∀ s, (η ξ s).re < -R - 1 / 2 → Ψ (η ξ s) = rayCurve b ξ s :=
    fun ξ hξ s hs => lift_far hΨ (hγ ξ hξ) (hη1 ξ) (hηa ξ hξ) hs
  -- points of a loop come from the lift
  have hloop_lift : ∀ ξ (ζ : ℂ) (t : Circle), Γ ξ t = cyl ζ → ∃ s, ζ = η ξ s := by
    intro ξ ζ t ht
    obtain ⟨s, hs⟩ := (periodLoop_eq_iff (hηc ξ) (hη1 ξ) _).mp ⟨t, ht⟩
    obtain ⟨m, hm⟩ := cyl_eq_cyl_iff.mp hs
    refine ⟨s + (-m : ℤ), ?_⟩
    rw [add_int_of_add_one (hη1 ξ), hm]
    push_cast; ring
  have hloop_pt : ∀ ξ (s : ℝ), ∃ t : Circle, Γ ξ t = cyl (η ξ s) := fun ξ s =>
    (periodLoop_eq_iff (hηc ξ) (hη1 ξ) _).mpr ⟨s, rfl⟩
  -- the loop of a ray point far out is escaping
  have hfar : ∀ ξ ∈ A, ∀ (ζ : ℂ) (t : Circle), ζ.re < -(R + 2) → Γ ξ t = cyl ζ →
      Escapes c (Ψ ζ) := by
    intro ξ hξ ζ t hζ ht
    obtain ⟨s, rfl⟩ := hloop_lift ξ ζ t ht
    rw [hfarlift ξ hξ s (by linarith)]
    exact hb.symm_escapes (norm_rayRadius_mul hξ.1 s)
  -- distinct loops are disjoint
  have hdisj : ∀ ξ ∈ A, ∀ ξ' ∈ A, ξ ≠ ξ' → ∀ s t, Γ ξ s ≠ Γ ξ' t := by
    intro ξ hξ ξ' hξ' hne s t hst
    obtain ⟨σ, hσ⟩ := (periodLoop_eq_iff (hηc ξ) (hη1 ξ) _).mp ⟨s, rfl⟩
    obtain ⟨σ', hσ'⟩ := (periodLoop_eq_iff (hηc ξ') (hη1 ξ') _).mp ⟨t, rfl⟩
    have heq : cyl (η ξ σ) = cyl (η ξ' σ') := by
      change Complex.exp _ = Complex.exp _
      rw [hσ, hσ']; exact hst
    obtain ⟨m, hm⟩ := cyl_eq_cyl_iff.mp heq
    obtain ⟨K, hK⟩ := exists_nat_gt ((η ξ σ).re + R + 1)
    have h1 : η ξ (σ + (-K : ℤ)) = η ξ' (σ' + m + (-K : ℤ)) := by
      rw [add_int_of_add_one (hη1 ξ), add_int_of_add_one (hη1 ξ'), add_int_of_add_one (hη1 ξ'),
        hm]
    have hre : (η ξ (σ + (-K : ℤ))).re < -R - 1 / 2 := by
      rw [add_int_of_add_one (hη1 ξ)]; push_cast; simp only [Complex.add_re, Complex.neg_re,
        Complex.natCast_re]; linarith
    have hre' : (η ξ' (σ' + m + (-K : ℤ))).re < -R - 1 / 2 := by rw [← h1]; exact hre
    have h2 := hfarlift ξ hξ _ hre
    have h3 := hfarlift ξ' hξ' _ hre'
    rw [h1, h3] at h2
    -- compare Böttcher coordinates
    have h4 := congrArg b h2
    rw [rayCurve, rayCurve, hb.apply_symm (norm_rayRadius_mul hξ'.1 _),
      hb.apply_symm (norm_rayRadius_mul hξ.1 _)] at h4
    have hn := congrArg norm h4
    rw [norm_mul, norm_mul, hξ.1, hξ'.1, mul_one, mul_one] at hn
    have hr : (rayRadius (σ' + m + (-K : ℤ)) : ℂ) = rayRadius (σ + (-K : ℤ)) := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [one_lt_rayRadius (σ' + m + (-K : ℤ))]),
        abs_of_pos (by linarith [one_lt_rayRadius (σ + (-K : ℤ))])] at hn
      rw [hn]
    rw [hr] at h4
    exact hne (mul_left_cancel₀ (by
      rw [Complex.ofReal_ne_zero]; linarith [one_lt_rayRadius (σ + (-K : ℤ))]) h4).symm
  -- bound on the imaginary parts of the lifts
  have hMev : ∀ᶠ M in atTop, ∀ ξ ∈ A, ∀ s, (η ξ s).im < M := by
    rw [eventually_all_finite hAfin]
    intro ξ hξ
    obtain ⟨Mξ, hMξ⟩ := exists_im_bound (hηc ξ) (hη1 ξ)
    filter_upwards [eventually_gt_atTop Mξ] with M hM s
    exact lt_of_le_of_lt ((le_abs_self _).trans (hMξ s)) hM
  obtain ⟨M', hM'⟩ := hMev.exists
  have hhigh : ∀ ξ ∈ A, ∀ (ζ : ℂ) (t : Circle), M' < ζ.im → Γ ξ t ≠ cyl ζ := by
    intro ξ hξ ζ t hζ ht
    obtain ⟨s, rfl⟩ := hloop_lift ξ ζ t ht
    exact absurd (hM' ξ hξ s) (not_lt.mpr hζ.le)
  -- the loops stay away from `0`
  have hεev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ξ ∈ A, ∀ t, ε < ‖Γ ξ t‖ := by
    rw [eventually_all_finite hAfin]
    intro ξ hξ
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (continuous_norm.comp (Γ ξ).continuous).continuousOn
    have hpos : 0 < ‖Γ ξ t₀‖ := norm_pos_iff.mpr (periodLoop_ne_zero (hηc ξ) (hη1 ξ) t₀)
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε t
    exact lt_of_lt_of_le hε.2 (ht₀ (mem_univ t))
  obtain ⟨εl, hεl, hεlpos⟩ := (hεev.and self_mem_nhdsWithin).exists
  have hwind0 : ∀ ξ ∈ A, ∀ p : ℂ, ∀ hp : (∀ t, Γ ξ t ≠ p), ‖p‖ < εl →
      windAbout (Γ ξ) p hp = 1 := by
    intro ξ hξ p hp hpε
    exact windAbout_periodLoop_of_small (hηc ξ) (hη1 ξ)
      (fun t => lt_of_lt_of_le hpε (hεl ξ hξ t).le)
  -- injectivity of `F` near `z` and far-out points of `Ψ`
  obtain ⟨εi, hεi, hinjF⟩ := exists_injOn_ball_of_deriv_ne_zero hF (by rw [hd]; exact one_ne_zero)
  obtain ⟨M₀, hM₀⟩ := hΨ.near hεi
  set S₀ : ℝ := max (R + 2) (|M₀| + 1) with hS₀def
  have hS₀ : R + 2 ≤ S₀ := le_max_left _ _
  have hfarnorm : ∀ {S M : ℝ}, |M| + 1 ≤ S → ∀ ζ : ℂ, ζ.re < -S → M < ‖ζ‖ := by
    intro S M hSM ζ hζ
    have := neg_le_abs ζ.re |>.trans (Complex.abs_re_le_norm ζ)
    linarith [le_abs_self M]
  have hΨε : ∀ ζ : ℂ, ζ.re < -S₀ → Ψ ζ ∈ ball z εi := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm]
    exact hM₀ ζ (by linarith [le_max_left (R + 2) (|M₀| + 1)])
      (hfarnorm (le_max_right _ _) ζ hζ)
  -- the size of the boxes
  obtain ⟨δb, hδb, hboxf⟩ := hbox
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ δb ∧ δ ≤ 1 ∧
      (∀ ξ ∈ A, ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → boxPt b ξ W ∈ ball z εi) ∧
      (∀ ξ ∈ A, ∀ ξ' ∈ A, ξ ≠ ξ' → 2 * δ < ‖ξ' - ξ‖) := by
    have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ δb :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδb)
    have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)
    have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∀ ξ ∈ A, ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → boxPt b ξ W ∈ ball z εi := by
      rw [eventually_all_finite hAfin]
      intro ξ hξ
      obtain ⟨δξ, hδξ, hc⟩ := boxPt_near hinj hfix hper hd hd2 ht hb hξ.1 hξ.2 hεi
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hδξ)]
        with δ hδ W hW hWδ
      exact mem_ball.mpr (hc W hW (lt_of_lt_of_le hWδ hδ))
    have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ξ ∈ A, ∀ ξ' ∈ A, ξ ≠ ξ' → 2 * δ < ‖ξ' - ξ‖ := by
      rw [eventually_all_finite hAfin]
      intro ξ hξ
      rw [eventually_all_finite hAfin]
      intro ξ' hξ'
      by_cases hne : ξ = ξ'
      · exact Eventually.of_forall fun δ h => absurd hne h
      · have hpos : 0 < ‖ξ' - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
        have hlim : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 0) := by
          have h : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
          rw [mul_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with δ hδ _
        exact hδ
    exact e1.and (e2.and (e3.and e4))
  obtain ⟨δ, ⟨hδδb, hδ1, hboxε, hsep⟩, hδpos⟩ := (hδev.and self_mem_nhdsWithin).exists
  have hδpos : 0 < δ := hδpos
  -- far-out orbit points of every box point
  have hex : ∀ ξ ∈ A, ∀ W : ℂ, 0 < W.re → ‖W‖ < δ →
      ∃ n : ℕ, ∃ ζ : ℂ, ζ.re < -S₀ ∧ Ψ ζ = boxPt b ξ (W / 1024 ^ n) := by
    intro ξ hξ W hW hWδ
    exact exists_outgoing_of_backward hg hfix P hΨ
      (tendsto_boxPt_orbit hinj hfix hper hd hd2 ht hb hξ.1 hξ.2 hW)
      (fun n h => hzK (h ▸ boxPt_escapes hb hξ.1 (re_div_pow_pos hW n)))
      (fun n => by
        rw [← Function.iterate_add_apply]
        exact ten_boxPt_succ hb hξ.1 (hfixA ξ hξ) hW n) S₀
  -- the covering radius and the domain
  obtain ⟨rc, hrc, hcov⟩ := hcover δ hδpos
  obtain ⟨rN, hrN, hballN⟩ := Metric.isOpen_iff.mp hNo z hzN
  set r₂ := min rc rN / 2 with hr₂
  have hr₂pos : 0 < r₂ := by positivity
  obtain ⟨M₁, hM₁⟩ := hΨ.near hr₂pos
  set S₁ : ℝ := max S₀ (|M₁| + 1) with hS₁def
  have hS₁ : R + 2 ≤ S₁ := hS₀.trans (le_max_left _ _)
  have hΨr₂ : ∀ ζ : ℂ, ζ.re < -S₁ → Ψ ζ ∈ ball z r₂ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm]
    exact hM₁ ζ (by linarith [le_max_left S₀ (|M₁| + 1)])
      (hfarnorm (le_max_right _ _) ζ hζ)
  -- `A` is nonempty: escaping points accumulate at `z`
  have hAne : A.Nonempty := by
    have hzcl : z ∈ closure (filledJulia c)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hzJ; exact hzJ.2
    obtain ⟨v, hv, hzv⟩ := Metric.mem_closure_iff.mp hzcl rc hrc
    have hvesc : Escapes c v := by
      by_contra h
      exact hv (mem_filledJulia_iff.mpr h)
    obtain ⟨ξ, hξ, -⟩ := hcov v (by rw [mem_ball, dist_comm]; exact hzv) hvesc
    exact ⟨ξ, hξ⟩
  obtain ⟨ξ₀, hξ₀⟩ := hAne
  have hray : ∀ x : ℝ, x < -S₁ → ∃ ζ : ℂ, ζ.re = x ∧ ζ.im ≤ M' ∧ Escapes c (Ψ ζ) := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_re_eq (hηc ξ₀) (hη1 ξ₀) x
    refine ⟨η ξ₀ s, hs, (hM' ξ₀ hξ₀ s).le, ?_⟩
    rw [hfarlift ξ₀ hξ₀ s (by rw [hs]; linarith)]
    exact hb.symm_escapes (norm_rayRadius_mul hξ₀.1 s)
  -- the Julia point above all loops
  obtain ⟨ζy, hζyre, hyJ, hnot, hwind⟩ := exists_julia_above_loops hb hΨ (A := A) (Γ := Γ)
    (S := S₁) (M' := M') (εl := εl) hS₁
    (fun ξ hξ ζ t hζ ht => hfar ξ hξ ζ t (by linarith) ht) hhigh hεlpos hwind0 hray
  set y := Ψ ζy with hy
  -- distance from the loops at `y`
  have hε'ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ξ ∈ A, ∀ t, ε ≤ dist (Γ ξ t) (cyl ζy) := by
    rw [eventually_all_finite hAfin]
    intro ξ hξ
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((continuous_id.dist continuous_const).comp (Γ ξ).continuous).continuousOn
    have hpos : 0 < dist (Γ ξ t₀) (cyl ζy) := dist_pos.mpr (hnot ξ hξ t₀)
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε t
    exact hε.2.le.trans (ht₀ (mem_univ t))
  obtain ⟨ε', hε', hε'pos⟩ := (hε'ev.and self_mem_nhdsWithin).exists
  have hε'pos : 0 < ε' := hε'pos
  obtain ⟨ρc, hρc, hρcc⟩ := Metric.continuousAt_iff.mp continuous_cyl.continuousAt ε' hε'pos
  set ρ₁ := min ρc (-S₀ - ζy.re) with hρ₁
  have hρ₁pos : 0 < ρ₁ := lt_min hρc (by linarith [le_max_left S₀ (|M₁| + 1)])
  have hρball : ∀ ζ ∈ ball ζy ρ₁, ζ.re < -S₀ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have := (abs_le.mp ((Complex.abs_re_le_norm (ζ - ζy)))).2
    rw [Complex.sub_re] at this
    linarith [min_le_right ρc (-S₀ - ζy.re)]
  have hopen := Outgoing.isOpen_image hΨ (s := ball ζy ρ₁)
    (fun ζ hζ => by show ζ.re < -R; linarith [hρball ζ hζ]) isOpen_ball
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.isOpen_iff.mp hopen y ⟨ζy, mem_ball_self hρ₁pos, rfl⟩
  set r₀ := min r₁ r₂ with hr₀
  have hr₀pos : 0 < r₀ := lt_min hr₁ hr₂pos
  have hyz : y ∈ ball z r₂ := hΨr₂ ζy hζyre
  have hsub : ball y r₀ ⊆ ball z (min rc rN) := by
    intro w hw
    rw [mem_ball] at hw hyz ⊢
    have := dist_triangle w y z
    have h1 : dist w y < r₂ := lt_of_lt_of_le hw (min_le_right _ _)
    rw [hr₂] at h1 hyz
    linarith
  -- every escaping point near `y` lies in the box of an access whose loop is inside all others
  have hinside : ∀ w ∈ ball y r₀, Escapes c w → ∃ ξ ∈ A, InsideAll A Γ ξ ∧
      ∃ Z : ℂ, 0 < Z.re ∧ ‖Z‖ < δ ∧ b w = ξ * Complex.exp Z := by
    intro w hw hwesc
    have hwz : w ∈ ball z rc := ball_subset_ball (min_le_left _ _) (hsub hw)
    obtain ⟨ξ, hξ, Z, hZ, hZδ, hbw⟩ := hcov w hwz hwesc
    refine ⟨ξ, hξ, ?_, Z, hZ, hZδ, hbw⟩
    have hwbox : w = boxPt b ξ Z := by
      rw [boxPt, ← hbw]; exact (b.left_inv (hb.mem_source hwesc)).symm
    obtain ⟨ζw, hζwρ, hΨζw⟩ := hr₁b (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
    have hcylw : cylProj Ψ S₀ b ξ Z = cyl ζw :=
      cylProj_eq hb hξ.1 (hfixA ξ hξ) hΨ hS₀ hinjF hΨε (hboxε ξ hξ) hZ hZδ (n := 0)
        (hρball ζw hζwρ) (by rw [hΨζw, hwbox]; simp)
    have hδ1' : ∀ W : ℂ, ‖W‖ < δ → ‖W‖ ≤ 1 := fun W hW => hW.le.trans hδ1
    -- the hypotheses of the box-point criterion
    have havoid : ∀ ξ' ∈ A, ξ' ≠ ξ → ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → ∀ t,
        Γ ξ' t ≠ cylProj Ψ S₀ b ξ W := by
      intro ξ' hξ' hne W hW hWδ t ht
      obtain ⟨n, ζ, hζ, hΨζ⟩ := hex ξ hξ W hW hWδ
      rw [cylProj_eq hb hξ.1 (hfixA ξ hξ) hΨ hS₀ hinjF hΨε (hboxε ξ hξ) hW hWδ hζ hΨζ] at ht
      obtain ⟨s, hs⟩ := (periodLoop_eq_iff (hηc ξ') (hη1 ξ') _).mp ⟨t, ht⟩
      have hbound := cylProj_mem_loop hb hΨ hS₀ hξ.1 hξ'.1 (hη1 ξ') (hηa ξ' hξ') (hγ ξ' hξ')
        hW (hδ1' W hWδ) hζ hΨζ hs
      have := hsep ξ hξ ξ' hξ' (Ne.symm hne)
      linarith
    have hfray : ∀ t : ℝ, 0 < t → t < δ → ∃ s : Circle, Γ ξ s = cylProj Ψ S₀ b ξ t := by
      intro t ht htδ
      -- the ray point with Böttcher coordinate `ξ e^t`
      set s₀ := Real.logb 1024 t with hs₀
      have h1024 : (1024 : ℝ) ^ s₀ = t := Real.rpow_logb (by norm_num) (by norm_num) ht
      obtain ⟨n, hn⟩ := exists_nat_gt ((η ξ s₀).re + S₀)
      have hηn : η ξ (s₀ + (-n : ℤ)) = η ξ s₀ - n := by
        rw [add_int_of_add_one (hη1 ξ)]; push_cast; ring
      have hre : (η ξ (s₀ + (-n : ℤ))).re < -S₀ := by
        rw [hηn]; simp only [Complex.sub_re, Complex.natCast_re]; linarith
      have hΨη := hfarlift ξ hξ (s₀ + (-n : ℤ)) (by linarith [hre, hS₀])
      rw [rayCurve_eq_boxPt] at hΨη
      have hpow : ((((1024 : ℝ) ^ (s₀ + (-n : ℤ)) : ℝ)) : ℂ) = (t : ℂ) / 1024 ^ n := by
        rw [Real.rpow_add (by norm_num), Real.rpow_intCast, h1024]
        push_cast
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
      rw [hpow] at hΨη
      have htre : 0 < (t : ℂ).re := by simpa using ht
      have htδ' : ‖(t : ℂ)‖ < δ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; exact htδ
      obtain ⟨u, hu⟩ := hloop_pt ξ (s₀ + (-n : ℤ))
      refine ⟨u, ?_⟩
      rw [hu, cylProj_eq hb hξ.1 (hfixA ξ hξ) hΨ hS₀ hinjF hΨε (hboxε ξ hξ) htre htδ' hre hΨη]
      rfl
    have hfc : ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → ContinuousAt (cylProj Ψ S₀ b ξ) W :=
      fun W hW hWδ => continuousAt_cylProj hb hξ.1 (hfixA ξ hξ) hΨ hS₀ hinjF hΨε (hboxε ξ hξ)
        (hex ξ hξ) hW hWδ
    refine insideAll_of_box_point hfc hfray havoid
      (fun ξ' hξ' hne s t => hdisj ξ' hξ' ξ hξ hne s t) hZ hZδ ?_
    intro ξ' hξ' hne
    have hnear : dist (cylProj Ψ S₀ b ξ Z) (cyl ζy) < ε' := by
      rw [hcylw]
      exact hρcc (lt_of_lt_of_le (mem_ball.mp hζwρ) (min_le_left _ _))
    rw [windAbout_eq_of_near (Γ ξ') (hε' ξ' hξ') hnear (hnot ξ' hξ')]
    exact hwind ξ' hξ'
  -- conclusion
  refine ⟨y, hyJ, r₀, hr₀pos, ?_⟩
  have hNsub : ball y r₀ ⊆ N := fun w hw =>
    hballN (ball_subset_ball (min_le_right _ _) (hsub hw))
  by_cases hexi : ∃ ξ ∈ A, InsideAll A Γ ξ
  · obtain ⟨ξs, hξs, hins⟩ := hexi
    obtain ⟨θ, hθ, hθf⟩ := hboxf ξs hξs
    refine ⟨θ, hθ, hNsub, fun w hw hwesc => ?_⟩
    obtain ⟨ξ, hξ, hinξ, Z, hZ, hZδ, hbw⟩ := hinside w hw hwesc
    have hξξ : ξ = ξs := insideAll_unique hdisj hξ hξs hinξ hins
    subst hξξ
    have hwbox : w = b.symm (ξ * Complex.exp Z) := by
      rw [← hbw]; exact (b.left_inv (hb.mem_source hwesc)).symm
    rw [bconj, hbw, hwbox]
    exact hθf Z hZ (lt_of_lt_of_le hZδ hδδb)
  · refine ⟨1, one_pow _, hNsub, fun w hw hwesc => ?_⟩
    obtain ⟨ξ, hξ, hinξ, -⟩ := hinside w hw hwesc
    exact absurd ⟨ξ, hξ, hinξ⟩ hexi

end Submission.Obl.basin_graph_saturation_local_equations
