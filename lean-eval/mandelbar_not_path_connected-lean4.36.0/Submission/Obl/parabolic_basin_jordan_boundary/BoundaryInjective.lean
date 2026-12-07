import Submission.Port.RealIrreducible
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Submission.LeanPool.RiemannMappingTheorem.DerivInj
import Submission.Obl.parabolic_basin_jordan_boundary.ArgWinding

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Injectivity of a Riemann map on the boundary circle

A map `φ` continuous on the closed unit disc, holomorphic and injective inside, sending the disc
into a domain `U` and the circle into `frontier U`, is injective on the circle as soon as
`frontier U` lies in the closure of an unbounded preconnected set `A` disjoint from `closure U`,
and `φ` is constant on no arc of the circle.

If `φ ζ₁ = φ ζ₂` for `ζ₁ ≠ ζ₂`, the image `L` of the chord `[ζ₁, ζ₂]` is a closed path. By an
argument-principle computation (the map `dslope φ w` has a continuous logarithm on the closed disc)
the winding numbers of `L` around the images of points on the two sides of the chord differ by
one, so `L` winds around the image of one of the two circular segments. Approaching the boundary
arc of that segment yields a point of `frontier U` around which `L` winds; but `L` cannot wind
around points of `closure A`, since `A` is unbounded, preconnected and avoids `L`.
-/

namespace Submission.Obl.parabolic_basin_jordan_boundary

open Set Metric Complex Filter Topology
open scoped ComplexConjugate Real

noncomputable section

/-- The point `u e^{iθ}`. -/
def circlePt (u : ℂ) (θ : ℝ) : ℂ := u * exp (θ * I)

/-- The chord from `u e^{-iα}` to `u e^{iα}`, parametrized by `[0, 1]`. -/
def chordPt (u : ℂ) (α t : ℝ) : ℂ := circlePt u (-α) + t * (circlePt u α - circlePt u (-α))

/-- Signed height of `z` above the line of the chord `[u e^{-iα}, u e^{iα}]`. -/
def chordHeight (u : ℂ) (α : ℝ) (z : ℂ) : ℝ := (z * conj u).re - Real.cos α

section Geometry

variable {u : ℂ} {α : ℝ}

theorem mul_conj_eq_one_of_norm (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

theorem circlePt_mul_conj (hu : ‖u‖ = 1) (θ : ℝ) : circlePt u θ * conj u = exp (θ * I) := by
  rw [circlePt, mul_comm u, mul_assoc, mul_conj_eq_one_of_norm hu, mul_one]

theorem norm_circlePt (hu : ‖u‖ = 1) (θ : ℝ) : ‖circlePt u θ‖ = 1 := by
  rw [circlePt, norm_mul, hu, norm_exp_ofReal_mul_I, one_mul]

theorem continuous_circlePt (u : ℂ) : Continuous (circlePt u) := by
  unfold circlePt
  fun_prop

theorem circlePt_two_pi_sub (u : ℂ) (α : ℝ) : circlePt u (2 * π - α) = circlePt u (-α) := by
  unfold circlePt
  congr 1
  have : (((2 * π - α : ℝ)) : ℂ) * I = ((-α : ℝ) : ℂ) * I + 2 * π * I := by
    push_cast
    ring
  rw [this, exp_add, exp_two_pi_mul_I, mul_one]

theorem chordHeight_circlePt (hu : ‖u‖ = 1) (α θ : ℝ) :
    chordHeight u α (circlePt u θ) = Real.cos θ - Real.cos α := by
  rw [chordHeight, circlePt_mul_conj hu, exp_ofReal_mul_I_re]

theorem chordHeight_ofReal_mul (hu : ‖u‖ = 1) (α r : ℝ) :
    chordHeight u α (r * u) = r - Real.cos α := by
  rw [chordHeight, mul_assoc, mul_conj_eq_one_of_norm hu, mul_one, ofReal_re]

theorem norm_ofReal_mul (hu : ‖u‖ = 1) (r : ℝ) : ‖(r : ℂ) * u‖ = |r| := by
  rw [norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs]

theorem continuous_chordHeight (u : ℂ) (α : ℝ) : Continuous (chordHeight u α) := by
  unfold chordHeight
  fun_prop

theorem abs_chordHeight_sub_le (hu : ‖u‖ = 1) (α : ℝ) (z z' : ℂ) :
    |chordHeight u α z - chordHeight u α z'| ≤ ‖z - z'‖ := by
  have h : chordHeight u α z - chordHeight u α z' = ((z - z') * conj u).re := by
    simp only [chordHeight, sub_mul, sub_re]
    ring
  rw [h]
  calc |((z - z') * conj u).re| ≤ ‖(z - z') * conj u‖ := Complex.abs_re_le_norm _
    _ = ‖z - z'‖ := by rw [norm_mul, Complex.norm_conj, hu, mul_one]

theorem chordPt_zero (u : ℂ) (α : ℝ) : chordPt u α 0 = circlePt u (-α) := by
  simp [chordPt]

theorem chordPt_one (u : ℂ) (α : ℝ) : chordPt u α 1 = circlePt u α := by
  simp [chordPt]

theorem continuous_chordPt (u : ℂ) (α : ℝ) : Continuous (chordPt u α) := by
  unfold chordPt
  fun_prop

theorem chordPt_mul_conj (hu : ‖u‖ = 1) (α t : ℝ) :
    chordPt u α t * conj u =
      exp ((-α : ℝ) * I) + t * (exp (α * I) - exp ((-α : ℝ) * I)) := by
  rw [chordPt, add_mul, mul_assoc, sub_mul, circlePt_mul_conj hu, circlePt_mul_conj hu]

theorem chordHeight_chordPt (hu : ‖u‖ = 1) (α t : ℝ) : chordHeight u α (chordPt u α t) = 0 := by
  rw [chordHeight, chordPt_mul_conj hu, add_re, re_ofReal_mul, sub_re, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_re, Real.cos_neg]
  ring

theorem norm_chordPt_lt (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : ‖chordPt u α t‖ < 1 := by
  have hnorm : ‖chordPt u α t‖ = ‖chordPt u α t * conj u‖ := by
    rw [norm_mul, Complex.norm_conj, hu, mul_one]
  rw [hnorm, chordPt_mul_conj hu]
  set z := exp ((-α : ℝ) * I) + t * (exp (α * I) - exp ((-α : ℝ) * I)) with hz
  have hre : z.re = Real.cos α := by
    rw [hz, add_re, re_ofReal_mul, sub_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have him : z.im = (2 * t - 1) * Real.sin α := by
    rw [hz, add_im, im_ofReal_mul, sub_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hlt : ‖z‖ ^ 2 < 1 := by
    rw [h2, hre, him]
    have hpos : 0 < Real.sin α * Real.sin α * (t * (1 - t)) :=
      mul_pos (mul_pos hsin hsin) (mul_pos ht.1 (by linarith [ht.2]))
    nlinarith [Real.sin_sq_add_cos_sq α]
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg z]

theorem norm_chordPt_le (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖chordPt u α t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, chordPt_zero, norm_circlePt hu]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, chordPt_one, norm_circlePt hu]
  exact (norm_chordPt_lt hu hα0 hαπ ⟨h0, h1⟩).le

theorem cos_le_cos_of_mem_Icc_two_pi_sub (hα0 : 0 < α) {θ : ℝ} (hθ : θ ∈ Icc α (2 * π - α)) :
    Real.cos θ ≤ Real.cos α := by
  rcases le_total θ π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le h hθ.1
  · have hc : Real.cos θ = Real.cos (2 * π - θ) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      ring
    rw [hc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith [hθ.2])

theorem cos_le_cos_of_mem_Icc_neg (hαπ : α < π) {θ : ℝ} (hθ : θ ∈ Icc (-α) α) :
    Real.cos α ≤ Real.cos θ := by
  rw [← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hαπ.le (abs_le.2 ⟨hθ.1, hθ.2⟩)

end Geometry

section Winding

variable {u : ℂ} {α : ℝ}

/-- The two arcs between `u e^{-iα}` and `u e^{iα}` make up the full circle. -/
theorem argChange_arcs_add (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π) {w : ℂ}
    (hw : ‖w‖ < 1) :
    argChange (fun θ => circlePt u θ - w) (-α) α +
      argChange (fun θ => circlePt u θ - w) α (2 * π - α) = 2 * π * I := by
  have hπ := Real.pi_pos
  rw [← argChange_add_interval (by linarith) (by linarith)]
  · have h := argChange_circle hu hw (-α)
    rw [show -α + 2 * π = 2 * π - α by ring] at h
    exact h
  · exact ((continuous_circlePt u).sub continuous_const).continuousOn
  · intro θ _ h
    rw [sub_eq_zero] at h
    have h' := norm_circlePt hu θ
    rw [h] at h'
    linarith

/-- Seen from a point strictly above the chord, the loop formed by the chord and the lower arc
does not wind. -/
theorem argChange_chord_add_arc_of_pos (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π) {w : ℂ}
    (hw : 0 < chordHeight u α w) :
    argChange (fun t => chordPt u α t - w) 0 1 +
      argChange (fun θ => circlePt u θ - w) α (2 * π - α) = 0 := by
  have hmem : ∀ z, chordHeight u α z ≤ 0 → (z - w) * (-conj u) ∈ slitPlane := by
    intro z hz
    have h : ((z - w) * (-conj u)).re = chordHeight u α w - chordHeight u α z := by
      simp only [chordHeight, mul_neg, sub_mul, neg_re, sub_re]
      ring
    rw [mem_slitPlane_iff]
    left
    rw [h]
    linarith
  rw [argChange_eq_log_sub_of_mul_mem_slitPlane (f := fun t => chordPt u α t - w) zero_le_one
      ((continuous_chordPt u α).sub continuous_const).continuousOn
      (fun t _ => hmem _ (chordHeight_chordPt hu α t).le),
    argChange_eq_log_sub_of_mul_mem_slitPlane (f := fun θ => circlePt u θ - w) (by linarith)
      ((continuous_circlePt u).sub continuous_const).continuousOn
      (fun θ hθ => hmem _ (by
        rw [chordHeight_circlePt hu]
        linarith [cos_le_cos_of_mem_Icc_two_pi_sub hα0 hθ]))]
  simp only [chordPt_zero, chordPt_one, circlePt_two_pi_sub]
  ring

/-- Seen from a point strictly below the chord, the chord and the upper arc have the same
argument change. -/
theorem argChange_chord_eq_arc_of_neg (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π) {w : ℂ}
    (hw : chordHeight u α w < 0) :
    argChange (fun t => chordPt u α t - w) 0 1 =
      argChange (fun θ => circlePt u θ - w) (-α) α := by
  have hmem : ∀ z, 0 ≤ chordHeight u α z → (z - w) * conj u ∈ slitPlane := by
    intro z hz
    have h : ((z - w) * conj u).re = chordHeight u α z - chordHeight u α w := by
      simp only [chordHeight, sub_mul, sub_re]
      ring
    rw [mem_slitPlane_iff]
    left
    rw [h]
    linarith
  rw [argChange_eq_log_sub_of_mul_mem_slitPlane (f := fun t => chordPt u α t - w) zero_le_one
      ((continuous_chordPt u α).sub continuous_const).continuousOn
      (fun t _ => hmem _ (chordHeight_chordPt hu α t).ge),
    argChange_eq_log_sub_of_mul_mem_slitPlane (f := fun θ => circlePt u θ - w) (by linarith)
      ((continuous_circlePt u).sub continuous_const).continuousOn
      (fun θ hθ => hmem _ (by
        rw [chordHeight_circlePt hu]
        linarith [cos_le_cos_of_mem_Icc_neg hαπ hθ]))]
  simp only [chordPt_zero, chordPt_one]

end Winding

section Transport

/-- The difference quotient of an injective holomorphic map of the disc, continuous on the closed
disc with boundary values off `U ⊇ φ(disc)`, does not vanish on the closed disc. -/
theorem dslope_ne_zero_of_injOn {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1)) (hφi : InjOn φ (ball (0:ℂ) 1))
    (hφU : MapsTo φ (ball (0:ℂ) 1) U) (hφS : MapsTo φ (sphere (0:ℂ) 1) (frontier U))
    {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : ∀ z ∈ closedBall (0:ℂ) 1, dslope φ w z ≠ 0 := by
  intro z hz
  by_cases hzw : z = w
  · subst hzw
    rw [dslope_same]
    exact deriv_ne_zero_of_inj isOpen_ball hφd hφi hw
  · rw [dslope_of_ne _ hzw, slope_def_field]
    have hne : φ z ≠ φ w := by
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact fun he => hzw (hφi (mem_ball_zero_iff.2 h) hw he)
      · intro he
        have h1 : φ z ∈ frontier U := hφS (mem_sphere_zero_iff_norm.2 h)
        rw [hU.frontier_eq, he] at h1
        exact h1.2 (hφU hw)
    exact div_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hzw)

/-- **Argument principle for a univalent map**: along any path in the closed disc avoiding `w`,
the argument changes of `φ - φ w` and of `id - w` differ by the increment of a fixed function
`Q` (a continuous logarithm of `dslope φ w` on the closed disc). -/
theorem exists_argChange_comp_sub {φ : ℂ → ℂ} (hφc : ContinuousOn φ (closedBall (0:ℂ) 1))
    (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1)
    (hq0 : ∀ z ∈ closedBall (0:ℂ) 1, dslope φ w z ≠ 0) :
    ∃ Q : ℂ → ℂ, ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
      MapsTo γ (Icc a b) (closedBall (0:ℂ) 1) → (∀ t ∈ Icc a b, γ t ≠ w) →
      argChange (fun t => φ (γ t) - φ w) a b =
        argChange (fun t => γ t - w) a b + (Q (γ b) - Q (γ a)) := by
  have hnhds : closedBall (0:ℂ) 1 ∈ 𝓝 w :=
    mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
  have hqc : ContinuousOn (dslope φ w) (closedBall (0:ℂ) 1) :=
    (continuousOn_dslope hnhds).2 ⟨hφc, hφd.differentiableAt (isOpen_ball.mem_nhds hw)⟩
  obtain ⟨Q, hQ⟩ := exists_isLogOn_closedBall hqc hq0
  refine ⟨Q, fun γ a b hab hγ hγD hγw => ?_⟩
  have hfac : EqOn (fun t => φ (γ t) - φ w) (fun t => (γ t - w) * dslope φ w (γ t))
      (Icc a b) := by
    intro t _
    simp only
    rw [← sub_smul_dslope φ w (γ t), smul_eq_mul]
  rw [argChange_congr hab hfac, argChange_mul (f := fun t => γ t - w)
      (g := fun t => dslope φ w (γ t)) hab (hγ.sub continuousOn_const)
      (fun t ht => sub_ne_zero.2 (hγw t ht)) (hqc.comp hγ hγD) (fun t ht => hq0 _ (hγD ht)),
    argChange_comp_of_isLogOn hQ hab hγ hγD]

end Transport

/-- A closed path avoiding an unbounded preconnected set `A` does not wind around points of
`closure A`. -/
theorem argChange_sub_eq_zero_of_mem_closure {A : Set ℂ} (hA : IsPreconnected A)
    (hAunb : ¬ Bornology.IsBounded A) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b) (hγA : ∀ t ∈ Icc a b, γ t ∉ A)
    {y : ℂ} (hy : y ∈ closure A) (hyγ : ∀ t ∈ Icc a b, γ t ≠ y) :
    argChange (fun t => γ t - y) a b = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  have hfar : ∃ a₀ ∈ A, M < ‖a₀‖ := by
    by_contra h
    push Not at h
    exact hAunb ((isBounded_closedBall (x := (0:ℂ)) (r := M)).subset
      fun z hz => mem_closedBall_zero_iff.2 (h z hz))
  obtain ⟨a₀, ha₀A, ha₀M⟩ := hfar
  have h0 : argChange (fun t => γ t - a₀) a b = 0 :=
    argChange_sub_eq_zero_of_norm_lt hab hγ hclosed (fun t ht => (hM t ht).trans_lt ha₀M)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (argChange_sub_eventually_eq hab hγ hclosed hyγ)
  obtain ⟨a₁, ha₁A, ha₁y⟩ := Metric.mem_closure_iff.1 hy ε hε
  have h1 := hball (by rw [dist_comm]; exact ha₁y)
  rw [← h1, argChange_sub_eq_of_isPreconnected hab hγ hclosed hA
    (fun z hz t ht h => hγA t ht (h ▸ hz)) ha₁A ha₀A, h0]

/-- If `z` is closer to `z'` than `σ h(z')`, then `σ h(z)` is positive. -/
theorem sigma_chordHeight_pos_of_near {u : ℂ} {α σ : ℝ} (hu : ‖u‖ = 1) (hσ : |σ| = 1)
    {z z' : ℂ} (hd : ‖z - z'‖ < σ * chordHeight u α z') : 0 < σ * chordHeight u α z := by
  have h1 := abs_chordHeight_sub_le hu α z z'
  have h2 : -|σ * (chordHeight u α z - chordHeight u α z')| ≤
      σ * (chordHeight u α z - chordHeight u α z') := neg_abs_le _
  rw [abs_mul, hσ, one_mul] at h2
  nlinarith

/-- The final contradiction: the image of the chord cannot wind around the image of a point on
either side of the chord. -/
theorem false_of_chord_winding_ne_zero {U A : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hφc : ContinuousOn φ (closedBall (0:ℂ) 1)) (hφi : InjOn φ (ball (0:ℂ) 1))
    (hφU : MapsTo φ (ball (0:ℂ) 1) U) (hφS : MapsTo φ (sphere (0:ℂ) 1) (frontier U))
    (hnc : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ε > (0:ℝ), ∀ x : ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ dist ζ ξ < ε ∧ φ ζ ≠ x)
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hAU : Disjoint A (closure U)) (hfrA : frontier U ⊆ closure A)
    {u : ℂ} {α : ℝ} (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π)
    (heq : φ (circlePt u (-α)) = φ (circlePt u α))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : ‖w‖ < 1) (hσw : 0 < σ * chordHeight u α w)
    (hP : argChange (fun t => φ (chordPt u α t) - φ w) 0 1 ≠ 0) : False := by
  have hcos1 : Real.cos α < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
    rwa [Real.cos_zero] at this
  have hcos2 : -1 < Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαπ
    rwa [Real.cos_pi] at this
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσcos : 0 < 1 - σ * Real.cos α := by rcases hσ with rfl | rfl <;> linarith
  obtain ⟨x, hx⟩ : ∃ x, φ (circlePt u (-α)) = x := ⟨_, rfl⟩
  set L : ℝ → ℂ := fun t => φ (chordPt u α t) with hL
  have hKD : MapsTo (chordPt u α) (Icc (0:ℝ) 1) (closedBall (0:ℂ) 1) := fun t ht =>
    mem_closedBall_zero_iff.2 (norm_chordPt_le hu hα0 hαπ ht)
  have hLc : ContinuousOn L (Icc 0 1) := hφc.comp (continuous_chordPt u α).continuousOn hKD
  have hLcl : L 0 = L 1 := by simp only [L, chordPt_zero, chordPt_one, heq]
  have hK : ∀ t ∈ Icc (0:ℝ) 1, ‖chordPt u α t‖ < 1 ∨ L t = x := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · right
      simp only [L, ← h0, chordPt_zero, hx]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · right
      simp only [L, h1, chordPt_one, ← heq, hx]
    exact Or.inl (norm_chordPt_lt hu hα0 hαπ ⟨h0, h1⟩)
  have hxfr : x ∈ frontier U := by
    rw [← hx]
    exact hφS (mem_sphere_zero_iff_norm.2 (norm_circlePt hu _))
  have hUfr : ∀ y ∈ U, y ∉ frontier U := fun y hy h => by
    rw [hU.frontier_eq] at h
    exact h.2 hy
  -- the side `C` of the chord containing `w`
  set C : Set ℂ := ball (0:ℂ) 1 ∩ {z | 0 < σ * chordHeight u α z} with hC
  have hconv : Convex ℝ {z : ℂ | 0 < σ * chordHeight u α z} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
    have hlin : σ * chordHeight u α (a • z₁ + b • z₂) =
        a * (σ * chordHeight u α z₁) + b * (σ * chordHeight u α z₂) := by
      have hre : ((a • z₁ + b • z₂) * conj u).re = a * (z₁ * conj u).re + b * (z₂ * conj u).re := by
        simp only [add_mul, smul_mul_assoc, add_re, smul_re, smul_eq_mul]
      simp only [chordHeight, hre]
      linear_combination (σ * Real.cos α) * hab
    rw [hlin]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0, zero_add] at hab
      rw [← ha0, hab]
      linarith
    · nlinarith
  have hCpre : IsPreconnected C := ((convex_ball (0:ℂ) 1).inter hconv).isPreconnected
  have hwC : w ∈ C := ⟨mem_ball_zero_iff.2 hw, hσw⟩
  have hφCpre : IsPreconnected (φ '' C) :=
    hCpre.image φ (hφc.mono (inter_subset_left.trans ball_subset_closedBall))
  have hCavoid : ∀ y ∈ φ '' C, ∀ t ∈ Icc (0:ℝ) 1, L t ≠ y := by
    rintro y ⟨c, hc, rfl⟩ t ht
    rcases hK t ht with h | h
    · intro he
      have hct : chordPt u α t = c := hφi (mem_ball_zero_iff.2 h) hc.1 he
      have h0 := chordHeight_chordPt hu α t
      rw [hct] at h0
      have := hc.2
      rw [mem_ofPred_eq, h0, mul_zero] at this
      exact lt_irrefl 0 this
    · rw [h]
      intro he
      exact hUfr _ (hφU hc.1) (he ▸ hxfr)
  have hφC : ∀ c ∈ C, argChange (fun t => L t - φ c) 0 1 = argChange (fun t => L t - φ w) 0 1 :=
    fun c hc => argChange_sub_eq_of_isPreconnected zero_le_one hLc hLcl hφCpre hCavoid
      ⟨c, hc, rfl⟩ ⟨w, hwC, rfl⟩
  -- a boundary point on the arc of `C` where `φ` differs from `x`
  have hσu : 0 < σ * chordHeight u α ((σ : ℂ) * u) := by
    rw [chordHeight_ofReal_mul hu]
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    nlinarith
  obtain ⟨ξ, hξ1, hξd, hξx⟩ := hnc ((σ : ℂ) * u) (by rw [norm_ofReal_mul hu, hσabs]) _ hσu x
  have hσξ : 0 < σ * chordHeight u α ξ :=
    sigma_chordHeight_pos_of_near hu hσabs (by rw [← dist_eq_norm]; exact hξd)
  set y := φ ξ with hy
  have hyfr : y ∈ frontier U := hφS (mem_sphere_zero_iff_norm.2 hξ1)
  have hyL : ∀ t ∈ Icc (0:ℝ) 1, L t ≠ y := by
    intro t ht
    rcases hK t ht with h | h
    · intro he
      have hfr : L t ∈ frontier U := by rw [he]; exact hyfr
      exact hUfr _ (hφU (mem_ball_zero_iff.2 h)) hfr
    · rw [h]
      exact fun he => hξx he.symm
  -- `L` winds around `y` as it winds around `φ w`
  have hPy : argChange (fun t => L t - y) 0 1 = argChange (fun t => L t - φ w) 0 1 := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.1 (argChange_sub_eventually_eq zero_le_one hLc hLcl hyL)
    obtain ⟨δ, hδ, hδφ⟩ :=
      Metric.continuousWithinAt_iff.1 (hφc ξ (mem_closedBall_zero_iff.2 hξ1.le)) ε hε
    set η : ℝ := min (min δ (σ * chordHeight u α ξ)) 1 / 2 with hη
    have hη0 : 0 < η := by
      have : 0 < min (min δ (σ * chordHeight u α ξ)) 1 := lt_min (lt_min hδ hσξ) one_pos
      rw [hη]
      linarith
    have hηle : min (min δ (σ * chordHeight u α ξ)) 1 ≤ min δ (σ * chordHeight u α ξ) :=
      min_le_left _ _
    have hηδ : η < δ := by
      have := min_le_left δ (σ * chordHeight u α ξ)
      rw [hη]
      linarith
    have hηh : η < σ * chordHeight u α ξ := by
      have := min_le_right δ (σ * chordHeight u α ξ)
      rw [hη]
      linarith
    have hη1 : η < 1 := by
      have := min_le_right (min δ (σ * chordHeight u α ξ)) 1
      rw [hη]
      linarith
    set z : ℂ := ((1 - η : ℝ) : ℂ) * ξ with hz
    have hzξ : ‖z - ξ‖ = η := by
      have : z - ξ = ((-η : ℝ) : ℂ) * ξ := by
        rw [hz]
        push_cast
        ring
      rw [this, norm_mul, hξ1, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη0]
    have hz1 : ‖z‖ < 1 := by
      rw [hz, norm_mul, hξ1, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hzC : z ∈ C := ⟨mem_ball_zero_iff.2 hz1,
      sigma_chordHeight_pos_of_near hu hσabs (by rw [hzξ]; exact hηh)⟩
    have h1 : dist (φ z) y < ε :=
      hδφ (mem_closedBall_zero_iff.2 hz1.le) (by rw [dist_eq_norm, hzξ]; exact hηδ)
    rw [← hball h1, hφC z hzC]
  -- but `L` does not wind around points of `closure A`
  have hLU : ∀ t ∈ Icc (0:ℝ) 1, L t ∉ A := by
    intro t ht hA'
    have hcl : L t ∈ closure U := by
      rcases hK t ht with h | h
      · exact subset_closure (hφU (mem_ball_zero_iff.2 h))
      · rw [h]
        exact frontier_subset_closure hxfr
    exact hAU.ne_of_mem hA' hcl rfl
  have hPy0 : argChange (fun t => L t - y) 0 1 = 0 :=
    argChange_sub_eq_zero_of_mem_closure hA hAunb zero_le_one hLc hLcl hLU (hfrA hyfr) hyL
  exact hP (hPy ▸ hPy0)

/-- A collision `φ (u e^{-iα}) = φ (u e^{iα})` on the circle is impossible. -/
theorem false_of_chord_collision {U A : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφc : ContinuousOn φ (closedBall (0:ℂ) 1)) (hφd : DifferentiableOn ℂ φ (ball (0:ℂ) 1))
    (hφi : InjOn φ (ball (0:ℂ) 1)) (hφU : MapsTo φ (ball (0:ℂ) 1) U)
    (hφS : MapsTo φ (sphere (0:ℂ) 1) (frontier U))
    (hnc : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ε > (0:ℝ), ∀ x : ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ dist ζ ξ < ε ∧ φ ζ ≠ x)
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hAU : Disjoint A (closure U)) (hfrA : frontier U ⊆ closure A)
    {u : ℂ} {α : ℝ} (hu : ‖u‖ = 1) (hα0 : 0 < α) (hαπ : α < π)
    (heq : φ (circlePt u (-α)) = φ (circlePt u α)) : False := by
  have hπ := Real.pi_pos
  have hcos1 : Real.cos α < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα0
    rwa [Real.cos_zero] at this
  have hcos2 : -1 < Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le le_rfl hαπ
    rwa [Real.cos_pi] at this
  have hUfr : ∀ y ∈ U, y ∉ frontier U := fun y hy h => by
    rw [hU.frontier_eq] at h
    exact h.2 hy
  have hKD : MapsTo (chordPt u α) (Icc (0:ℝ) 1) (closedBall (0:ℂ) 1) := fun t ht =>
    mem_closedBall_zero_iff.2 (norm_chordPt_le hu hα0 hαπ ht)
  have hED : ∀ s : Set ℝ, MapsTo (circlePt u) s (closedBall (0:ℂ) 1) := fun s θ _ =>
    mem_closedBall_zero_iff.2 (norm_circlePt hu θ).le
  -- transport of winding numbers by `φ`
  have hT : ∀ w : ℂ, ‖w‖ < 1 → chordHeight u α w ≠ 0 →
      argChange (fun t => φ (chordPt u α t) - φ w) 0 1 +
        argChange (fun θ => φ (circlePt u θ) - φ w) α (2 * π - α) =
      argChange (fun t => chordPt u α t - w) 0 1 +
        argChange (fun θ => circlePt u θ - w) α (2 * π - α) := by
    intro w hw hhw
    have hwb : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hw
    obtain ⟨Q, hQ⟩ := exists_argChange_comp_sub hφc hφd hwb
      (dslope_ne_zero_of_injOn hU hφd hφi hφU hφS hwb)
    have h1 := hQ (chordPt u α) 0 1 zero_le_one (continuous_chordPt u α).continuousOn hKD
      (fun t _ h => hhw (h ▸ chordHeight_chordPt hu α t))
    have h2 := hQ (circlePt u) α (2 * π - α) (by linarith) (continuous_circlePt u).continuousOn
      (hED _) (fun θ _ h => by
        have h' := norm_circlePt hu θ
        rw [h] at h'
        linarith)
    rw [h1, h2, chordPt_zero, chordPt_one, circlePt_two_pi_sub]
    ring
  -- the two test points
  set wP : ℂ := (((1 + Real.cos α) / 2 : ℝ) : ℂ) * u with hwP
  set wM : ℂ := (((-(1 - Real.cos α)) / 2 : ℝ) : ℂ) * u with hwM
  have hnP : ‖wP‖ < 1 := by
    rw [hwP, norm_ofReal_mul hu, abs_lt]
    constructor <;> linarith
  have hnM : ‖wM‖ < 1 := by
    rw [hwM, norm_ofReal_mul hu, abs_lt]
    constructor <;> linarith
  have hhP : 0 < chordHeight u α wP := by
    rw [hwP, chordHeight_ofReal_mul hu]
    linarith
  have hhM : chordHeight u α wM < 0 := by
    rw [hwM, chordHeight_ofReal_mul hu]
    linarith
  -- the arc term is the same for both points
  have hR : argChange (fun θ => φ (circlePt u θ) - φ wP) α (2 * π - α) =
      argChange (fun θ => φ (circlePt u θ) - φ wM) α (2 * π - α) :=
    argChange_sub_eq_of_isPreconnected (by linarith)
      (hφc.comp (continuous_circlePt u).continuousOn (hED _))
      (by simp only [Function.comp_apply, circlePt_two_pi_sub, heq]) hUc
      (fun y hy θ _ h => hUfr y hy (h ▸ hφS (mem_sphere_zero_iff_norm.2 (norm_circlePt hu θ))))
      (hφU (mem_ball_zero_iff.2 hnP)) (hφU (mem_ball_zero_iff.2 hnM))
  have eP := hT wP hnP hhP.ne'
  rw [argChange_chord_add_arc_of_pos hu hα0 hαπ hhP] at eP
  have eM := hT wM hnM hhM.ne
  rw [argChange_chord_eq_arc_of_neg hu hα0 hαπ hhM, argChange_arcs_add hu hα0 hαπ hnM] at eM
  have hdiff : argChange (fun t => φ (chordPt u α t) - φ wM) 0 1 -
      argChange (fun t => φ (chordPt u α t) - φ wP) 0 1 = 2 * π * I := by
    linear_combination eM - eP + hR
  by_cases hP0 : argChange (fun t => φ (chordPt u α t) - φ wP) 0 1 = 0
  · rw [hP0, sub_zero] at hdiff
    exact false_of_chord_winding_ne_zero hU hφc hφi hφU hφS hnc hA hAunb hAU hfrA hu hα0 hαπ heq
      (σ := -1) (Or.inr rfl) hnM (by linarith) (by rw [hdiff]; exact two_pi_I_ne_zero)
  · exact false_of_chord_winding_ne_zero hU hφc hφi hφU hφS hnc hA hAunb hAU hfrA hu hα0 hαπ heq
      (σ := 1) (Or.inl rfl) hnP (by linarith) hP0

/-- Two distinct points of the unit circle are `u e^{-iα}` and `u e^{iα}` for some unit `u` and
`0 < α < π`. -/
theorem exists_circlePt_eq {ζ₁ ζ₂ : ℂ} (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1) (harg : arg ζ₁ < arg ζ₂) :
    ∃ (u : ℂ) (α : ℝ), ‖u‖ = 1 ∧ 0 < α ∧ α < π ∧ circlePt u (-α) = ζ₁ ∧ circlePt u α = ζ₂ := by
  have e1 : exp (arg ζ₁ * I) = ζ₁ := by
    have := norm_mul_exp_arg_mul_I ζ₁
    rwa [h1, ofReal_one, one_mul] at this
  have e2 : exp (arg ζ₂ * I) = ζ₂ := by
    have := norm_mul_exp_arg_mul_I ζ₂
    rwa [h2, ofReal_one, one_mul] at this
  refine ⟨exp ((((arg ζ₁ + arg ζ₂) / 2 : ℝ)) * I), (arg ζ₂ - arg ζ₁) / 2,
    norm_exp_ofReal_mul_I _, by linarith, ?_, ?_, ?_⟩
  · linarith [neg_pi_lt_arg ζ₁, arg_le_pi ζ₂]
  · rw [circlePt, ← exp_add]
    convert e1 using 2
    push_cast
    ring
  · rw [circlePt, ← exp_add]
    convert e2 using 2
    push_cast
    ring

/-- **Boundary injectivity.** A map continuous on the closed unit disc, holomorphic and injective
inside, sending the disc into a domain `U` and the circle into `frontier U`, constant on no arc
of the circle, is injective on the circle when `frontier U` lies in the closure of an unbounded
preconnected set disjoint from `closure U`. -/
theorem injOn_sphere_of_unbounded_complement {U A : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφc : ContinuousOn φ (Metric.closedBall (0:ℂ) 1))
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0:ℂ) 1))
    (hφi : Set.InjOn φ (Metric.ball (0:ℂ) 1))
    (hφU : Set.MapsTo φ (Metric.ball (0:ℂ) 1) U)
    (hφS : Set.MapsTo φ (Metric.sphere (0:ℂ) 1) (frontier U))
    (hnc : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ ε > (0:ℝ), ∀ x : ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ dist ζ ξ < ε ∧ φ ζ ≠ x)
    (hA : IsPreconnected A) (hAunb : ¬ Bornology.IsBounded A)
    (hAU : Disjoint A (closure U))
    (hfrA : frontier U ⊆ closure A) :
    Set.InjOn φ (Metric.sphere (0:ℂ) 1) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ heq
  by_contra hne
  rw [mem_sphere_zero_iff_norm] at hζ₁ hζ₂
  have key : ∀ ξ₁ ξ₂ : ℂ, ‖ξ₁‖ = 1 → ‖ξ₂‖ = 1 → φ ξ₁ = φ ξ₂ → arg ξ₁ < arg ξ₂ → False := by
    intro ξ₁ ξ₂ h1 h2 he ha
    obtain ⟨u, α, hu, hα0, hαπ, hu1, hu2⟩ := exists_circlePt_eq h1 h2 ha
    exact false_of_chord_collision hU hUc hφc hφd hφi hφU hφS hnc hA hAunb hAU hfrA hu hα0 hαπ
      (by rw [hu1, hu2]; exact he)
  have harg : arg ζ₁ ≠ arg ζ₂ := by
    intro h
    apply hne
    have e1 : exp (arg ζ₁ * I) = ζ₁ := by
      have := norm_mul_exp_arg_mul_I ζ₁
      rwa [hζ₁, ofReal_one, one_mul] at this
    have e2 : exp (arg ζ₂ * I) = ζ₂ := by
      have := norm_mul_exp_arg_mul_I ζ₂
      rwa [hζ₂, ofReal_one, one_mul] at this
    calc ζ₁ = exp (arg ζ₁ * I) := e1.symm
      _ = exp (arg ζ₂ * I) := by rw [h]
      _ = ζ₂ := e2
  rcases lt_or_gt_of_ne harg with h | h
  · exact key ζ₁ ζ₂ hζ₁ hζ₂ heq h
  · exact key ζ₂ ζ₁ hζ₂ hζ₁ heq.symm h

end

end Submission.Obl.parabolic_basin_jordan_boundary
