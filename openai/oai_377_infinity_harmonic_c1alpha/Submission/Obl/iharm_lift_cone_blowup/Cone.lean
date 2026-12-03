import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_lift_cone_blowup.Viscosity

/-! Adapted from this LOT tree, obligation o004, session x0012,
branch x0012, commit b4ab018, Submission/Obl/iharm_c1alpha_of_liouville/Cone.lean. -/

/-!
# Comparison with cones (paper, Lemma 2.2)

The cone `coneFun z L γ Y = L‖Y - z‖ - γ‖Y - z‖²` is `C²` away from `z`, with infinity Laplacian
`-2γ(L - 2γ‖Y - z‖)²` there. A subsolution whose increments from `z` on `closedBall z r` are at
most `M` satisfies `w Z - w z ≤ (M / r) ‖Z - z‖` on that ball (`cone_upper`).

Consequences: the two-sided bound `IsIH.abs_sub_le_of_osc`, Lipschitz bounds on convex sets from
uniform local ones (`lipschitz_of_local_on_convex`), and the bound used in §3:
`IsIH.lipschitz_seven_eighths` (`|w| ≤ M` on `B₁` gives `32 M`-Lipschitz on `B̄_{7/8}`).
-/

namespace Submission.Obl.iharm_lift_cone_blowup

open Filter Topology Set Metric InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem hasFDerivAt_norm_sub {z Z : E} (h : Z ≠ z) :
    HasFDerivAt (fun Y => ‖Y - z‖) (innerSL ℝ (‖Z - z‖⁻¹ • (Z - z))) Z := by
  have hne : ‖Z - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have h1 : HasFDerivAt (fun Y => ‖Y - z‖ ^ 2)
      (2 • (innerSL ℝ (Z - z)).comp (ContinuousLinearMap.id ℝ E)) Z :=
    ((hasFDerivAt_id Z).sub_const z).norm_sq
  have h2 := h1.sqrt (by positivity)
  have h3 : (fun Y => Real.sqrt (‖Y - z‖ ^ 2)) = fun Y => ‖Y - z‖ := by
    funext Y; exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  convert h2 using 1
  ext v
  rw [Real.sqrt_sq (norm_nonneg _)]
  simp only [innerSL_apply_apply, real_inner_smul_left, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

/-- The cone function `L‖Y - z‖ - γ‖Y - z‖²`. -/
noncomputable def coneFun (z : E) (L γ : ℝ) (Y : E) : ℝ := L * ‖Y - z‖ - γ * ‖Y - z‖ ^ 2

omit [CompleteSpace E] in
theorem coneFun_contDiffAt {z Z : E} (h : Z ≠ z) (L γ : ℝ) : ContDiffAt ℝ 2 (coneFun z L γ) Z := by
  have h1 : ContDiffAt ℝ 2 (fun Y : E => ‖Y - z‖) Z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h)
  have h2 : ContDiffAt ℝ 2 (fun Y : E => ‖Y - z‖ ^ 2) Z :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact (contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)

theorem coneFun_gradient {z Z : E} (h : Z ≠ z) (L γ : ℝ) :
    gradient (coneFun z L γ) Z = (L - 2 * γ * ‖Z - z‖) • (‖Z - z‖⁻¹ • (Z - z)) := by
  have hne : ‖Z - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have h1 := hasFDerivAt_norm_sub h
  have h2 : HasFDerivAt (fun Y => ‖Y - z‖ ^ 2)
      (2 • (innerSL ℝ (Z - z)).comp (ContinuousLinearMap.id ℝ E)) Z :=
    ((hasFDerivAt_id Z).sub_const z).norm_sq
  have h3 : HasFDerivAt (coneFun z L γ) _ Z := (h1.const_mul L).sub (h2.const_mul γ)
  have hg : HasGradientAt (coneFun z L γ) ((L - 2 * γ * ‖Z - z‖) • (‖Z - z‖⁻¹ • (Z - z))) Z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h3 using 1
    ext v
    simp only [toDual_apply_apply, real_inner_smul_left, sub_apply, smul_apply,
      innerSL_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  exact hg.gradient

omit [CompleteSpace E] in
theorem coneFun_hessian_radial {z Z : E} (h : Z ≠ z) (L γ : ℝ) :
    fderiv ℝ (fderiv ℝ (coneFun z L γ)) Z (‖Z - z‖⁻¹ • (Z - z)) (‖Z - z‖⁻¹ • (Z - z)) =
      -2 * γ := by
  set ρ := ‖Z - z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  set e := ρ⁻¹ • (Z - z) with he
  have hline : ∀ τ : ℝ, -ρ < τ → ‖Z + τ • e - z‖ = ρ + τ := by
    intro τ hτ
    have hρe : ρ • e = Z - z := by rw [he, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    have : Z + τ • e - z = (ρ + τ) • e := by rw [add_smul, hρe]; abel
    rw [this, norm_smul, he, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos hρ0, abs_of_pos (by linarith : (0:ℝ) < ρ + τ), inv_mul_cancel₀ hρ0.ne', mul_one]
  have hnear : ∀ᶠ τ in 𝓝 (0:ℝ), -ρ < τ := Ioi_mem_nhds (by linarith)
  refine hessian_eq_of_line (coneFun_contDiffAt h L γ)
    (f := fun τ => L * (ρ + τ) - γ * (ρ + τ) ^ 2) (g := fun τ => L - 2 * γ * (ρ + τ)) ?_ ?_ ?_
  · filter_upwards [hnear] with τ hτ
    simp only [coneFun, hline τ hτ]
  · refine Eventually.of_forall fun τ => ?_
    have h1 : HasDerivAt (fun τ : ℝ => ρ + τ) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add ρ
    have h2 := (h1.const_mul L).sub ((h1.pow 2).const_mul γ)
    convert h2 using 1
    simp; ring
  · have h1 : HasDerivAt (fun τ : ℝ => ρ + τ) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add ρ
    have h2 := (h1.const_mul (2 * γ)).const_sub L
    convert h2 using 1
    ring

theorem coneFun_infLap {z Z : E} (h : Z ≠ z) (L γ : ℝ) :
    fderiv ℝ (fderiv ℝ (coneFun z L γ)) Z (gradient (coneFun z L γ) Z)
        (gradient (coneFun z L γ) Z) = -2 * γ * (L - 2 * γ * ‖Z - z‖) ^ 2 := by
  rw [coneFun_gradient h]
  have hD : ∀ (c : ℝ) (e : E), fderiv ℝ (fderiv ℝ (coneFun z L γ)) Z (c • e) (c • e) =
      c * c * fderiv ℝ (fderiv ℝ (coneFun z L γ)) Z e e := by
    intro c e; simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hD, coneFun_hessian_radial h]
  ring


/-- **Comparison with cones** (Lemma 2.2): a subsolution lies below the cone of slope `M / r`
over a closed ball on which its increments from the center are at most `M`. -/
theorem cone_upper [FiniteDimensional ℝ E] {Ω : Set E} {w : E → ℝ} (hc : ContinuousOn w Ω)
    (hw : IsIHSub Ω w) {z : E} {r M : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ Ω)
    (hM : ∀ Z ∈ closedBall z r, w Z - w z ≤ M) :
    ∀ Z ∈ closedBall z r, w Z - w z ≤ M / r * ‖Z - z‖ := by
  have hM0 : 0 ≤ M := by simpa using hM z (mem_closedBall_self hr.le)
  have key : ∀ L, M / r < L → ∀ Z ∈ closedBall z r, w Z - w z ≤ L * ‖Z - z‖ := by
    intro L hL
    have hLM : 0 < L - M / r := by linarith
    have hL0 : 0 < L := lt_of_le_of_lt (div_nonneg hM0 hr.le) hL
    set γ := min ((L - M / r) / (2 * r)) (L / (4 * r)) with hγ
    have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
    have hγ1 : γ * r < L - M / r := by
      have : γ ≤ (L - M / r) / (2 * r) := min_le_left _ _
      have h2 : (L - M / r) / (2 * r) * r = (L - M / r) / 2 := by field_simp
      nlinarith
    have hγ2 : 2 * γ * r < L := by
      have : γ ≤ L / (4 * r) := min_le_right _ _
      have h2 : L / (4 * r) * r = L / 4 := by field_simp
      nlinarith
    -- the difference with the cone
    set g : E → ℝ := fun Y => w Y - w z - coneFun z L γ Y with hg
    have hgle : ∀ Y ∈ closedBall z r, g Y ≤ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨Y₀, hY₀, hgY₀⟩ := hcon
      have hcont : ContinuousOn g (closedBall z r) := by
        have h1 : ContinuousOn w (closedBall z r) := hc.mono hball
        have h2 : Continuous (coneFun z L γ) := by unfold coneFun; fun_prop
        exact (h1.sub continuousOn_const).sub h2.continuousOn
      obtain ⟨Z₁, hZ₁, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
        ⟨z, mem_closedBall_self hr.le⟩ hcont
      have hgZ₁ : 0 < g Z₁ := lt_of_lt_of_le hgY₀ (hmax hY₀)
      have hZ₁z : Z₁ ≠ z := by
        rintro rfl
        simp [g, coneFun] at hgZ₁
      have hZ₁in : Z₁ ∈ ball z r := by
        rw [mem_ball, dist_eq_norm]
        rcases (mem_closedBall.mp hZ₁).lt_or_eq with h | h
        · rwa [dist_eq_norm] at h
        · exfalso
          rw [dist_eq_norm] at h
          have h1 := hM Z₁ hZ₁
          have h2 : g Z₁ = w Z₁ - w z - (L * r - γ * r ^ 2) := by simp [g, coneFun, h]
          have h3 : M < L * r - γ * r ^ 2 := by
            have : M / r * r = M := by field_simp
            nlinarith
          linarith
      have hloc : ∀ᶠ Y in 𝓝 Z₁, w Y - (w z + coneFun z L γ Y) ≤
          w Z₁ - (w z + coneFun z L γ Z₁) := by
        filter_upwards [isOpen_ball.mem_nhds hZ₁in] with Y hY
        have := hmax (ball_subset_closedBall hY)
        simp only [g, Set.mem_setOf_eq] at this
        linarith
      have hφ : ContDiffAt ℝ 2 (fun Y => w z + coneFun z L γ Y) Z₁ :=
        contDiffAt_const.add (coneFun_contDiffAt hZ₁z L γ)
      have hineq := hw.of_localMax (hball hZ₁) hφ hloc
      have hfd : fderiv ℝ (fun Y => w z + coneFun z L γ Y) = fderiv ℝ (coneFun z L γ) := by
        funext Y; exact fderiv_const_add _
      have hgr : gradient (fun Y => w z + coneFun z L γ Y) Z₁ = gradient (coneFun z L γ) Z₁ := by
        simp only [gradient, hfd]
      rw [hgr, hfd, coneFun_infLap hZ₁z] at hineq
      have hρ : ‖Z₁ - z‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hZ₁
      have hpos : 0 < L - 2 * γ * ‖Z₁ - z‖ := by nlinarith
      have : 0 < 2 * γ * (L - 2 * γ * ‖Z₁ - z‖) ^ 2 := by positivity
      linarith
    intro Z hZ
    have h1 := hgle Z hZ
    simp only [g, coneFun] at h1
    have : 0 ≤ γ * ‖Z - z‖ ^ 2 := by positivity
    linarith
  intro Z hZ
  rcases eq_or_lt_of_le (norm_nonneg (Z - z)) with h0 | hpos
  · have : Z = z := by rw [eq_comm, norm_eq_zero, sub_eq_zero] at h0; exact h0
    subst this; simp
  · have h : (w Z - w z) / ‖Z - z‖ ≤ M / r := by
      refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
      rw [div_le_iff₀ hpos]
      exact key L hL Z hZ
    rwa [div_le_iff₀ hpos] at h

/-- Two-sided comparison with cones: increments from the center of a closed ball inside `Ω`
grow at most linearly, with the slope `M / r` given by a bound `M` on the oscillation. -/
theorem IsIH.abs_sub_le_of_osc [FiniteDimensional ℝ E] {Ω : Set E} {w : E → ℝ} (hw : IsIH Ω w)
    {z : E} {r M : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ Ω)
    (hM : ∀ Z ∈ closedBall z r, |w Z - w z| ≤ M) :
    ∀ Z ∈ closedBall z r, |w Z - w z| ≤ M / r * ‖Z - z‖ := by
  intro Z hZ
  have h1 := cone_upper hw.1 hw.2.1 hr hball (fun Y hY => (abs_le.mp (hM Y hY)).2) Z hZ
  have hc' : ContinuousOn (fun y => -w y) Ω := hw.1.neg
  have h2 := cone_upper hc' hw.2.2 hr hball
    (fun Y hY => by have := (abs_le.mp (hM Y hY)).1; linarith) Z hZ
  rw [abs_le]
  constructor <;> linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A uniform local Lipschitz bound on a convex set is a global one there. -/
theorem lipschitz_of_local_on_convex [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)
    {f : E → ℝ} {ρ C : ℝ} (hρ : 0 < ρ)
    (hloc : ∀ Z ∈ K, ∀ W ∈ K, ‖W - Z‖ ≤ ρ → |f W - f Z| ≤ C * ‖W - Z‖) :
    ∀ Z ∈ K, ∀ W ∈ K, |f W - f Z| ≤ C * ‖W - Z‖ := by
  intro Z hZ W hW
  set n : ℕ := ⌈‖W - Z‖ / ρ⌉₊ + 1 with hn
  have hnpos : (0:ℝ) < n := by positivity
  have hn1 : ‖W - Z‖ / ρ ≤ n := by
    have := Nat.le_ceil (‖W - Z‖ / ρ)
    have : (⌈‖W - Z‖ / ρ⌉₊ : ℝ) ≤ n := by simp [hn]
    linarith
  set p : ℕ → E := fun k => Z + ((k : ℝ) / n) • (W - Z) with hp
  have hpK : ∀ k ≤ n, p k ∈ K := by
    intro k hk
    have h0 : (0:ℝ) ≤ (k : ℝ) / n := by positivity
    have h1 : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnpos]; exact_mod_cast hk
    have : p k = (1 - (k : ℝ) / n) • Z + ((k : ℝ) / n) • W := by
      simp only [p, smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact hK hZ hW (by linarith) h0 (by ring)
  have hstep : ∀ k, p (k + 1) - p k = (1 / (n : ℝ)) • (W - Z) := by
    intro k
    simp only [p, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    field_simp
    ring
  have hnorm : ∀ k, ‖p (k + 1) - p k‖ = ‖W - Z‖ / n := by
    intro k
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hsmall : ‖W - Z‖ / n ≤ ρ := by
    rw [div_le_iff₀ hnpos]
    rw [div_le_iff₀ hρ] at hn1
    linarith
  have hp0 : p 0 = Z := by simp [p]
  have hpn : p n = W := by
    simp only [p]
    rw [div_self hnpos.ne', one_smul]; abel
  have htel : f W - f Z = ∑ k ∈ Finset.range n, (f (p (k + 1)) - f (p k)) := by
    rw [Finset.sum_range_sub (fun k => f (p k)), hpn, hp0]
  rw [htel]
  calc |∑ k ∈ Finset.range n, (f (p (k + 1)) - f (p k))|
      ≤ ∑ k ∈ Finset.range n, |f (p (k + 1)) - f (p k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, C * (‖W - Z‖ / n) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        have := hloc (p k) (hpK k hk'.le) (p (k + 1)) (hpK (k + 1) hk') (by rw [hnorm]; exact hsmall)
        rwa [hnorm] at this
    _ = C * ‖W - Z‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Lemma 2.2 in the form used in §3: an infinity-harmonic function on the unit ball bounded by
`M` is `32 M`-Lipschitz on the closed ball of radius `7/8`. -/
theorem IsIH.lipschitz_seven_eighths [FiniteDimensional ℝ E] {w : E → ℝ}
    (hw : IsIH (ball (0:E) 1) w) {M : ℝ} (hM : ∀ Z ∈ ball (0:E) 1, |w Z| ≤ M) :
    ∀ Z ∈ closedBall (0:E) (7 / 8), ∀ W ∈ closedBall (0:E) (7 / 8),
      |w Z - w W| ≤ 32 * M * ‖Z - W‖ := by
  have hsub : ∀ Z ∈ closedBall (0:E) (7 / 8), closedBall Z (1 / 16) ⊆ ball (0:E) 1 := by
    intro Z hZ Y hY
    rw [mem_closedBall, dist_zero_right] at hZ
    rw [mem_closedBall] at hY
    rw [mem_ball, dist_zero_right]
    calc ‖Y‖ = ‖(Y - Z) + Z‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y - Z‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ 1 / 16 + 7 / 8 := by rw [← dist_eq_norm]; linarith
      _ < 1 := by norm_num
  have hloc : ∀ Z ∈ closedBall (0:E) (7 / 8), ∀ W ∈ closedBall (0:E) (7 / 8),
      ‖W - Z‖ ≤ 1 / 16 → |w W - w Z| ≤ 32 * M * ‖W - Z‖ := by
    intro Z hZ W hW hWZ
    have hosc : ∀ Y ∈ closedBall Z (1 / 16), |w Y - w Z| ≤ 2 * M := by
      intro Y hY
      have h1 := hM Y (hsub Z hZ hY)
      have h2 := hM Z (hsub Z hZ (mem_closedBall_self (by norm_num)))
      calc |w Y - w Z| ≤ |w Y| + |w Z| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    have := hw.abs_sub_le_of_osc (by norm_num) (hsub Z hZ) hosc W
      (by rw [mem_closedBall, dist_eq_norm]; exact hWZ)
    calc |w W - w Z| ≤ 2 * M / (1 / 16) * ‖W - Z‖ := this
      _ = 32 * M * ‖W - Z‖ := by ring
  intro Z hZ W hW
  have := lipschitz_of_local_on_convex (convex_closedBall (0:E) (7 / 8)) (by norm_num : (0:ℝ) < 1 / 16)
    hloc W hW Z hZ
  exact this

end Submission.Obl.iharm_lift_cone_blowup
