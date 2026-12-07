import Submission.Port.RealIrreducible
import Mathlib
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# A loop of nonzero winding number meets every rotation of itself

For a loop `ℓ` in `ℂ*` (closed on `[0, 1]`) with a continuous logarithm that changes over the
loop, and any `ρ` of modulus one, some point of `ℓ` is `ρ` times another point of `ℓ`.

Winding numbers about points off the loop are computed from continuous logarithms (lifting
through `exp` on the simply connected plane `ℝ × ℝ`); they are constant along paths avoiding
the loop. The outward ray from `ρ` times a point of maximal modulus reaches the region of
winding zero; the inward segment from `ρ` times a point of minimal modulus reaches `0`,
where the winding is the change of the logarithm. If the rotated loop missed the loop, it
would join these two points.

Applied to `exp (2πi η / q)`, a curve with `η 1 = η 0 + q` meets a translate of itself by an
integer congruent to `1` modulo `q`; this forces lifted periodic accesses at the parabolic
point to have full-return period one.
-/

open Set Filter Topology Complex

namespace Submission.Obl.root_characteristic_loop_common_access

private lemma eq_of_continuous_exp_eq_one {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → ℂ} (hf : Continuous f) (h1 : ∀ x, exp (f x) = 1)
    (x y : X) : f x = f y := by
  have hs : range f ⊆ exp ⁻¹' {1} := by
    rintro _ ⟨t, rfl⟩
    exact h1 t
  exact (Set.countable_singleton (1 : ℂ)).preimage_cexp.isTotallyDisconnected
    (range f) hs (isPreconnected_range hf) (mem_range_self x) (mem_range_self y)

private lemma exists_log_plane {D : ℝ × ℝ → ℂ} (hD : Continuous D) (hne : ∀ u, D u ≠ 0) :
    ∃ G : ℝ × ℝ → ℂ, Continuous G ∧ ∀ u, exp (G u) = D u := by
  let F : C(ℝ × ℝ, ℂ) := ⟨D, hD⟩
  obtain ⟨G, hG, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0, 0)) (e₀ := log (D (0, 0))) (exp_log (hne (0, 0))) hne
  exact ⟨G, G.continuous, fun u => congrFun hG.2 u⟩

private lemma exists_log_line {d : ℝ → ℂ} (hd : Continuous d) (hne : ∀ t, d t ≠ 0) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t, exp (g t) = d t := by
  obtain ⟨G, hG, hGe⟩ := exists_log_plane (D := fun u : ℝ × ℝ => d u.2) (by fun_prop)
    (fun u => hne u.2)
  exact ⟨fun t => G (0, t), by fun_prop, fun t => hGe (0, t)⟩

private lemma log_change_eq {g₁ g₂ d : ℝ → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (he₁ : ∀ t, exp (g₁ t) = d t) (he₂ : ∀ t, exp (g₂ t) = d t) (hd : ∀ t, d t ≠ 0)
    (a b : ℝ) : g₁ b - g₁ a = g₂ b - g₂ a := by
  have h := eq_of_continuous_exp_eq_one (f := fun t => g₁ t - g₂ t) (h₁.sub h₂) (fun t => by
    rw [exp_sub, he₁, he₂, div_self (hd t)]) a b
  linear_combination -h

private lemma winding_eq_along_path {ℓ π : ℝ → ℂ} (hℓ : Continuous ℓ) (hπ : Continuous π)
    (h10 : ℓ 1 = ℓ 0) (havoid : ∀ u t, ℓ t ≠ π u)
    {g₀ g₁ : ℝ → ℂ} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (he₀ : ∀ t, exp (g₀ t) = ℓ t - π 0) (he₁ : ∀ t, exp (g₁ t) = ℓ t - π 1) :
    g₀ 1 - g₀ 0 = g₁ 1 - g₁ 0 := by
  obtain ⟨G, hG, hGe⟩ := exists_log_plane (D := fun u : ℝ × ℝ => ℓ u.2 - π u.1)
    (by fun_prop) (fun u => sub_ne_zero.mpr (havoid u.1 u.2))
  have hQ := eq_of_continuous_exp_eq_one
    (f := fun u : ℝ => G (u, 1) - G (u, 0)) (by fun_prop) (fun u => by
      rw [exp_sub, hGe, hGe]
      simp only [h10]
      exact div_self (sub_ne_zero.mpr (havoid u 0))) 0 1
  have h0 := log_change_eq hg₀ (show Continuous fun t : ℝ => G (0, t) by fun_prop) he₀
    (fun t => hGe (0, t)) (fun t => sub_ne_zero.mpr (havoid 0 t)) 0 1
  have h1 := log_change_eq hg₁ (show Continuous fun t : ℝ => G (1, t) by fun_prop) he₁
    (fun t => hGe (1, t)) (fun t => sub_ne_zero.mpr (havoid 1 t)) 0 1
  rw [h0, h1]
  exact hQ

/-- A periodic loop in `ℂ*` whose logarithm changes over a period meets each of its
rotations. -/
theorem loop_meets_rotation {ℓ lg : ℝ → ℂ} (hlg : Continuous lg)
    (hexp : ∀ t, exp (lg t) = ℓ t) (h10 : ℓ 1 = ℓ 0) (hcpt : IsCompact (range ℓ))
    (hwind : lg 1 ≠ lg 0) {ρ : ℂ} (hρ : ‖ρ‖ = 1) : ∃ s t : ℝ, ℓ s = ρ * ℓ t := by
  by_contra hcon
  push Not at hcon
  have hℓfun : ℓ = fun t => exp (lg t) := funext fun t => (hexp t).symm
  have hℓ : Continuous ℓ := by rw [hℓfun]; fun_prop
  have hℓ0 : ∀ t, ℓ t ≠ 0 := fun t => (hexp t) ▸ exp_ne_zero _
  obtain ⟨_, ⟨tM, rfl⟩, hmax⟩ := hcpt.exists_isMaxOn (range_nonempty ℓ)
    continuous_norm.continuousOn
  obtain ⟨_, ⟨tm, rfl⟩, hmin⟩ := hcpt.exists_isMinOn (range_nonempty ℓ)
    continuous_norm.continuousOn
  have hM : ∀ t, ‖ℓ t‖ ≤ ‖ℓ tM‖ := fun t => hmax (mem_range_self t)
  have hm : ∀ t, ‖ℓ tm‖ ≤ ‖ℓ t‖ := fun t => hmin (mem_range_self t)
  have hM0 : 0 < ‖ℓ tM‖ := norm_pos_iff.mpr (hℓ0 tM)
  have hm0 : 0 < ‖ℓ tm‖ := norm_pos_iff.mpr (hℓ0 tm)
  -- winding change at a point `p` off the loop, via any continuous logarithm
  have hlog : ∀ p : ℂ, (∀ t, ℓ t ≠ p) →
      ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t, exp (g t) = ℓ t - p := fun p hp =>
    exists_log_line (by fun_prop) (fun t => sub_ne_zero.mpr (hp t))
  -- the outward path from the rotated point of maximal modulus
  let π₁ : ℝ → ℂ := fun u => ((1 + |u| : ℝ) : ℂ) * (ρ * ℓ tM)
  have hπ₁ : ∀ u t, ℓ t ≠ π₁ u := by
    intro u t he
    have hn : ‖ℓ t‖ = (1 + |u|) * ‖ℓ tM‖ := by
      rw [he]
      simp only [π₁, norm_mul, hρ, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
    have hu : u = 0 := by
      have := hM t
      have h2 : |u| * ‖ℓ tM‖ ≤ 0 := by nlinarith
      have h3 : |u| ≤ 0 := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos h4 hM0]
      exact abs_nonpos_iff.mp h3
    subst hu
    apply hcon t tM
    simpa [π₁] using he
  -- the inward path from the rotated point of minimal modulus to the origin
  let π₂ : ℝ → ℂ := fun u => ((max 0 (1 - |u|) : ℝ) : ℂ) * (ρ * ℓ tm)
  have hπ₂ : ∀ u t, ℓ t ≠ π₂ u := by
    intro u t he
    have hn : ‖ℓ t‖ = max 0 (1 - |u|) * ‖ℓ tm‖ := by
      rw [he]
      simp only [π₂, norm_mul, hρ, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_left _ _)]
    have hle := hm t
    rcases le_total (1 - |u|) 0 with h0 | h0
    · rw [max_eq_left h0, zero_mul] at hn
      exact hℓ0 t (norm_eq_zero.mp hn)
    · rw [max_eq_right h0] at hn
      have hu : u = 0 := by
        have h3 : |u| ≤ 0 := by
          by_contra h4
          push Not at h4
          nlinarith [mul_pos h4 hm0]
        exact abs_nonpos_iff.mp h3
      subst hu
      apply hcon t tm
      simpa [π₂] using he
  -- the rotated loop from the maximal to the minimal point
  let π₃ : ℝ → ℂ := fun u => ρ * ℓ (tM + u * (tm - tM))
  have hπ₃ : ∀ u t, ℓ t ≠ π₃ u := fun u t => hcon t _
  -- explicit logarithms at the far point and at the origin
  set p := π₁ 1 with hpdef
  have hpn : ‖p‖ = 2 * ‖ℓ tM‖ := by
    simp only [hpdef, π₁, norm_mul, hρ, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpn
    linarith
  have hslit : ∀ t, 1 - ℓ t / p ∈ slitPlane := by
    intro t
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 : ‖ℓ t / p‖ ≤ 1 / 2 := by
      rw [norm_div, hpn, div_le_iff₀ (by positivity)]
      linarith [hM t]
    have h2 := Complex.re_le_norm (ℓ t / p)
    simp only [sub_re, one_re]
    linarith
  let gF : ℝ → ℂ := fun t => log (-p) + log (1 - ℓ t / p)
  have hgF : Continuous gF := by
    refine continuous_const.add (continuous_iff_continuousAt.mpr fun t => ?_)
    exact ContinuousAt.comp (g := log) (f := fun t : ℝ => 1 - ℓ t / p)
      (continuousAt_clog (hslit t)) (by fun_prop)
  have hgFe : ∀ t, exp (gF t) = ℓ t - π₁ 1 := by
    intro t
    simp only [gF]
    rw [exp_add, exp_log (neg_ne_zero.mpr hp0), exp_log (slitPlane_ne_zero (hslit t))]
    field_simp
    ring
  have hgF1 : gF 1 - gF 0 = 0 := by
    simp only [gF, h10]
    ring
  have hπ₁0 : π₁ 0 = ρ * ℓ tM := by simp [π₁]
  have hπ₂0 : π₂ 0 = ρ * ℓ tm := by simp [π₂]
  have hπ₂1 : π₂ 1 = 0 := by simp [π₂]
  have hπ₃0 : π₃ 0 = ρ * ℓ tM := by simp [π₃]
  have hπ₃1 : π₃ 1 = ρ * ℓ tm := by simp [π₃]
  obtain ⟨gM, hgM, hgMe⟩ := hlog (ρ * ℓ tM) (fun t => hπ₁0 ▸ hπ₁ 0 t)
  obtain ⟨gm, hgm, hgme⟩ := hlog (ρ * ℓ tm) (fun t => hπ₂0 ▸ hπ₂ 0 t)
  have hg0e : ∀ t, exp (lg t) = ℓ t - π₂ 1 := by
    intro t
    rw [hπ₂1, sub_zero, hexp]
  have e1 := winding_eq_along_path hℓ (by fun_prop : Continuous π₁) h10 hπ₁ hgM hgF
    (fun t => by rw [hπ₁0]; exact hgMe t) hgFe
  have e2 := winding_eq_along_path hℓ (by fun_prop : Continuous π₂) h10 hπ₂ hgm hlg
    (fun t => by rw [hπ₂0]; exact hgme t) hg0e
  have e3 := winding_eq_along_path hℓ (by fun_prop : Continuous π₃) h10 hπ₃ hgM hgm
    (fun t => by rw [hπ₃0]; exact hgMe t) (fun t => by rw [hπ₃1]; exact hgme t)
  apply hwind
  have : lg 1 - lg 0 = 0 := by rw [← e2, ← e3, e1, hgF1]
  linear_combination this

/-- A curve advancing by `q` over one unit of time meets a translate of itself by an integer
congruent to `1` modulo `q`, within that unit of time. -/
theorem curve_meets_translate {η : ℝ → ℂ} (hη : Continuous η) {q : ℕ} (hq : 0 < q)
    (h1 : η 1 = η 0 + q) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, η s = η t + 1 + k * q := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let ηc : ℝ → ℂ := fun t => η (projIcc 0 1 zero_le_one t)
  have hηc : Continuous ηc := hη.comp (continuous_subtype_val.comp continuous_projIcc)
  let lg : ℝ → ℂ := fun t => 2 * ↑Real.pi * I * ηc t / q
  let ℓ : ℝ → ℂ := fun t => exp (lg t)
  have hc0 : ηc 0 = η 0 := by simp [ηc]
  have hc1 : ηc 1 = η 1 := by simp [ηc]
  have h10 : ℓ 1 = ℓ 0 := by
    simp only [ℓ, lg, hc0, hc1, h1]
    rw [show 2 * ↑Real.pi * I * (η 0 + ↑q) / ↑q = 2 * ↑Real.pi * I * η 0 / ↑q + 2 * ↑Real.pi * I by
      field_simp, exp_add, exp_two_pi_mul_I, mul_one]
  have hcpt : IsCompact (range ℓ) := by
    have : range ℓ = (fun t : Icc (0 : ℝ) 1 => exp (2 * ↑Real.pi * I * η t / q)) '' univ := by
      ext w
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨projIcc 0 1 zero_le_one t, trivial, rfl⟩
      · rintro ⟨t, -, rfl⟩
        refine ⟨t, ?_⟩
        simp [ℓ, lg, ηc, projIcc_val]
    rw [this]
    exact isCompact_univ.image (by fun_prop)
  have hwind : lg 1 ≠ lg 0 := by
    simp only [lg, hc0, hc1, h1]
    intro h
    have h2 : (2 * ↑Real.pi * I : ℂ) = 0 := by
      calc (2 * ↑Real.pi * I : ℂ)
          = 2 * ↑Real.pi * I * (η 0 + ↑q) / ↑q - 2 * ↑Real.pi * I * η 0 / ↑q := by
            field_simp
            ring
        _ = 0 := by rw [h, sub_self]
    simp [Real.pi_ne_zero, I_ne_zero] at h2
  obtain ⟨s, t, hst⟩ := loop_meets_rotation (ℓ := ℓ) (lg := lg) (by fun_prop)
    (fun t => rfl) h10 hcpt hwind (ρ := exp (2 * ↑Real.pi * I / q))
    (by rw [norm_exp]; simp)
  simp only [ℓ, ← exp_add] at hst
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hst
  refine ⟨projIcc 0 1 zero_le_one s, (projIcc 0 1 zero_le_one s).2,
    projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, k, ?_⟩
  simp only [lg, ηc] at hk
  have := congrArg (fun x => x * (q : ℂ)) hk
  field_simp at this
  linear_combination this

end Submission.Obl.root_characteristic_loop_common_access
