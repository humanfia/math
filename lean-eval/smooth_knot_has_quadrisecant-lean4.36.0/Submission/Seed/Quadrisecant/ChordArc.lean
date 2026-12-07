import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic

/-!
# Uniform chord–arc bounds and C¹ stability of embeddings (node A1)

For a family `H : ℝ → ℝ → Space` with exactly the regularity of child A
(`∀ s, Differentiable ℝ (H · s)`, `∂ₜH` jointly continuous, and for `s ∈ [0,1]` each slice
`2π`-periodic, injective on `[0, 2π)` and regular):

* `exists_uniform_chordArc`: there is `κ > 0` with `κ ≤ ‖∂ₜH t s‖` and
  `κ * |d| ≤ ‖H (a + d) s - H a s‖` for all `|d| ≤ π`, uniformly in `s ∈ [0,1]`
  (compactness applied to the averaged derivative `avgDeriv`, which is continuous up to `d = 0`);
* `injOn_regular_of_deriv_close`: a periodic `g` whose derivative is `η`-close to that of a curve
  with chord–arc constant `κ > η` is injective on `[0, 2π)` and regular (no `C⁰` closeness needed);
* `exists_stability`: hence one `ε > 0` works for every slice (A1);
* `isSmoothKnot_of_deriv_close`: an analytic periodic `g` that is `ε`-close in derivative to a
  slice is an `IsSmoothKnot`.
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped ContDiff

namespace Submission.Seed.Quadrisecant

/-- A derivative of a periodic function is periodic. -/
theorem deriv_periodic_of_periodic {f : ℝ → Space} {c : ℝ} (hper : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro t
  have h2 : (fun s => f (s + c)) = f := funext fun s => hper s
  have : deriv (fun s => f (s + c)) t = deriv f (t + c) := deriv_comp_add_const ..
  rw [h2] at this
  exact this.symm

/-- Periodic + injective on one period: parameters at distance in `(0, 2π)` have distinct
images. -/
theorem apply_ne_of_periodic_injOn {f : ℝ → Space} (hper : Function.Periodic f period)
    (hinj : Set.InjOn f (Set.Ico 0 period)) {s t : ℝ} (h1 : s < t) (h2 : t < s + period) :
    f s ≠ f t := by
  intro hst
  have hrep : ∀ x : ℝ, f (toIcoMod period_pos 0 x) = f x := fun x => by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _
  have hs := toIcoMod_mem_Ico period_pos 0 s
  have ht := toIcoMod_mem_Ico period_pos 0 t
  rw [zero_add] at hs ht
  have heq := hinj hs ht (by rw [hrep, hrep, hst])
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod period_pos).1 heq
  rw [zsmul_eq_mul] at hn
  have hT := period_pos
  rcases lt_or_ge n 1 with hn1 | hn1
  · have : n ≤ 0 := by omega
    have : (n : ℝ) ≤ 0 := by exact_mod_cast this
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith

/-- Average of the `t`-derivative of a family over the parameter segment `[a, a + d]`. -/
noncomputable def avgDeriv (H : ℝ → ℝ → Space) (a d s : ℝ) : Space :=
  ∫ θ in (0 : ℝ)..1, deriv (fun t => H t s) (a + θ * d)

section Family

variable {H : ℝ → ℝ → Space}

theorem sub_eq_smul_avgDeriv (hd : ∀ s : ℝ, Differentiable ℝ (fun t => H t s))
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1)) (a d s : ℝ) :
    H (a + d) s - H a s = d • avgDeriv H a d s := by
  unfold avgDeriv
  have hcont : Continuous fun θ : ℝ => deriv (fun t => H t s) (a + θ * d) :=
    hdH.comp ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const)
  rw [← intervalIntegral.integral_smul]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun θ => H (a + θ * d) s)
    (f' := fun θ => d • deriv (fun t => H t s) (a + θ * d)) ?_
    ((hcont.const_smul d).intervalIntegrable 0 1)
  · rw [key]; simp
  · intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => a + θ * d) d θ := by
      simpa using ((hasDerivAt_id θ).mul_const d).const_add a
    exact ((hd s) (a + θ * d)).hasDerivAt.scomp θ h1

theorem continuous_avgDeriv
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1)) :
    Continuous (fun x : ℝ × ℝ × ℝ => avgDeriv H x.1 x.2.1 x.2.2) := by
  unfold avgDeriv
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hdH.comp (((continuous_fst.comp continuous_fst).add
      (continuous_snd.mul ((continuous_fst.comp continuous_snd).comp continuous_fst))).prodMk
    ((continuous_snd.comp continuous_snd).comp continuous_fst))

theorem avgDeriv_zero (a s : ℝ) : avgDeriv H a 0 s = deriv (fun t => H t s) a := by
  simp [avgDeriv]

/-- **Uniform chord–arc bound** for a compact `C¹` family of regular periodic embeddings. -/
theorem exists_uniform_chordArc (hd : ∀ s : ℝ, Differentiable ℝ (fun t => H t s))
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1))
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => H t s) period ∧
      Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ t, κ ≤ ‖deriv (fun t => H t s) t‖) ∧
      ∀ a d : ℝ, |d| ≤ period / 2 → κ * |d| ≤ ‖H (a + d) s - H a s‖ := by
  have hT := period_pos
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 period ×ˢ (Set.Icc 0 (period / 2) ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(0, 0, 0), ⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, by positivity⟩, le_rfl,
    zero_le_one⟩⟩
  have hQ : Continuous fun x : ℝ × ℝ × ℝ => ‖avgDeriv H x.1 x.2.1 x.2.2‖ :=
    (continuous_avgDeriv hdH).norm
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hKne hQ.continuousOn
  have hpos : ∀ x ∈ K, 0 < ‖avgDeriv H x.1 x.2.1 x.2.2‖ := by
    rintro ⟨a, d, s⟩ ⟨ha, hd', hs'⟩
    simp only at ha hd' hs' ⊢
    obtain ⟨hper, hinj, hreg⟩ := hs s hs'
    rw [norm_pos_iff]
    rcases eq_or_lt_of_le hd'.1 with h0 | h0
    · rw [← h0, avgDeriv_zero]; exact hreg a
    · intro hzero
      have := sub_eq_smul_avgDeriv hd hdH a d s
      rw [hzero, smul_zero, sub_eq_zero] at this
      exact apply_ne_of_periodic_injOn hper hinj (s := a) (t := a + d) (by linarith)
        (by linarith [hd'.2]) this.symm
  refine ⟨‖avgDeriv H x₀.1 x₀.2.1 x₀.2.2‖, hpos x₀ hx₀K, fun s hs' => ?_⟩
  obtain ⟨hper, -, -⟩ := hs s hs'
  have hmin : ∀ x ∈ K, ‖avgDeriv H x₀.1 x₀.2.1 x₀.2.2‖ ≤ ‖avgDeriv H x.1 x.2.1 x.2.2‖ :=
    fun x hx => hx₀ hx
  have hrep : ∀ x : ℝ, H (toIcoMod period_pos 0 x) s = H x s := fun x => by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _
  have hmem : ∀ x : ℝ, toIcoMod period_pos 0 x ∈ Set.Icc 0 period := fun x => by
    have := toIcoMod_mem_Ico period_pos 0 x
    rw [zero_add] at this
    exact Set.Ico_subset_Icc_self this
  -- the chord bound for `0 ≤ d ≤ π`
  have hchord : ∀ a d : ℝ, 0 ≤ d → d ≤ period / 2 →
      ‖avgDeriv H x₀.1 x₀.2.1 x₀.2.2‖ * d ≤ ‖H (a + d) s - H a s‖ := by
    intro a d hd0 hd1
    set a' := toIcoMod period_pos 0 a with ha'
    have hshift : H (a + d) s - H a s = H (a' + d) s - H a' s := by
      have e1 : a' = a - toIcoDiv period_pos 0 a • period := (self_sub_toIcoDiv_zsmul ..).symm
      rw [e1, sub_add_eq_add_sub, hper.sub_zsmul_eq, hper.sub_zsmul_eq]
    rw [hshift, sub_eq_smul_avgDeriv hd hdH, norm_smul, Real.norm_of_nonneg hd0, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin (a', d, s) ⟨hmem a, ⟨hd0, hd1⟩, hs'⟩) hd0
  constructor
  · intro t
    have hdp := deriv_periodic_of_periodic hper
    have : deriv (fun t => H t s) (toIcoMod period_pos 0 t) = deriv (fun t => H t s) t := by
      rw [← self_sub_toIcoDiv_zsmul]; exact hdp.sub_zsmul_eq _
    rw [← this, ← avgDeriv_zero]
    exact hmin (toIcoMod period_pos 0 t, 0, s) ⟨hmem t, ⟨le_rfl, by positivity⟩, hs'⟩
  · intro a d hd
    rcases le_total 0 d with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact hchord a d h0 hd
    · rw [abs_of_nonpos h0] at hd ⊢
      have := hchord (a + d) (-d) (by linarith) hd
      rw [add_neg_cancel_right, norm_sub_rev] at this
      exact this

end Family

/-- **C¹ stability of an embedding**: a periodic curve whose derivative is `η`-close to that of a
curve with chord–arc constant `κ > η` is injective on one period and regular. -/
theorem injOn_regular_of_deriv_close {f g : ℝ → Space}
    (hgper : Function.Periodic g period) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {κ η : ℝ} (hderiv : ∀ t, κ ≤ ‖deriv f t‖)
    (hchord : ∀ a d : ℝ, |d| ≤ period / 2 → κ * |d| ≤ ‖f (a + d) - f a‖)
    (hclose : ∀ t, ‖deriv g t - deriv f t‖ ≤ η) (hη : η < κ) :
    Set.InjOn g (Set.Ico 0 period) ∧ ∀ t, deriv g t ≠ 0 := by
  have hT := period_pos
  constructor
  · intro s hs t ht hst
    by_contra hne
    -- a representative `d'` of `t - s` with `0 < |d'| ≤ π`
    obtain ⟨d', hd'0, hd'1, hgd'⟩ : ∃ d' : ℝ, d' ≠ 0 ∧ |d'| ≤ period / 2 ∧ g (s + d') = g s := by
      have hs' := hs; have ht' := ht
      simp only [Set.mem_Ico] at hs' ht'
      by_cases h1 : |t - s| ≤ period / 2
      · refine ⟨t - s, sub_ne_zero.mpr (Ne.symm hne), h1, ?_⟩
        rw [add_sub_cancel, hst]
      · rw [not_le, lt_abs] at h1
        rcases h1 with h1 | h1
        · refine ⟨t - s - period, by linarith, ?_, ?_⟩
          · rw [abs_le]; constructor <;> linarith
          · have : s + (t - s - period) = t - period := by ring
            rw [this, ← hgper (t - period), sub_add_cancel, hst]
        · refine ⟨t - s + period, by linarith, ?_, ?_⟩
          · rw [abs_le]; constructor <;> linarith
          · have : s + (t - s + period) = t + period := by ring
            rw [this, hgper t, hst]
    have he : Differentiable ℝ (fun x => g x - f x) := hg.sub hf
    have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv (fun x => g x - f x) x‖ ≤ η := by
      intro x _
      rw [deriv_fun_sub (hg x) (hf x)]
      exact hclose x
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => he x) hbound
      (Set.mem_univ s) (Set.mem_univ (s + d'))
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hmv
    have hfeq : f (s + d') - f s = -((g (s + d') - f (s + d')) - (g s - f s)) := by
      rw [hgd']; abel
    have hc := hchord s d' hd'1
    rw [hfeq, norm_neg] at hc
    have hpos : 0 < |d'| := abs_pos.mpr hd'0
    nlinarith
  · intro t h0
    have h1 := hclose t
    rw [h0, zero_sub, norm_neg] at h1
    linarith [hderiv t]

/-- **A1 (stability)**: for a family as in child A there is a single `ε > 0` such that every
periodic `g` whose derivative is `ε`-close to that of some slice `s ∈ [0,1]` is an embedding on one
period and regular. -/
theorem exists_stability {H : ℝ → ℝ → Space}
    (hd : ∀ s : ℝ, Differentiable ℝ (fun t => H t s))
    (hdH : Continuous (fun p : ℝ × ℝ => deriv (fun t => H t p.2) p.1))
    (hs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => H t s) period ∧
      Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ g : ℝ → Space,
      Function.Periodic g period → Differentiable ℝ g →
      (∀ t, ‖deriv g t - deriv (fun t => H t s) t‖ ≤ ε) →
      Set.InjOn g (Set.Ico 0 period) ∧ ∀ t, deriv g t ≠ 0 := by
  obtain ⟨κ, hκ, hall⟩ := exists_uniform_chordArc hd hdH hs
  refine ⟨κ / 2, by positivity, fun s hs' g hgper hg hclose => ?_⟩
  obtain ⟨hderiv, hchord⟩ := hall s hs'
  exact injOn_regular_of_deriv_close hgper (hd s) hg hderiv
    (fun a d h => by simpa using hchord a d h) hclose (by linarith)

/-- An analytic periodic curve `ε`-close in derivative to a slice of a stable family is a smooth
knot (`ε` from `exists_stability`). -/
theorem isSmoothKnot_of_deriv_close {g : ℝ → Space} (hω : ContDiff ℝ ω g)
    (hper : Function.Periodic g period)
    (hstab : Set.InjOn g (Set.Ico 0 period) ∧ ∀ t, deriv g t ≠ 0) : IsSmoothKnot g where
  smooth := hω
  periodic := hper
  injective_on_period := hstab.1
  regular := hstab.2

end Submission.Seed.Quadrisecant
