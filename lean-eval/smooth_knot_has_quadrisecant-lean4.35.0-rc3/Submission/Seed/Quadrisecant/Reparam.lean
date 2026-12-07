import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.C1Family

/-!
# Linear homotopy of orientation-preserving circle reparametrizations, C¹ version (B2g)

Adapted from our team's August 2026 attempt (`lean-eval-result/smooth_knot_has_quadrisecant`,
`Submission/Reparametrization.lean`, Lean v4.32: `PositiveCircleReparam`,
`circleReparamHomotopy`, `contDiff_circleReparamHomotopy(_slice)`,
`circleReparamHomotopy_add_period`, `hasDerivAt_circleReparamHomotopy`,
`circleReparamHomotopy_deriv_pos`, `strictMono_circleReparamHomotopy`,
`IsSmoothKnot.reparamHomotopy`) to the pins (Lean v4.35.0-rc3, Mathlib 5e0c4e5). Changes: the
regularity is weakened from `ContDiff ℝ ⊤` / `IsSmoothKnot` to `C¹` periodic embeddings (what B2
needs), the `surjective` field and the inverse-lift structure are dropped (unused here), the
injectivity proof goes through `qsec_tube_periodic_parameter_equality` instead of the August
`knotCircleMap`, and `reparam_family` (joint continuity of the family and of `∂ₜ`) is new.

For `φ` a C¹ lift with `φ (t + 2π) = φ t + 2π` and `φ' > 0`, the maps
`t ↦ (1 - s) φ t + s t`, `s ∈ [0,1]`, are again such lifts; composing a C¹ periodic embedding
`g` with them gives a C¹ isotopy (child-A regularity) from `g ∘ φ` (`s = 0`) to `g` (`s = 1`).
Use: B2g phase/reparametrization normalisation to `standardCircle t` exactly.
-/

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Seed.Quadrisecant

/-- A C¹ orientation-preserving degree-one lift of a diffeomorphism of the parameter circle. -/
structure PositiveCircleReparam (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  add_period : ∀ t : ℝ, φ (t + period) = φ t + period
  deriv_pos : ∀ t : ℝ, 0 < deriv φ t

/-- Linear interpolation from a positive circle reparametrization (`s = 0`) to the identity
lift (`s = 1`). -/
noncomputable def circleReparamHomotopy (φ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 - s) * φ t + s * t

/-- The reparametrization homotopy is jointly C¹. -/
theorem contDiff_circleReparamHomotopy {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => circleReparamHomotopy φ p.1 p.2) :=
  ((contDiff_const.sub contDiff_snd).mul (hφ.smooth.comp contDiff_fst)).add
    (contDiff_snd.mul contDiff_fst)

/-- Every time slice of the reparametrization homotopy is C¹. -/
theorem contDiff_circleReparamHomotopy_slice {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ)
    (s : ℝ) : ContDiff ℝ 1 (fun t : ℝ => circleReparamHomotopy φ t s) :=
  (contDiff_circleReparamHomotopy hφ).comp (contDiff_id.prodMk contDiff_const)

/-- Every interpolation lift has degree one. -/
theorem circleReparamHomotopy_add_period {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ)
    (s t : ℝ) :
    circleReparamHomotopy φ (t + period) s = circleReparamHomotopy φ t s + period := by
  simp only [circleReparamHomotopy, hφ.add_period]
  ring

/-- Derivative of the linear reparametrization homotopy. -/
theorem hasDerivAt_circleReparamHomotopy {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ)
    (s t : ℝ) :
    HasDerivAt (fun u : ℝ => circleReparamHomotopy φ u s) ((1 - s) * deriv φ t + s) t := by
  have hdiff : DifferentiableAt ℝ φ t := hφ.smooth.differentiable one_ne_zero t
  have h := (hdiff.hasDerivAt.const_mul (1 - s)).add ((hasDerivAt_id t).const_mul s)
  simp only [mul_one] at h
  exact h

/-- Convex interpolation with the identity keeps a positive derivative. -/
theorem circleReparamHomotopy_deriv_pos {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (1 - s) * deriv φ t + s := by
  rcases hs.1.eq_or_lt with hs_zero | hs_pos
  · subst s
    simpa using hφ.deriv_pos t
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (hφ.deriv_pos t).le)
      hs_pos

/-- Every unit-time interpolation lift is strictly increasing. -/
theorem strictMono_circleReparamHomotopy {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    StrictMono (fun t : ℝ => circleReparamHomotopy φ t s) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_circleReparamHomotopy hφ s t).deriv]
  exact circleReparamHomotopy_deriv_pos hφ hs t

/-- Chain rule for a C¹ curve reparametrized by an interpolation lift. -/
theorem deriv_comp_circleReparamHomotopy {g : ℝ → Space} (hg : ContDiff ℝ 1 g)
    {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ) (s t : ℝ) :
    deriv (fun u : ℝ => g (circleReparamHomotopy φ u s)) t =
      ((1 - s) * deriv φ t + s) • deriv g (circleReparamHomotopy φ t s) := by
  have hgd : DifferentiableAt ℝ g (circleReparamHomotopy φ t s) :=
    hg.differentiable one_ne_zero _
  exact (hgd.hasDerivAt.scomp t (hasDerivAt_circleReparamHomotopy hφ s t)).deriv

/-- Reparametrizing a C¹ periodic regular embedding by any unit-time interpolation lift keeps
all slice conditions of child A (adapted from the August `IsSmoothKnot.reparamHomotopy`). -/
theorem reparam_slice {g : ℝ → Space} (hg : ContDiff ℝ 1 g) (hper : Function.Periodic g period)
    (hinj : Set.InjOn g (Set.Ico (0 : ℝ) period)) (hreg : ∀ t : ℝ, deriv g t ≠ 0)
    {φ : ℝ → ℝ} (hφ : PositiveCircleReparam φ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun t : ℝ => g (circleReparamHomotopy φ t s)) ∧
      Function.Periodic (fun t : ℝ => g (circleReparamHomotopy φ t s)) period ∧
      Set.InjOn (fun t : ℝ => g (circleReparamHomotopy φ t s)) (Set.Ico (0 : ℝ) period) ∧
      ∀ t : ℝ, deriv (fun u : ℝ => g (circleReparamHomotopy φ u s)) t ≠ 0 := by
  have hT : (0 : ℝ) < period := by unfold period; positivity
  set F : ℝ → ℝ := fun x => circleReparamHomotopy φ x s with hFdef
  have hmono : StrictMono F := strictMono_circleReparamHomotopy hφ hs
  have hFper : ∀ x : ℝ, F (x + period) = F x + period :=
    fun x => circleReparamHomotopy_add_period hφ s x
  refine ⟨hg.comp (contDiff_circleReparamHomotopy_slice hφ s), ?_, ?_, ?_⟩
  · intro t
    change g (F (t + period)) = g (F t)
    rw [hFper, hper]
  · intro t ht u hu htu
    change g (F t) = g (F u) at htu
    obtain ⟨k, hk⟩ := (qsec_tube_periodic_parameter_equality Space period g hT hper hinj
      (F t) (F u)).mp htu
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) period, F 0 ≤ F x ∧ F x < F 0 + period := by
      intro x hx
      refine ⟨hmono.monotone hx.1, ?_⟩
      have := hmono hx.2
      rwa [show (period : ℝ) = 0 + period by ring, hFper 0] at this
    obtain ⟨ht1, ht2⟩ := hbound t ht
    obtain ⟨hu1, hu2⟩ := hbound u hu
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ) * period| < 1 * period := by
        rw [← hk, one_mul, abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hT] at hlt
      have hk1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt hT.le
      have hk1' : |k| < 1 := by exact_mod_cast hk1
      have := abs_lt.mp hk1'
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hmono.injective hk
  · intro t
    rw [deriv_comp_circleReparamHomotopy hg hφ s t]
    exact smul_ne_zero (circleReparamHomotopy_deriv_pos hφ hs t).ne' (hreg _)

/-- The reparametrization family of a C¹ curve is jointly continuous, every slice is C¹, and
its time derivative is jointly continuous (the regularity part of child A's hypotheses). -/
theorem reparam_family {g : ℝ → Space} (hg : ContDiff ℝ 1 g) {φ : ℝ → ℝ}
    (hφ : PositiveCircleReparam φ) :
    Continuous (fun p : ℝ × ℝ => g (circleReparamHomotopy φ p.1 p.2)) ∧
      (∀ s : ℝ, ContDiff ℝ 1 (fun t : ℝ => g (circleReparamHomotopy φ t s))) ∧
      Continuous (fun p : ℝ × ℝ =>
        deriv (fun u : ℝ => g (circleReparamHomotopy φ u p.2)) p.1) ∧
      (∀ t : ℝ, g (circleReparamHomotopy φ t 0) = g (φ t)) ∧
      (∀ t : ℝ, g (circleReparamHomotopy φ t 1) = g t) := by
  have hc : Continuous (fun p : ℝ × ℝ => circleReparamHomotopy φ p.1 p.2) :=
    (contDiff_circleReparamHomotopy hφ).continuous
  refine ⟨hg.continuous.comp hc, fun s => hg.comp (contDiff_circleReparamHomotopy_slice hφ s),
    ?_, fun t => by simp [circleReparamHomotopy], fun t => by simp [circleReparamHomotopy]⟩
  have heq : (fun p : ℝ × ℝ => deriv (fun u : ℝ => g (circleReparamHomotopy φ u p.2)) p.1) =
      fun p : ℝ × ℝ => ((1 - p.2) * deriv φ p.1 + p.2) •
        deriv g (circleReparamHomotopy φ p.1 p.2) := by
    funext p
    exact deriv_comp_circleReparamHomotopy hg hφ p.2 p.1
  rw [heq]
  have hφ' : Continuous (deriv φ) := hφ.smooth.continuous_deriv le_rfl
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  exact (((continuous_const.sub continuous_snd).mul (hφ'.comp continuous_fst)).add
    continuous_snd).smul (hg'.comp hc)

end Submission.Seed.Quadrisecant
