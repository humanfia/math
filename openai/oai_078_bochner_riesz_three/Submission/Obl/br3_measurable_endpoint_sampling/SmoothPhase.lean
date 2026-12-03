import Mathlib
import LeanPool.NavierStokesAndEuler.NavierStokes.ReferencePath

/-!
# The smooth radial phase

For a jointly smooth field `ζ`, the radial primitive
`radialPhase ζ c x v = ∫ t in 0..1, ⟪ζ (t • v) (x - c • (t • v)), v⟫`
is jointly smooth in `(c, x, v)`.  Whenever `φ` has gradient `ζ v (x - c • v)` at every `v`, the
radial primitive equals `φ v - φ 0`, so it has the same gradient, and the two phases give
oscillatory integrals of equal norm.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Submission.Obl.br3_measurable_endpoint_sampling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial primitive of `v ↦ ζ v (x - c • v)` based at `v = 0`. -/
noncomputable def radialPhase (ζ : E → E → E) (c : ℝ) (x v : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (ζ (t • v) (x - c • (t • v))) v

/-- Joint smoothness of the radial primitive: differentiation under the integral over the
compact interval `[0, 1]`, by lean-pool's `NavierStokes.ReferencePath.compact_integral_smooth`. -/
theorem contDiff_radialPhase [FiniteDimensional ℝ E] {ζ : E → E → E}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) :
    ContDiff ℝ ∞ (Function.uncurry fun c => Function.uncurry (radialPhase ζ c)) := by
  let F : ℝ × E × E → ℝ → ℝ := fun p t =>
    inner ℝ (ζ (t • p.2.2) (p.2.1 - p.1 • (t • p.2.2))) p.2.2
  have hF : ContDiff ℝ ∞ (fun z : (ℝ × E × E) × ℝ => F z.1 z.2) := by
    have h1 : ContDiff ℝ ∞ (fun z : (ℝ × E × E) × ℝ => z.2 • z.1.2.2) :=
      contDiff_snd.smul contDiff_fst.snd.snd
    have h2 : ContDiff ℝ ∞ (fun z : (ℝ × E × E) × ℝ => z.1.2.1 - z.1.1 • (z.2 • z.1.2.2)) :=
      contDiff_fst.snd.fst.sub (contDiff_fst.fst.smul h1)
    have h3 : ContDiff ℝ ∞ (fun z : (ℝ × E × E) × ℝ =>
        ζ (z.2 • z.1.2.2) (z.1.2.1 - z.1.1 • (z.2 • z.1.2.2))) :=
      hζ.comp (h1.prodMk h2)
    exact h3.inner ℝ contDiff_fst.snd.snd
  have heq : (Function.uncurry fun c => Function.uncurry (radialPhase ζ c)) =
      fun p => ∫ t in (0 : ℝ)..1, F p t := by
    funext p
    rfl
  rw [heq, ← contDiffOn_univ]
  exact NavierStokes.ReferencePath.compact_integral_smooth isOpen_univ
    (fun p _ t _ => hF.contDiffAt)

/-- Fundamental theorem of calculus along rays: a potential of a continuous gradient field is
recovered from its radial primitive. -/
theorem integral_inner_ray_eq_sub [CompleteSpace E] {φ : E → ℝ} {g : E → E}
    (hφ : ∀ v, HasGradientAt φ (g v) v) (hg : Continuous g) (v : E) :
    ∫ t in (0 : ℝ)..1, inner ℝ (g (t • v)) v = φ v - φ 0 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (s • v)) (inner ℝ (g (t • v)) v) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have h2 := (hasGradientAt_iff_hasFDerivAt.mp (hφ (t • v))).comp_hasDerivAt t h1
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2
  have hi : IntervalIntegrable (fun t : ℝ => inner ℝ (g (t • v)) v) volume 0 1 :=
    ((hg.comp (continuous_id.smul continuous_const)).inner continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

/-- On a gradient field, the radial primitive is the potential normalized at the origin. -/
theorem radialPhase_eq_sub [CompleteSpace E] {ζ : E → E → E}
    (hζ : Continuous (Function.uncurry ζ)) {φ : E → ℝ} {c : ℝ} {x : E}
    (hφ : ∀ v, HasGradientAt φ (ζ v (x - c • v)) v) (v : E) :
    radialPhase ζ c x v = φ v - φ 0 :=
  integral_inner_ray_eq_sub (g := fun w => ζ w (x - c • w)) hφ
    (hζ.comp (continuous_id.prodMk (continuous_const.sub (continuous_const.smul continuous_id))))
    v

/-- The radial primitive keeps the gradient of any potential of the field. -/
theorem hasGradientAt_radialPhase [CompleteSpace E] {ζ : E → E → E}
    (hζ : Continuous (Function.uncurry ζ)) {φ : E → ℝ} {c : ℝ} {x : E}
    (hφ : ∀ v, HasGradientAt φ (ζ v (x - c • v)) v) (v : E) :
    HasGradientAt (radialPhase ζ c x) (ζ v (x - c • v)) v := by
  have h : radialPhase ζ c x = fun w => φ w - φ 0 := funext (radialPhase_eq_sub hζ hφ)
  rw [h]
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_iff_hasFDerivAt.mp (hφ v)).sub_const (φ 0))

/-- The smooth phase of the obligation: jointly smooth, with the prescribed gradient for
`c ∈ [0, 1]`, and equal there to the given phase normalized at the origin. -/
theorem exists_smooth_phase [FiniteDimensional ℝ E] (ζ : E → E → E) (Φ : ℝ → E → E → ℝ)
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (hΦ : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) :
    ∃ Φ' : ℝ → E → E → ℝ,
      ContDiff ℝ ∞ (Function.uncurry fun c => Function.uncurry (Φ' c)) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ' c x) (ζ v (x - c • v)) v) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, Φ' c x v = Φ c x v - Φ c x 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨radialPhase ζ, contDiff_radialPhase hζ, ?_, ?_⟩
  · intro c hc x v
    exact hasGradientAt_radialPhase hζ.continuous (hΦ c hc x) v
  · intro c hc x v
    exact radialPhase_eq_sub hζ.continuous (hΦ c hc x) v

/-- Subtracting a constant from a real phase leaves the norm of the oscillatory integral
unchanged. -/
theorem norm_integral_exp_phase_sub_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (lam : ℝ) (φ : α → ℝ) (a : ℝ) (ψ f : α → ℂ) :
    ‖∫ v, Complex.exp (Complex.I * ((lam * (φ v - a) : ℝ) : ℂ)) * ψ v * f v ∂μ‖ =
      ‖∫ v, Complex.exp (Complex.I * ((lam * φ v : ℝ) : ℂ)) * ψ v * f v ∂μ‖ := by
  have h : ∀ v, Complex.exp (Complex.I * ((lam * (φ v - a) : ℝ) : ℂ)) * ψ v * f v =
      Complex.exp (Complex.I * ((-(lam * a) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((lam * φ v : ℝ) : ℂ)) * ψ v * f v) := by
    intro v
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

end Submission.Obl.br3_measurable_endpoint_sampling
