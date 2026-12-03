import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary
import Submission.Obl.br3_restricted_root_packet_bounds.IntegralDerivatives
import LeanPool.NavierStokesAndEuler.Euler.CompactParameterIntegral

/-!
# The tangent kernel of the normal-strip operator

For two velocities `v, w` whose separation is within `2 s` of the tangent line `ℝ u₀`, the
`T^*T` kernel of the strip operator along one tangent output line,
`∫ ψ(t) e^{i s⁻² (Φ(x₀ + s t u₀, v) - Φ(x₀ + s t u₀, w))} dt`, is bounded by
`C (1 + (⟪v - w, u₀⟫ / s)²)⁻¹`, uniformly over the globally definite phase class.

Proof: the fundamental theorem of calculus in velocity writes the phase difference as
`∫₀¹ ⟪v - w, ζ(w_τ, x - c w_τ)⟫ dτ`; its tangent derivative is an average of the definite
quadratic forms applied to the velocity difference, so it is at least `a₀ |D| - 2 s A 0`, and all
higher tangent derivatives are bounded by `A k ‖v - w‖`. After normalization the accepted
non-stationary phase lemma of o043 (`GramDecay.NonStationary`) applies with two integrations by
parts. Derivatives of the parameter integral are handled by the accepted o043 lemmas
`norm_iteratedFDeriv_intervalIntegral_le` and `norm_iteratedFDeriv_comp_affine_le` and by
`EulerCompactParameterIntegral.integral_contDiff` of the pinned lean-pool.
-/

namespace Submission.Obl.br3_continuous_normal_strip_l2

open MeasureTheory Set
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fundamental theorem of calculus in the velocity variable: a phase difference is the
integral of the gradient field `ζ` along the segment. -/
theorem phase_sub_eq_integral (ζ : E → E → E) (hζ : Continuous (Function.uncurry ζ))
    (Φ : E → E → ℝ) (c : ℝ) (hgrad : ∀ x v, HasGradientAt (Φ x) (ζ v (x - c • v)) v)
    (x v w y : E) (β : ℝ) (hy : y = β • (v - w)) :
    β * (Φ x v - Φ x w) =
      ∫ τ in (0:ℝ)..1, inner ℝ y (ζ (w + τ • (v - w)) (x - c • (w + τ • (v - w)))) := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Φ x (w + τ • (v - w)))
      (inner ℝ (ζ (w + τ • (v - w)) (x - c • (w + τ • (v - w)))) (v - w)) τ := by
    intro τ
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hgrad x (w + τ • (v - w)))
    have h2 : HasDerivAt (fun τ : ℝ => w + τ • (v - w)) (v - w) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (v - w)).const_add w
    have h3 := h1.comp_hasDerivAt τ h2
    simp only [InnerProductSpace.toDual_apply_apply] at h3
    exact h3
  have hcont : Continuous (fun τ : ℝ =>
      inner ℝ (ζ (w + τ • (v - w)) (x - c • (w + τ • (v - w)))) (v - w)) := by
    have h : Continuous (fun τ : ℝ => ζ (w + τ • (v - w)) (x - c • (w + τ • (v - w)))) :=
      hζ.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.sub (continuous_const.smul
          (continuous_const.add (continuous_id.smul continuous_const)))))
    exact h.inner continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun τ _ => hd τ) (hcont.intervalIntegrable 0 1)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hi
  rw [← hi, ← intervalIntegral.integral_const_mul]
  congr 1
  ext τ
  rw [hy, real_inner_smul_left, real_inner_comm]

/-- The partial spatial derivative of a jointly smooth field is jointly smooth. -/
theorem contDiff_spatialDeriv (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ)) :
    ContDiff ℝ ∞ (Function.uncurry (fun v => fderiv ℝ (ζ v))) := by
  have haux : ContDiff ℝ ∞ (fun q : (E × E) × E => ζ q.1.1 q.2) :=
    hζ.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact haux.fderiv contDiff_snd (by simp)

/-- The tangent phase integrand: `t` is the scaled tangent coordinate, `τ` the segment
parameter in velocity. -/
noncomputable def integrand (ζ : E → E → E) (c s : ℝ) (x₀ u₀ v w y : E) (t τ : ℝ) : ℝ :=
  inner ℝ y (ζ (w + τ • (v - w)) ((x₀ + (s * t) • u₀) - c • (w + τ • (v - w))))

/-- Its derivative in `t`. -/
noncomputable def slope (ζ : E → E → E) (c s : ℝ) (x₀ u₀ v w y : E) (τ t : ℝ) : ℝ :=
  inner ℝ y (fderiv ℝ (ζ (w + τ • (v - w))) ((x₀ + (s * t) • u₀) - c • (w + τ • (v - w)))
    (s • u₀))

theorem arg_eq (c s t τ : ℝ) (x₀ u₀ v w : E) :
    (x₀ + (s * t) • u₀) - c • (w + τ • (v - w)) =
      (x₀ - c • (w + τ • (v - w))) + t • (s • u₀) := by
  rw [smul_smul, mul_comm t s]; abel

theorem hasDerivAt_integrand (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (c s : ℝ) (x₀ u₀ v w y : E) (τ t : ℝ) :
    HasDerivAt (fun t => integrand ζ c s x₀ u₀ v w y t τ) (slope ζ c s x₀ u₀ v w y τ t) t := by
  set w' := w + τ • (v - w)
  set p := x₀ - c • (w + τ • (v - w))
  have hs : ContDiff ℝ ∞ (ζ w') := hζ.comp (contDiff_const.prodMk contDiff_id)
  have h1 : HasDerivAt (fun t : ℝ => p + t • (s • u₀)) (s • u₀) t := by
    simpa using ((hasDerivAt_id t).smul_const (s • u₀)).const_add p
  have h2 := ((hs.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
  have h3 := (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt t h2
  simp only [innerSL_apply_apply] at h3
  have he : (fun t => integrand ζ c s x₀ u₀ v w y t τ) =
      (fun t => inner ℝ y (ζ w' (p + t • (s • u₀)))) := by
    funext t; simp only [integrand, arg_eq, w', p]
  rw [he]
  have he' : slope ζ c s x₀ u₀ v w y τ t = inner ℝ y (fderiv ℝ (ζ w') (p + t • (s • u₀)) (s • u₀)) := by
    simp only [slope, arg_eq, w', p]
  rw [he']
  exact h3

theorem continuous_integrand (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (c s : ℝ) (x₀ u₀ v w y : E) :
    Continuous (fun q : ℝ × ℝ => integrand ζ c s x₀ u₀ v w y q.1 q.2) := by
  unfold integrand
  have h : Continuous (fun q : ℝ × ℝ => ζ (w + q.2 • (v - w))
      ((x₀ + (s * q.1) • u₀) - c • (w + q.2 • (v - w)))) :=
    hζ.continuous.comp ((continuous_const.add (continuous_snd.smul continuous_const)).prodMk
      ((continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_const)).sub
        (continuous_const.smul (continuous_const.add (continuous_snd.smul continuous_const)))))
  exact continuous_const.inner h

theorem contDiff_slope (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (c s : ℝ) (x₀ u₀ v w y : E) :
    ContDiff ℝ ∞ (Function.uncurry (slope ζ c s x₀ u₀ v w y)) := by
  have hZ := contDiff_spatialDeriv ζ hζ
  have hq : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((w + q.1 • (v - w)),
      ((x₀ + (s * q.2) • u₀) - c • (w + q.1 • (v - w))))) := by
    apply ContDiff.prodMk
    · exact contDiff_const.add (contDiff_fst.smul contDiff_const)
    · exact (contDiff_const.add ((contDiff_const.mul contDiff_snd).smul contDiff_const)).sub
        (contDiff_const.smul (contDiff_const.add (contDiff_fst.smul contDiff_const)))
  have h := ((innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E (s • u₀))).contDiff.comp
    (hZ.comp hq)
  convert h using 1
  funext q
  rfl

/-- Uniform bounds on all derivatives of the slope in `t`. -/
theorem norm_iteratedFDeriv_slope_le (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x₀ u₀ v w y : E) (hu₀ : ‖u₀‖ = 1)
    (n : ℕ) (τ t : ℝ) :
    ‖iteratedFDeriv ℝ n (slope ζ c s x₀ u₀ v w y τ) t‖ ≤ ‖y‖ * s * A n := by
  set Z := Function.uncurry fun v => fderiv ℝ (ζ v)
  have hZ : ContDiff ℝ ∞ Z := contDiff_spatialDeriv ζ hζ
  set Q : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E (s • u₀))
  have hQ : ‖Q‖ ≤ ‖y‖ * s := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ hs0 fun L => ?_
    simp only [ContinuousLinearMap.apply_apply]
    calc ‖L (s • u₀)‖ ≤ ‖L‖ * ‖s • u₀‖ := L.le_opNorm _
      _ = s * ‖L‖ := by rw [norm_smul, hu₀, Real.norm_eq_abs, abs_of_nonneg hs0]; ring
  have hM : ContDiff ℝ ∞ (Q ∘ Z) := Q.contDiff.comp hZ
  have hMB (k : ℕ) (q : E × E) : ‖iteratedFDeriv ℝ k (Q ∘ Z) q‖ ≤ ‖y‖ * s * A k := by
    calc ‖iteratedFDeriv ℝ k (Q ∘ Z) q‖ ≤ ‖Q‖ * ‖iteratedFDeriv ℝ k Z q‖ :=
          Q.norm_iteratedFDeriv_comp_left hZ.contDiffAt (by simp)
      _ ≤ (‖y‖ * s) * A k :=
          mul_le_mul hQ (hA k q) (norm_nonneg _) (by positivity)
  set L : ℝ →L[ℝ] E × E := ContinuousLinearMap.toSpanSingleton ℝ ((0 : E), s • u₀)
  have hL : ‖L‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, Prod.norm_def, norm_zero, norm_smul, hu₀,
      Real.norm_eq_abs, abs_of_nonneg hs0]
    simp [hs1, hs0]
  have hf : slope ζ c s x₀ u₀ v w y τ =
      fun t => (Q ∘ Z) ((w + τ • (v - w), x₀ - c • (w + τ • (v - w))) + L t) := by
    funext t
    simp only [slope, Function.comp_apply, Q, L, Z, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.toSpanSingleton_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
      add_zero, Function.uncurry_apply_pair, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]
    rw [arg_eq]
  rw [hf]
  exact Submission.Obl.br3_restricted_root_packet_bounds.norm_iteratedFDeriv_comp_affine_le
    (Q ∘ Z) hM L hL _ (fun k => ‖y‖ * s * A k) hMB n t


/-- The tangent phase, as an integral over the velocity segment. -/
noncomputable def tphase (ζ : E → E → E) (c s : ℝ) (x₀ u₀ v w y : E) (t : ℝ) : ℝ :=
  ∫ τ in (0:ℝ)..1, integrand ζ c s x₀ u₀ v w y t τ

theorem hasDerivAt_tphase (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x₀ u₀ v w y : E) (hu₀ : ‖u₀‖ = 1) (t : ℝ) :
    HasDerivAt (tphase ζ c s x₀ u₀ v w y)
      (∫ τ in (0:ℝ)..1, slope ζ c s x₀ u₀ v w y τ t) t := by
  have hb : ∀ τ t, ‖slope ζ c s x₀ u₀ v w y τ t‖ ≤ ‖y‖ * s * A 0 := by
    intro τ t
    have := norm_iteratedFDeriv_slope_le ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀ 0 τ t
    rwa [norm_iteratedFDeriv_zero] at this
  have hcs : Continuous (Function.uncurry (slope ζ c s x₀ u₀ v w y)) :=
    (contDiff_slope ζ hζ c s x₀ u₀ v w y).continuous
  have hci := continuous_integrand ζ hζ c s x₀ u₀ v w y
  have hci' : ∀ t' : ℝ, Continuous (fun τ => integrand ζ c s x₀ u₀ v w y t' τ) := fun t' =>
    hci.comp (continuous_const.prodMk continuous_id)
  have hcs' : Continuous (fun τ => slope ζ c s x₀ u₀ v w y τ t) :=
    hcs.comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := 0) (b := 1) (F := fun t τ => integrand ζ c s x₀ u₀ v w y t τ)
    (F' := fun t τ => slope ζ c s x₀ u₀ v w y τ t) (x₀ := t) (s := univ)
    (bound := fun _ => ‖y‖ * s * A 0)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t' => (hci' t').aestronglyMeasurable)
    ((hci' t).intervalIntegrable 0 1)
    hcs'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ _ t' _ => hb τ t')
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ t' _ => hasDerivAt_integrand ζ hζ c s x₀ u₀ v w y τ t')
  exact h.2

theorem deriv_tphase (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x₀ u₀ v w y : E) (hu₀ : ‖u₀‖ = 1) :
    deriv (tphase ζ c s x₀ u₀ v w y) =
      fun t => ∫ τ in (0:ℝ)..1, slope ζ c s x₀ u₀ v w y τ t :=
  funext fun t => (hasDerivAt_tphase ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀ t).deriv

theorem contDiff_tphase (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x₀ u₀ v w y : E) (hu₀ : ‖u₀‖ = 1) :
    ContDiff ℝ ∞ (tphase ζ c s x₀ u₀ v w y) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_tphase ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀ t).differentiableAt,
    ?_⟩
  rw [deriv_tphase ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀]
  exact EulerCompactParameterIntegral.integral_contDiff 0 1 zero_le_one
    (fun p : ℝ × ℝ => slope ζ c s x₀ u₀ v w y p.2 p.1)
    ((contDiff_slope ζ hζ c s x₀ u₀ v w y).comp (contDiff_snd.prodMk contDiff_fst))

theorem norm_iteratedFDeriv_tphase_le (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x₀ u₀ v w y : E) (hu₀ : ‖u₀‖ = 1) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ (n + 1) (tphase ζ c s x₀ u₀ v w y) t‖ ≤ ‖y‖ * s * A n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, deriv_tphase ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀]
  exact Submission.Obl.br3_restricted_root_packet_bounds.norm_iteratedFDeriv_intervalIntegral_le
    (slope ζ c s x₀ u₀ v w y) (contDiff_slope ζ hζ c s x₀ u₀ v w y) (fun k => ‖y‖ * s * A k)
    (fun k t' τ _ => norm_iteratedFDeriv_slope_le ζ hζ A hA c s hs0 hs1 x₀ u₀ v w y hu₀ k τ t') n t

/-- The tangent phase is the normalized phase difference. -/
theorem tphase_eq (ζ : E → E → E) (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    (Φ : E → E → ℝ) (c : ℝ) (hgrad : ∀ x v, HasGradientAt (Φ x) (ζ v (x - c • v)) v)
    (s : ℝ) (x₀ u₀ v w : E) (β : ℝ) (t : ℝ) :
    tphase ζ c s x₀ u₀ v w (β • (v - w)) t =
      β * (Φ (x₀ + (s * t) • u₀) v - Φ (x₀ + (s * t) • u₀) w) := by
  rw [phase_sub_eq_integral ζ hζ.continuous Φ c hgrad (x₀ + (s * t) • u₀) v w (β • (v - w)) β rfl]
  rfl

/-- The signed slope of the normalized phase is at least one. -/
theorem one_le_slope (ζ : E → E → E) (A : ℕ → ℝ)
    (hA : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k)
    (σ a₀ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdef : ∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u)
    (c s : ℝ) (hs0 : 0 < s) (x₀ u₀ v w : E) (hu₀ : ‖u₀‖ = 1)
    (hN : ‖(v - w) - (inner ℝ (v - w) u₀) • u₀‖ ≤ 2 * s)
    (hD : 4 * s * A 0 ≤ a₀ * |inner ℝ (v - w) u₀|) (hpos : 0 < a₀ * |inner ℝ (v - w) u₀|)
    (δ : ℝ) (hδ : δ * inner ℝ (v - w) u₀ = |inner ℝ (v - w) u₀|) (hδ1 : |δ| = 1)
    (τ t : ℝ) :
    1 ≤ slope ζ c s x₀ u₀ v w
      ((σ * δ / (s * (a₀ * |inner ℝ (v - w) u₀| / 2))) • (v - w)) τ t := by
  set D := inner ℝ (v - w) u₀ with hDdef
  set N := (v - w) - D • u₀ with hNdef
  set M := fderiv ℝ (ζ (w + τ • (v - w))) ((x₀ + (s * t) • u₀) - c • (w + τ • (v - w)))
  have hM : ‖M‖ ≤ A 0 := by
    have := hA 0 (w + τ • (v - w), (x₀ + (s * t) • u₀) - c • (w + τ • (v - w)))
    rwa [norm_iteratedFDeriv_zero] at this
  have hq : a₀ ≤ σ * inner ℝ (M u₀) u₀ := by
    have := hdef (w + τ • (v - w)) ((x₀ + (s * t) • u₀) - c • (w + τ • (v - w))) u₀
    rwa [hu₀, one_pow, mul_one] at this
  have hvw : v - w = D • u₀ + N := by rw [hNdef]; abel
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hcross : |σ * δ * inner ℝ N (M u₀)| ≤ 2 * s * A 0 := by
    rw [abs_mul, abs_mul, hσ1, hδ1, one_mul, one_mul]
    calc |inner ℝ N (M u₀)| ≤ ‖N‖ * ‖M u₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * s) * A 0 := by
        apply mul_le_mul hN _ (norm_nonneg _) (by positivity)
        calc ‖M u₀‖ ≤ ‖M‖ * ‖u₀‖ := M.le_opNorm u₀
          _ = ‖M‖ := by rw [hu₀, mul_one]
          _ ≤ A 0 := hM
  have hmain : a₀ * |D| / 2 ≤ σ * δ * inner ℝ (v - w) (M u₀) := by
    rw [hvw, inner_add_left, real_inner_smul_left, real_inner_comm (M u₀) u₀]
    have h1 : σ * δ * (D * inner ℝ (M u₀) u₀ + inner ℝ N (M u₀)) =
        (δ * D) * (σ * inner ℝ (M u₀) u₀) + σ * δ * inner ℝ N (M u₀) := by ring
    rw [h1, hδ]
    have h2 : |D| * a₀ ≤ |D| * (σ * inner ℝ (M u₀) u₀) :=
      mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    have h3 := neg_abs_le (σ * δ * inner ℝ N (M u₀))
    nlinarith
  have hslope : slope ζ c s x₀ u₀ v w
      ((σ * δ / (s * (a₀ * |D| / 2))) • (v - w)) τ t =
      (σ * δ * inner ℝ (v - w) (M u₀)) / (a₀ * |D| / 2) := by
    simp only [slope]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
    rfl
  rw [hslope, le_div_iff₀ (by positivity), one_mul]
  exact hmain


set_option maxHeartbeats 1000000 in
open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.NonStationary in
/-- **Kernel estimate.** For a fixed smooth compactly supported tangent window `ψ`, the
`T^*T` kernel of the strip operator on one tangent line decays like `(1 + (D/s)^2)⁻¹` in the
tangent separation `D` of the two velocities, uniformly over the phase class. -/
theorem kernel_bound (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (a₀ : ℝ) (A : ℕ → ℝ) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : E → E → E) (Φ : E → E → ℝ) (c : ℝ),
      (σ = 1 ∨ σ = -1) → ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) →
      (∀ (k : ℕ) (q : E × E),
        ‖iteratedFDeriv ℝ k (Function.uncurry fun v => fderiv ℝ (ζ v)) q‖ ≤ A k) →
      (∀ x v, HasGradientAt (Φ x) (ζ v (x - c • v)) v) →
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ (x₀ u₀ v w : E), ‖u₀‖ = 1 →
      ‖(v - w) - (inner ℝ (v - w) u₀) • u₀‖ ≤ 2 * s →
      ‖∫ t : ℝ, (ψ t : ℂ) *
          Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v : ℝ) : ℂ)) *
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w : ℝ) : ℂ)))‖
        ≤ C / (1 + (inner ℝ (v - w) u₀ / s) ^ 2) := by
  set a : ℝ → ℂ := fun t => (ψ t : ℂ) with ha_def
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hψ
  have hac : HasCompactSupport a := hψc.comp_left Complex.ofReal_zero
  have hB : ∀ k : ℕ, ∃ b : ℝ, ∀ z, ‖iteratedFDeriv ℝ k a z‖ ≤ b := fun k =>
    (ha.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hac.iteratedFDeriv k)
  choose B hB using hB
  set K : ℕ → ℝ := fun k => 4 * A (k - 1) / a₀ with hK_def
  obtain ⟨Cns, hCns0, hCns⟩ := norm_integral_phaseExp_mul_le (E := ℝ) volume K B 2
  set Vψ := volume.real (tsupport a) with hVψ
  set Iψ := ∫ t, ‖a t‖ with hIψ
  set A0 := max (A 0) 0 with hA0_def
  set L := 2 + 4 * A0 / a₀ with hL_def
  have hI : 0 ≤ Iψ := integral_nonneg fun t => norm_nonneg _
  have hV : 0 ≤ Vψ := measureReal_nonneg
  have hA0' : 0 ≤ A0 := le_max_right _ _
  have hL2 : 2 ≤ L := by
    have : 0 ≤ 4 * A0 / a₀ := by positivity
    linarith
  have hX : 0 ≤ 8 * Cns * Vψ / a₀ ^ 2 := by positivity
  refine ⟨Iψ * (1 + L ^ 2) + 8 * Cns * Vψ / a₀ ^ 2 + 1, by positivity, ?_⟩
  intro σ ζ Φ c hσ hζ hdef hA hgrad s hs hs1 x₀ u₀ v w hu₀ hN
  set D := inner ℝ (v - w) u₀ with hD_def
  set C := Iψ * (1 + L ^ 2) + 8 * Cns * Vψ / a₀ ^ 2 + 1 with hC_def
  have hAn : ∀ n, 0 ≤ A n := fun n => (norm_nonneg _).trans (hA n (0, 0))
  have hA0 : A 0 ≤ A0 := le_max_left _ _
  have hden : 0 < 1 + (D / s) ^ 2 := by positivity
  by_cases hsmall : |D| < L * s
  · -- the trivial bound
    have hnorm : ∀ t : ℝ, ‖(ψ t : ℂ) *
          Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v : ℝ) : ℂ)) *
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w : ℝ) : ℂ)))‖ =
        ‖a t‖ := by
      intro t
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm Complex.I, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    calc _ ≤ ∫ t : ℝ, ‖(ψ t : ℂ) *
          Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v : ℝ) : ℂ)) *
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w : ℝ) : ℂ)))‖ :=
          norm_integral_le_integral_norm _
      _ = Iψ := by rw [hIψ]; congr 1; funext t; exact hnorm t
      _ ≤ Iψ * (1 + L ^ 2) / (1 + (D / s) ^ 2) := by
          rw [le_div_iff₀ hden]
          apply mul_le_mul_of_nonneg_left _ hI
          have h1 : |D / s| < L := by
            rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]; exact hsmall
          have h2 : (D / s) ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
          linarith
      _ ≤ C / (1 + (D / s) ^ 2) := by
          apply div_le_div_of_nonneg_right _ hden.le
          linarith
  · -- non-stationary phase
    push Not at hsmall
    have hLs : 0 < L * s := by positivity
    have hDpos : 0 < |D| := lt_of_lt_of_le hLs hsmall
    have h2s : 2 * s ≤ |D| := le_trans (by nlinarith) hsmall
    have h4A : 4 * s * A 0 ≤ a₀ * |D| := by
      have : 4 * s * A0 ≤ a₀ * (L * s) := by
        rw [hL_def]; field_simp; nlinarith
      nlinarith
    set δ : ℝ := if 0 ≤ D then 1 else -1 with hδ_def
    have hδ : δ * D = |D| := by
      rw [hδ_def]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hδ1 : |δ| = 1 := by rw [hδ_def]; split_ifs <;> simp
    have hδ2 : δ ^ 2 = 1 := by rw [← sq_abs, hδ1, one_pow]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    set m := a₀ * |D| / 2 with hm_def
    have hm : 0 < m := by positivity
    set β := σ * δ / (s * m) with hβ_def
    set θ := tphase ζ c s x₀ u₀ v w (β • (v - w)) with hθ_def
    set Λ := σ * δ * m / s with hΛ_def
    have hΛβ : Λ * β = s ^ (-2:ℤ) := by
      rw [hΛ_def, hβ_def, zpow_neg, zpow_two]
      field_simp
      nlinarith [hσ2, hδ2]
    have hΛ : |Λ| = m / s := by
      rw [hΛ_def, abs_div, abs_mul, abs_mul, hσ1, hδ1, abs_of_pos hm, abs_of_pos hs]; ring
    have hΛ0 : Λ ≠ 0 := by
      intro h; rw [h, abs_zero] at hΛ; have : 0 < m / s := by positivity
      linarith
    -- hypotheses of the non-stationary phase lemma
    have hθs : ContDiff ℝ ∞ θ :=
      contDiff_tphase ζ hζ A hA c s hs.le hs1 x₀ u₀ v w _ hu₀
    have hslope : ∀ z, 1 ≤ fderiv ℝ θ z 1 := by
      intro z
      change 1 ≤ deriv θ z
      rw [hθ_def, deriv_tphase ζ hζ A hA c s hs.le hs1 x₀ u₀ v w _ hu₀]
      have hcs : Continuous (fun τ => slope ζ c s x₀ u₀ v w (β • (v - w)) τ z) :=
        (contDiff_slope ζ hζ c s x₀ u₀ v w _).continuous.comp
          (continuous_id.prodMk continuous_const)
      have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (intervalIntegrable_const (c := (1:ℝ))) (hcs.intervalIntegrable 0 1)
        (fun τ _ => one_le_slope ζ A hA σ a₀ hσ hdef c s hs x₀ u₀ v w hu₀ hN h4A
          (by positivity) δ hδ hδ1 τ z)
      simpa using h
    have hnvw : ‖v - w‖ ≤ 2 * |D| := by
      have : v - w = D • u₀ + ((v - w) - D • u₀) := by abel
      rw [this]
      calc ‖D • u₀ + ((v - w) - D • u₀)‖ ≤ ‖D • u₀‖ + ‖(v - w) - D • u₀‖ := norm_add_le _ _
        _ ≤ |D| + 2 * s := by
            rw [norm_smul, hu₀, mul_one, Real.norm_eq_abs]; linarith
        _ ≤ 2 * |D| := by linarith
    have hyb : ‖β • (v - w)‖ * s ≤ 4 / a₀ := by
      have h1 : ‖β • (v - w)‖ * s = ‖v - w‖ / m := by
        rw [norm_smul, Real.norm_eq_abs, hβ_def, abs_div, abs_mul, hσ1, hδ1, abs_mul,
          abs_of_pos hs, abs_of_pos hm]
        field_simp
      rw [h1]
      calc ‖v - w‖ / m ≤ 2 * |D| / m := div_le_div_of_nonneg_right hnvw hm.le
        _ = 4 / a₀ := by rw [hm_def]; field_simp; ring
    have hKb : ∀ k z, 2 ≤ k → ‖iteratedFDeriv ℝ k θ z‖ ≤ K k := by
      intro k z hk
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have h := norm_iteratedFDeriv_tphase_le ζ hζ A hA c s hs.le hs1 x₀ u₀ v w
        (β • (v - w)) hu₀ n z
      refine h.trans ?_
      show ‖β • (v - w)‖ * s * A n ≤ 4 * A (n + 1 - 1) / a₀
      calc ‖β • (v - w)‖ * s * A n ≤ (4 / a₀) * A n := mul_le_mul_of_nonneg_right hyb (hAn n)
        _ = 4 * A (n + 1 - 1) / a₀ := by rw [Nat.add_sub_cancel]; ring
    have hNS : ‖∫ z, phaseExp Λ θ z * a z‖ ≤ Cns * Vψ * (|Λ|⁻¹) ^ 2 :=
      hCns θ 1 a hθs (by simp) hslope hKb ha hac hB Λ hΛ0
    -- identify the kernel with the normalized oscillatory integral
    have hpt : ∀ t : ℝ, (ψ t : ℂ) *
          Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v : ℝ) : ℂ)) *
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w : ℝ) : ℂ))) =
        phaseExp Λ θ t * a t := by
      intro t
      have hθt : Λ * θ t = s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v -
          s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w := by
        rw [hθ_def, tphase_eq ζ hζ Φ c hgrad s x₀ u₀ v w β t, ← mul_assoc, hΛβ]; ring
      simp only [phaseExp, ha_def]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, hθt, mul_assoc,
        ← Complex.exp_add, mul_comm]
      congr 2
      push_cast
      ring
    have hint : (∫ t : ℝ, (ψ t : ℂ) *
          Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) v : ℝ) : ℂ)) *
          (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((s ^ (-2:ℤ) * Φ (x₀ + (s * t) • u₀) w : ℝ) : ℂ)))) =
        ∫ t, phaseExp Λ θ t * a t := by
      congr 1; funext t; exact hpt t
    rw [hint]
    refine hNS.trans ?_
    rw [hΛ]
    have hD2 : s ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs D]; exact pow_le_pow_left₀ hs.le (by linarith) 2
    have hstep : Cns * Vψ * ((m / s)⁻¹) ^ 2 ≤ (8 * Cns * Vψ / a₀ ^ 2) / (1 + (D / s) ^ 2) := by
      have hP : 0 ≤ Cns * Vψ := mul_nonneg hCns0 hV
      have ha0ne : a₀ ≠ 0 := ha₀.ne'
      have hDne : D ≠ 0 := abs_pos.mp hDpos
      have hsne : s ≠ 0 := hs.ne'
      have e1 : ((m / s)⁻¹) ^ 2 = 4 * s ^ 2 / (a₀ ^ 2 * D ^ 2) := by
        rw [inv_div, hm_def, div_pow, div_pow, mul_pow, sq_abs]
        field_simp
        ring
      have e2 : (8 * Cns * Vψ / a₀ ^ 2) / (1 + (D / s) ^ 2) =
          Cns * Vψ * (8 * s ^ 2 / (a₀ ^ 2 * (s ^ 2 + D ^ 2))) := by
        field_simp
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ hP
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : 8 * s ^ 2 * (a₀ ^ 2 * D ^ 2) - 4 * s ^ 2 * (a₀ ^ 2 * (s ^ 2 + D ^ 2)) =
          4 * s ^ 2 * a₀ ^ 2 * (D ^ 2 - s ^ 2) := by ring
      have hk : 0 ≤ 4 * s ^ 2 * a₀ ^ 2 * (D ^ 2 - s ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hCX : 8 * Cns * Vψ / a₀ ^ 2 ≤ C := by
      have := mul_nonneg hI (by positivity : (0:ℝ) ≤ 1 + L ^ 2)
      rw [hC_def]; linarith
    exact hstep.trans (div_le_div_of_nonneg_right hCX hden.le)

end Submission.Obl.br3_continuous_normal_strip_l2
