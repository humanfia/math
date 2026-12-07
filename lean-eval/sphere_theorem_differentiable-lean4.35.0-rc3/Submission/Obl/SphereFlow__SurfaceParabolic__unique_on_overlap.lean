import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Calculus
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Abstract
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Slice
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Frame
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.SurfaceParabolic.unique_on_overlap`

Uniqueness of solutions of the scalar surface equation, by a maximum principle for the
time-integrated difference (see the submodules):

* `keyProp_of_solutions`: at a spatial maximum `x₀` of `y ↦ ∫ₛᵗ e^{-2kτ}(w₁ - w₂)(τ,y) dτ`, the
  quantity `e^{-2kτ}(e^{2w₁} - e^{2w₂})(τ,x₀)` does not increase from `s` to `t`. Its time
  derivative is `2 Q(e^{-2kτ}(w₁ - w₂))(x₀)` (`hasDerivAt_exp_weight`, `hess_const_mul_sub`),
  where `Q f = Hess f(X,X) + Hess f(Y,Y)` for a frame `X, Y` orthonormal at `x₀`
  (`exists_orthonormal_pair`). In the chart at `x₀` (`hessian_chart`), `Q` is a sum of first and
  second derivatives along lines, whose time integrals are controlled by the first and second
  order conditions of the maximum (`line_facts`, from `integral_deriv_of_isMaxOn`).
* `abstract_unique` turns this into uniqueness on `[0, T']` for every `T'` below both lifetimes.
-/

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-- The time derivative of `e^{-2kσ} (e^{2u₁(σ)} - e^{2u₂(σ)})` when `u₁, u₂` satisfy the
scalar equation with the same curvature term `K`. -/
theorem hasDerivAt_exp_weight {u₁ u₂ : ℝ → ℝ} {k τ Q₁ Q₂ K : ℝ}
    (h₁ : HasDerivAt u₁ (k + Real.exp (-2 * u₁ τ) * (Q₁ - K)) τ)
    (h₂ : HasDerivAt u₂ (k + Real.exp (-2 * u₂ τ) * (Q₂ - K)) τ) :
    HasDerivAt (fun σ => Real.exp (-2 * k * σ) * (Real.exp (2 * u₁ σ) - Real.exp (2 * u₂ σ)))
      (2 * (Real.exp (-2 * k * τ) * (Q₁ - Q₂))) τ := by
  have hE : HasDerivAt (fun σ => Real.exp (-2 * k * σ)) (Real.exp (-2 * k * τ) * (-2 * k * 1)) τ :=
    ((hasDerivAt_id' τ).const_mul (-2 * k)).exp
  have hE₁ := (h₁.const_mul 2).exp
  have hE₂ := (h₂.const_mul 2).exp
  have hD : HasDerivAt (fun σ => Real.exp (2 * u₁ σ) - Real.exp (2 * u₂ σ))
      (Real.exp (2 * u₁ τ) * (2 * (k + Real.exp (-2 * u₁ τ) * (Q₁ - K)))
        - Real.exp (2 * u₂ τ) * (2 * (k + Real.exp (-2 * u₂ τ) * (Q₂ - K)))) τ := hE₁.sub hE₂
  refine (hE.mul hD).congr_deriv ?_
  have e₁ : Real.exp (2 * u₁ τ) * Real.exp (-2 * u₁ τ) = 1 := by
    rw [← Real.exp_add, show 2 * u₁ τ + -2 * u₁ τ = 0 by ring, Real.exp_zero]
  have e₂ : Real.exp (2 * u₂ τ) * Real.exp (-2 * u₂ τ) = 1 := by
    rw [← Real.exp_add, show 2 * u₂ τ + -2 * u₂ τ = 0 by ring, Real.exp_zero]
  linear_combination (2 * Real.exp (-2 * k * τ) * (Q₁ - K)) * e₁
    - (2 * Real.exp (-2 * k * τ) * (Q₂ - K)) * e₂

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The evolution equation of the solution predicate of `unique_on_overlap` (its fourth
conjunct), on the time interval `(0, T)` with a real horizon `T`. -/
def SolvesPDE (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ) (w : ℝ → M → ℝ)
    (T : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < T → ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
      g₀.inner x (X x) (Y x) = (0 : ℝ) →
      HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) *
        (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x)
            - mvfderiv I (w t) x (cov X x (X x)))
          + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x)
            - mvfderiv I (w t) x (cov Y x (Y x))))
          - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t

variable [I.Boundaryless]

/-- Along a chart line through `x₀`, the integrated weighted difference satisfies the first
and second order conditions of a maximum, and its `r`-derivatives at `0` are integrable. -/
theorem line_facts (k : ℝ) {w₁ w₂ : ℝ → M → ℝ} {T'' : ℝ}
    (hs₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₁ p.1 p.2)
      {p | p.1 ∈ Ioo 0 T''})
    (hs₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₂ p.1 p.2)
      {p | p.1 ∈ Ioo 0 T''})
    (x₀ : M) (v : E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t < T'')
    (hmax : ∀ y : M, ∫ τ in s..t, Real.exp (-2 * k * τ) * (w₁ τ y - w₂ τ y) ≤
      ∫ τ in s..t, Real.exp (-2 * k * τ) * (w₁ τ x₀ - w₂ τ x₀)) :
    (∫ τ in s..t, deriv (fun r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r))) 0) = 0 ∧
    (∫ τ in s..t, deriv (deriv (fun r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r)))) 0) ≤ 0 ∧
    IntervalIntegrable (fun τ => deriv (fun r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r))) 0) volume s t ∧
    IntervalIntegrable (fun τ => deriv (deriv (fun r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r)))) 0) volume s t := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := contDiffOn_chart_line isOpen_Ioo hs₁ x₀ v
  obtain ⟨ρ₂, hρ₂, h₂⟩ := contDiffOn_chart_line isOpen_Ioo hs₂ x₀ v
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hsub₁ : Ioo (0 : ℝ) T'' ×ˢ Ioo (-min ρ₁ ρ₂) (min ρ₁ ρ₂) ⊆ Ioo 0 T'' ×ˢ Ioo (-ρ₁) ρ₁ :=
    prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hsub₂ : Ioo (0 : ℝ) T'' ×ˢ Ioo (-min ρ₁ ρ₂) (min ρ₁ ρ₂) ⊆ Ioo 0 T'' ×ˢ Ioo (-ρ₂) ρ₂ :=
    prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.exp (-2 * k * p.1)) :=
    (contDiff_const.mul contDiff_fst).exp
  have hg : ContDiffOn ℝ 2 (Function.uncurry fun τ r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r)))
      (Ioo 0 T'' ×ˢ Ioo (-min ρ₁ ρ₂) (min ρ₁ ρ₂)) := by
    have := hexp.contDiffOn.mul ((h₁.mono hsub₁).sub (h₂.mono hsub₂))
    exact this.of_le ENat.LEInfty.out
  have hmax' : ∀ r ∈ Ioo (-min ρ₁ ρ₂) (min ρ₁ ρ₂),
      ∫ τ in s..t, Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r)) ≤
      ∫ τ in s..t, Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v 0) - w₂ τ (chartLine I x₀ v 0)) := by
    intro r _
    simp only [chartLine_zero]
    exact hmax _
  obtain ⟨hi1, hi2⟩ := integral_deriv_of_isMaxOn
    (g := fun τ r => Real.exp (-2 * k * τ) *
        (w₁ τ (chartLine I x₀ v r) - w₂ τ (chartLine I x₀ v r))) hs hst htT hρ hg hmax'
  obtain ⟨hc1, hc2⟩ := continuousOn_deriv_slice hρ hg
  have hsub : uIcc s t ⊆ Ioo 0 T'' := by
    rw [uIcc_of_le hst]; exact Icc_subset_Ioo hs htT
  exact ⟨hi1, hi2, (hc1.mono hsub).intervalIntegrable, (hc2.mono hsub).intervalIntegrable⟩

/-- The geometric input of the uniqueness argument: two solutions of the equation on
`(0, T'')` satisfy `KeyProp` on `[0, T']` for `T' < T''`. -/
theorem keyProp_of_solutions [T2Space M] (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 2 ≤ Module.finrank ℝ E) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ) {w₁ w₂ : ℝ → M → ℝ} {T' T'' : ℝ} (hT : T' < T'')
    (hs₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₁ p.1 p.2)
      {p | p.1 ∈ Ioo 0 T''})
    (hs₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₂ p.1 p.2)
      {p | p.1 ∈ Ioo 0 T''})
    (hpde₁ : SolvesPDE g₀ cov k w₁ T'') (hpde₂ : SolvesPDE g₀ cov k w₂ T'') :
    KeyProp k w₁ w₂ T' := by
  intro s t x₀ hs hst htT hmax
  have htT'' : t < T'' := lt_of_le_of_lt htT hT
  obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ := exists_orthonormal_pair g₀ hdim x₀
  obtain ⟨wX, hwX⟩ := hessian_chart x₀ hX (cov X x₀ (X x₀))
  obtain ⟨wY, hwY⟩ := hessian_chart x₀ hY (cov Y x₀ (Y x₀))
  obtain ⟨iX1, iX2, cX1, cX2⟩ := line_facts k hs₁ hs₂ x₀ (X x₀) hs hst.le htT'' hmax
  obtain ⟨iwX1, iwX2, cwX1, cwX2⟩ := line_facts k hs₁ hs₂ x₀ wX hs hst.le htT'' hmax
  obtain ⟨iY1, iY2, cY1, cY2⟩ := line_facts k hs₁ hs₂ x₀ (Y x₀) hs hst.le htT'' hmax
  obtain ⟨iwY1, iwY2, cwY1, cwY2⟩ := line_facts k hs₁ hs₂ x₀ wY hs hst.le htT'' hmax
  have hderiv : ∀ τ ∈ uIcc s t, HasDerivAt
      (fun σ => Real.exp (-2 * k * σ) * (Real.exp (2 * w₁ σ x₀) - Real.exp (2 * w₂ σ x₀)))
      (2 * ((deriv (deriv (fun r => Real.exp (-2 * k * τ) *
              (w₁ τ (chartLine I x₀ (X x₀) r) - w₂ τ (chartLine I x₀ (X x₀) r)))) 0
            + deriv (fun r => Real.exp (-2 * k * τ) *
              (w₁ τ (chartLine I x₀ wX r) - w₂ τ (chartLine I x₀ wX r))) 0)
          + (deriv (deriv (fun r => Real.exp (-2 * k * τ) *
              (w₁ τ (chartLine I x₀ (Y x₀) r) - w₂ τ (chartLine I x₀ (Y x₀) r)))) 0
            + deriv (fun r => Real.exp (-2 * k * τ) *
              (w₁ τ (chartLine I x₀ wY r) - w₂ τ (chartLine I x₀ wY r))) 0))) τ := by
    intro τ hτ
    rw [uIcc_of_le hst.le] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
    have hτT : τ < T'' := lt_of_le_of_lt hτ.2 htT''
    have hτS : τ ∈ Ioo 0 T'' := ⟨hτ0, hτT⟩
    have hsm₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w₁ τ) := contMDiff_slice isOpen_Ioo hs₁ hτS
    have hsm₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w₂ τ) := contMDiff_slice isOpen_Ioo hs₂ hτS
    have hsmb : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun z => Real.exp (-2 * k * τ) * (w₁ τ z - w₂ τ z)) :=
      contMDiff_const.mul (hsm₁.sub hsm₂)
    have e1 := hess_const_mul_sub x₀ hX (cov X x₀ (X x₀)) hsm₁ hsm₂ (Real.exp (-2 * k * τ))
    have e2 := hess_const_mul_sub x₀ hY (cov Y x₀ (Y x₀)) hsm₁ hsm₂ (Real.exp (-2 * k * τ))
    have e3 := hwX _ hsmb
    have e4 := hwY _ hsmb
    have hd₁ := hpde₁ τ hτ0 hτT X Y hX hY x₀ hXX hYY hXY
    have hd₂ := hpde₂ τ hτ0 hτT X Y hX hY x₀ hXX hYY hXY
    refine (hasDerivAt_exp_weight hd₁ hd₂).congr_deriv ?_
    linear_combination (-2) * e1 - 2 * e2 + 2 * e3 + 2 * e4
  have hint := ((cX2.add cwX1).add (cY2.add cwY1)).const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (cX2.add cwX1)
    (cY2.add cwY1), intervalIntegral.integral_add cX2 cwX1, intervalIntegral.integral_add cY2 cwY1,
    iwX1, iwY1] at hftc
  linarith

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap in
theorem Submission.SphereFlow.SurfaceParabolic.unique_on_overlap : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (phi : M → ℝ), (fun (P : WithTop ℝ → (ℝ → M → ℝ) → Prop) => ∀ (T₁ T₂ : WithTop ℝ) (w₁ w₂ : ℝ → M → ℝ), 0 < T₁ → 0 < T₂ → P T₁ w₁ → P T₂ w₂ → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ → ∀ x : M, w₁ t x = w₂ t x) (fun (T : WithTop ℝ) (w : ℝ → M → ℝ) => ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = phi x) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet k phi
    T₁ T₂ w₁ w₂ hT₁ hT₂ h₁ h₂ t ht htT₁ htT₂ x
  obtain ⟨hc₁, hs₁, hi₁, hp₁⟩ := h₁
  obtain ⟨hc₂, hs₂, hi₂, hp₂⟩ := h₂
  obtain ⟨c, htc, hcT⟩ := exists_between (lt_min htT₁ htT₂)
  obtain ⟨T'', rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hcT)
  have htT'' : t < T'' := WithTop.coe_lt_coe.mp htc
  have hT''₁ : (T'' : WithTop ℝ) < T₁ := lt_of_lt_of_le hcT (min_le_left _ _)
  have hT''₂ : (T'' : WithTop ℝ) < T₂ := lt_of_lt_of_le hcT (min_le_right _ _)
  have htT' : t < (t + T'') / 2 := by linarith
  have hT'T'' : (t + T'') / 2 < T'' := by linarith
  have hT'0 : 0 < (t + T'') / 2 := by linarith
  have hs₁' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₁ p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 T''} :=
    hs₁.mono fun p hp => ⟨hp.1, lt_trans (WithTop.coe_lt_coe.mpr hp.2) hT''₁⟩
  have hs₂' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w₂ p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 T''} :=
    hs₂.mono fun p hp => ⟨hp.1, lt_trans (WithTop.coe_lt_coe.mpr hp.2) hT''₂⟩
  have hc₁' : ContinuousOn (fun p : ℝ × M => w₁ p.1 p.2)
      (Set.Icc 0 ((t + T'') / 2) ×ˢ Set.univ) :=
    hc₁.mono fun p hp => ⟨hp.1.1,
      lt_trans (WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hp.1.2 hT'T'')) hT''₁⟩
  have hc₂' : ContinuousOn (fun p : ℝ × M => w₂ p.1 p.2)
      (Set.Icc 0 ((t + T'') / 2) ×ˢ Set.univ) :=
    hc₂.mono fun p hp => ⟨hp.1.1,
      lt_trans (WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hp.1.2 hT'T'')) hT''₂⟩
  have hpde₁ : SolvesPDE g₀ cov k w₁ T'' := fun τ h0 hτ =>
    hp₁ τ h0 (lt_trans (WithTop.coe_lt_coe.mpr hτ) hT''₁)
  have hpde₂ : SolvesPDE g₀ cov k w₂ T'' := fun τ h0 hτ =>
    hp₂ τ h0 (lt_trans (WithTop.coe_lt_coe.mpr hτ) hT''₂)
  have H₁₂ := keyProp_of_solutions g₀ hdim.ge cov k hT'T'' hs₁' hs₂' hpde₁ hpde₂
  have H₂₁ := keyProp_of_solutions g₀ hdim.ge cov k hT'T'' hs₂' hs₁' hpde₂ hpde₁
  exact abstract_unique k hT'0 hc₁' hc₂' (fun y => (hi₁ y).trans (hi₂ y).symm) H₁₂ H₂₁ t
    ⟨ht, htT'⟩ x
