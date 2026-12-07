import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Calculus
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Chart

/-!
# The evolution of the curvature along the conformal flow

For a trajectory `∂ₜw = k + e^{-2w}(Δ₀w - K₀)` (with `Δ₀` the Hessian trace in a frame at `x`):

* `hessTr_chart`: the Hessian trace at `x` is a sum of first and second derivatives along four
  fixed chart lines through `x`;
* `hasDerivAt_Dw`: `∂ₜ(∂ₜw) = -2 ∂ₜw (∂ₜw - k) + e^{-2w} Δ₀(∂ₜw)`, i.e. `K = k - ∂ₜw` satisfies
  `∂ₜK = e^{-2w} Δ₀K + 2K(K - k)`;
* `Dw_zero`: at `t = 0` the right time derivative is `k - K₀`;
* `hessTr_nonpos_of_isMax`: the Hessian trace is `≤ 0` at a maximum.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- The trace of the Hessian of `f` at `x` in the pair of vector fields `X, Y` (the expression
of the flow equation). -/
noncomputable def hessTr (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M) : ℝ :=
  (mvfderiv I (fun y => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x (cov X x (X x)))
    + (mvfderiv I (fun y => mvfderiv I f y (Y y)) x (Y x) - mvfderiv I f x (cov Y x (Y x)))

/-- The Hessian trace in chart lines through `x`. -/
theorem hessTr_chart (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M) :
    ∃ a b : E, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
      hessTr cov X Y f x =
        (deriv (deriv (fun r : ℝ => f (chartLine I x (X x) r))) 0
          + deriv (fun r : ℝ => f (chartLine I x a r)) 0)
        + (deriv (deriv (fun r : ℝ => f (chartLine I x (Y x) r))) 0
          + deriv (fun r : ℝ => f (chartLine I x b r)) 0) := by
  obtain ⟨a, ha⟩ := hessian_chart x hX (cov X x (X x))
  obtain ⟨b, hb⟩ := hessian_chart x hY (cov Y x (Y x))
  exact ⟨a, b, fun f hf => by rw [hessTr, ha f hf, hb f hf]⟩

/-- At a maximum point the Hessian trace is nonpositive. -/
theorem hessTr_nonpos_of_isMax (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hmax : ∀ y, f y ≤ f x) : hessTr cov X Y f x ≤ 0 := by
  obtain ⟨a, b, h⟩ := hessTr_chart cov hX hY x
  rw [h f hf]
  have hline : ∀ v : E, IsLocalMax (fun r : ℝ => f (chartLine I x v r)) 0 := fun v =>
    Filter.Eventually.of_forall fun r => by simp only [chartLine_zero]; exact hmax _
  have hcont : ∀ v : E, ContinuousAt (fun r : ℝ => f (chartLine I x v r)) 0 := by
    intro v
    have hc : ContinuousAt (fun r : ℝ => chartLine I x v r) 0 := by
      have h1 : ContinuousAt (fun r : ℝ => extChartAt I x x + r • v) 0 := by fun_prop
      have h2 : ContinuousAt (extChartAt I x).symm (extChartAt I x x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact continuousAt_extChartAt_symm (I := I) x
      exact ContinuousAt.comp (f := fun r : ℝ => extChartAt I x x + r • v) h2 h1
    have hf' : ContinuousAt f (chartLine I x v 0) := (hf.continuous).continuousAt
    exact hf'.comp hc
  have e1 := deriv_deriv_nonpos_of_isLocalMax (hline (X x)) (hcont (X x))
  have e2 := (hline a).deriv_eq_zero
  have e3 := deriv_deriv_nonpos_of_isLocalMax (hline (Y x)) (hcont (Y x))
  have e4 := (hline b).deriv_eq_zero
  linarith

/-- The time derivative of the time derivative along the flow: with `K = k - ∂ₜw`, this is
`∂ₜK = e^{-2w} Δ₀K + 2K(K - k)`. -/
theorem hasDerivAt_Dw (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {w : ℝ → M → ℝ} {T k c : ℝ} (x : M)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ioo 0 T})
    (hRF : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s' => w s' x)
      (k + Real.exp (-2 * w s x) * (hessTr cov X Y (w s) x - c)) s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => Dw w s x)
      (-2 * Dw w t x * (Dw w t x - k) + Real.exp (-2 * w t x) * hessTr cov X Y (Dw w t) x) t := by
  obtain ⟨a, b, hchart⟩ := hessTr_chart cov hX hY x
  obtain ⟨ρ₁, hρ₁, h₁⟩ := contDiffOn_line hw x (X x)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := contDiffOn_line hw x a
  obtain ⟨ρ₃, hρ₃, h₃⟩ := contDiffOn_line hw x (Y x)
  obtain ⟨ρ₄, hρ₄, h₄⟩ := contDiffOn_line hw x b
  have m₁ := hasDerivAt_deriv_slice (G := fun s r => w s (chartLine I x (X x) r)) hρ₁
    (h₁.of_le ENat.LEInfty.out) ht
  have m₂ := hasDerivAt_deriv_slice (G := fun s r => w s (chartLine I x a r)) hρ₂
    (h₂.of_le ENat.LEInfty.out) ht
  have m₃ := hasDerivAt_deriv_slice (G := fun s r => w s (chartLine I x (Y x) r)) hρ₃
    (h₃.of_le ENat.LEInfty.out) ht
  have m₄ := hasDerivAt_deriv_slice (G := fun s r => w s (chartLine I x b r)) hρ₄
    (h₄.of_le ENat.LEInfty.out) ht
  set Hs : ℝ → ℝ := fun s =>
    (deriv (deriv (fun r => w s (chartLine I x (X x) r))) 0
      + deriv (fun r => w s (chartLine I x a r)) 0)
    + (deriv (deriv (fun r => w s (chartLine I x (Y x) r))) 0
      + deriv (fun r => w s (chartLine I x b r)) 0) with hHs
  have hH : HasDerivAt Hs (hessTr cov X Y (Dw w t) x) t := by
    have := (m₁.2.add m₂.1).add (m₃.2.add m₄.1)
    rw [hchart (Dw w t) (contMDiff_Dw hw ht)]
    simp only [Dw_eq_deriv ht.1]
    exact this
  have hHval : ∀ s ∈ Ioo 0 T, hessTr cov X Y (w s) x = Hs s := fun s hs =>
    hchart (w s) (contMDiff_slice isOpen_Ioo hw hs)
  have hval : ∀ s ∈ Ioo 0 T, Dw w s x = k + Real.exp (-2 * w s x) * (Hs s - c) := by
    intro s hs
    rw [Dw_eq_deriv hs.1, (hRF s hs).deriv, hHval s hs]
  have hwd : HasDerivAt (fun s => w s x) (Dw w t x) t := by
    have h := hRF t ht
    rwa [hHval t ht, ← hval t ht] at h
  have hexp : HasDerivAt (fun s => Real.exp (-2 * w s x))
      (Real.exp (-2 * w t x) * (-2 * Dw w t x)) t := (hwd.const_mul (-2)).exp
  have hsum := ((hexp.mul (hH.sub_const c)).const_add k)
  have hev : (fun s => Dw w s x) =ᶠ[𝓝 t] fun s => k + Real.exp (-2 * w s x) * (Hs s - c) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hval s hs
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hval t ht]
  ring

/-- At `t = 0` the right time derivative of the flow is `k - K₀`. -/
theorem Dw_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {w : ℝ → M → ℝ} {T k c : ℝ} (hT : 0 < T) (x : M)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T})
    (hw0 : ∀ y, w 0 y = 0)
    (hRF : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s' => w s' x)
      (k + Real.exp (-2 * w s x) * (hessTr cov X Y (w s) x - c)) s) :
    Dw w 0 x = k - c := by
  obtain ⟨a, b, hchart⟩ := hessTr_chart cov hX hY x
  have hwo : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ioo 0 T} := hw.mono fun p hp => Ioo_subset_Ico_self hp
  have hIco : Ico 0 T ∈ 𝓝[>] (0 : ℝ) := mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self
  have hIoo : Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  -- the chart-line derivatives tend to those of `w 0 = 0`
  have hlim : ∀ v : E,
      Tendsto (fun s => deriv (fun r => w s (chartLine I x v r)) 0) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => deriv (deriv (fun r => w s (chartLine I x v r))) 0) (𝓝[>] 0) (𝓝 0) := by
    intro v
    obtain ⟨ρ, hρ, h⟩ := contDiffOn_line hw x v
    have := tendsto_deriv_slice_zero (G := fun s r => w s (chartLine I x v r)) hρ hT
      (h.of_le ENat.LEInfty.out)
    have hz : (fun r => w 0 (chartLine I x v r)) = fun _ => (0 : ℝ) := funext fun r => hw0 _
    simp only [hz, deriv_const'] at this
    exact this
  have hHlim : Tendsto (fun s =>
      (deriv (deriv (fun r => w s (chartLine I x (X x) r))) 0
        + deriv (fun r => w s (chartLine I x a r)) 0)
      + (deriv (deriv (fun r => w s (chartLine I x (Y x) r))) 0
        + deriv (fun r => w s (chartLine I x b r)) 0)) (𝓝[>] 0) (𝓝 ((0 + 0) + (0 + 0))) :=
    ((hlim (X x)).2.add (hlim a).1).add ((hlim (Y x)).2.add (hlim b).1)
  -- `w s x → 0`
  have hwc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p | p.1 ∈ Ico 0 T} := hw.continuousOn
  have hslice : ContinuousOn (fun s => w s x) (Ico 0 T) :=
    hwc.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => hs)
  have hw_lim : Tendsto (fun s => w s x) (𝓝[>] 0) (𝓝 0) := by
    have := ((hslice 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin hIco).tendsto
    rwa [hw0 x] at this
  -- the limit of `Dw` from the flow equation
  have h1 : Tendsto (fun s => Dw w s x) (𝓝[>] 0)
      (𝓝 (k + Real.exp (-2 * 0) * (((0 + 0) + (0 + 0)) - c))) := by
    have hR : Tendsto (fun s => k + Real.exp (-2 * w s x) *
        (((deriv (deriv (fun r => w s (chartLine I x (X x) r))) 0
          + deriv (fun r => w s (chartLine I x a r)) 0)
        + (deriv (deriv (fun r => w s (chartLine I x (Y x) r))) 0
          + deriv (fun r => w s (chartLine I x b r)) 0)) - c)) (𝓝[>] 0)
        (𝓝 (k + Real.exp (-2 * 0) * (((0 + 0) + (0 + 0)) - c))) :=
      tendsto_const_nhds.add
        (((Real.continuous_exp.tendsto _).comp (hw_lim.const_mul (-2))).mul
          (hHlim.sub_const c))
    refine hR.congr' ?_
    filter_upwards [hIoo] with s hs
    rw [Dw_eq_deriv hs.1, (hRF s hs).deriv, hchart (w s) (contMDiff_slice isOpen_Ioo hwo hs)]
  -- the limit of `Dw` from its continuity
  have h2 : Tendsto (fun s => Dw w s x) (𝓝[>] 0) (𝓝 (Dw w 0 x)) := by
    have hc : ContinuousOn (fun s => Dw w s x) (Ico 0 T) :=
      (continuousOn_Dw hw).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ _⟩)
    exact ((hc 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin hIco).tendsto
  have := tendsto_nhds_unique h2 h1
  rw [this]
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero, zero_sub]
  ring

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
