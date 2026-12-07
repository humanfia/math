import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.surface_conformal_flow_stationary`

Glue of the split of o056. The three children are
`Submission.SphereFlow.StationaryLimit.parabolic_chart_bounds` (uniform chart bounds of
`w t` and `∂ₜ w t` for `t ≥ 1`), `Submission.SphereFlow.StationaryLimit.energy_dissipation`
(`∂ₜ w` is uniformly small at arbitrarily late times) and
`Submission.SphereFlow.StationaryLimit.smooth_subsequence` (Arzelà–Ascoli with convergence
of first and second derivatives). We pick times `t j ≥ j + 1` with
`|∂ₜ w (t j)| ≤ 1 / (j + 1)`, extract a smooth limit `u` of the slices `w (t j)` and pass to
the limit in the flow equation.
-/

namespace Submission.Obl.SphereFlow__surface_conformal_flow_stationary

/-- A time slice of a function that is jointly smooth for positive times is smooth. -/
theorem contMDiff_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (w : ℝ → M → ℝ)
    (hw : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ)
      ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1})
    {t : ℝ} (ht : 0 < t) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (w t) :=
  hw.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ => ht

/-- Limit algebra of the stationary equation: if `d j = k + exp (-2 a j) * (S j - K)`,
`d j → 0`, `a j → a₀` and `S j → S₀`, then `S₀ = K - k * exp (2 a₀)`. -/
theorem stationary_of_tendsto {d a S : ℕ → ℝ} {k K a₀ S₀ : ℝ}
    (hd : Filter.Tendsto d Filter.atTop (nhds 0))
    (heq : ∀ j, d j = k + Real.exp (-2 * a j) * (S j - K))
    (ha : Filter.Tendsto a Filter.atTop (nhds a₀))
    (hS : Filter.Tendsto S Filter.atTop (nhds S₀)) :
    S₀ = K - k * Real.exp (2 * a₀) := by
  have hlim : Filter.Tendsto d Filter.atTop
      (nhds (k + Real.exp (-2 * a₀) * (S₀ - K))) := by
    rw [show d = fun j => k + Real.exp (-2 * a j) * (S j - K) from funext heq]
    exact tendsto_const_nhds.add
      (((Real.continuous_exp.tendsto _).comp (ha.const_mul (-2))).mul
        (hS.sub tendsto_const_nhds))
  have h0 := tendsto_nhds_unique hlim hd
  have hexp : Real.exp (2 * a₀) * Real.exp (-2 * a₀) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination Real.exp (2 * a₀) * h0 - (S₀ - K) * hexp

end Submission.Obl.SphereFlow__surface_conformal_flow_stationary

theorem Submission.SphereFlow.surface_conformal_flow_stationary : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (w : ℝ → M → ℝ), ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1} → (∀ t : ℝ, 0 < t → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) → (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C) → ∃ u : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) - mvfderiv I u x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) - mvfderiv I u x (cov Y x (Y x)))) = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k * Real.exp (2 * u x)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet k w hw hflow hbound
  -- Child 1: locally uniform chart bounds of `w t` and `∂ₜ w t` for `t ≥ 1`.
  have hB := Submission.SphereFlow.StationaryLimit.parabolic_chart_bounds g₀ hdim hg cov hcov
    htor hmet k w hw hflow hbound
  -- Child 2: `∂ₜ w` is uniformly small at arbitrarily late times.
  have hdecay := Submission.SphereFlow.StationaryLimit.energy_dissipation g₀ hdim hg cov hcov
    htor hmet k w hw hflow hbound hB
  choose t ht using fun j : ℕ => hdecay ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) (by positivity)
  have ht1 : ∀ j, 1 ≤ t j := fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith [(ht j).1]
  have htpos : ∀ j, 0 < t j := fun j => one_pos.trans_le (ht1 j)
  -- Child 3: a smooth limit `u` of a subsequence of the slices `w (t j)`.
  obtain ⟨σ, u, hσ, hu, hconv⟩ :=
    Submission.SphereFlow.StationaryLimit.smooth_subsequence (fun j => w (t j))
      (fun j =>
        Submission.Obl.SphereFlow__surface_conformal_flow_stationary.contMDiff_slice w hw (htpos j))
      (by
        intro x₀
        obtain ⟨U, hU, hUb⟩ := hB x₀
        refine ⟨U, hU, fun m => ?_⟩
        obtain ⟨C, hC⟩ := hUb m
        exact ⟨C, fun j y hy => (hC (t j) (ht1 j) y hy).1⟩)
  refine ⟨u, hu, ?_⟩
  intro X Y hX hY x hXX hYY hXY
  obtain ⟨h0, h1, h2⟩ := hconv x
  -- Pass to the limit in the flow equation at the times `t (σ j)`.
  refine Submission.Obl.SphereFlow__surface_conformal_flow_stationary.stationary_of_tendsto
    (d := fun j => deriv (fun s : ℝ => w s x) (t (σ j)))
    (a := fun j => w (t (σ j)) x)
    (S := fun j => (mvfderiv I (fun y : M => mvfderiv I (w (t (σ j))) y (X y)) x (X x)
        - mvfderiv I (w (t (σ j))) x (cov X x (X x)))
      + (mvfderiv I (fun y : M => mvfderiv I (w (t (σ j))) y (Y y)) x (Y x)
        - mvfderiv I (w (t (σ j))) x (cov Y x (Y x)))) ?_ ?_ h0 ?_
  · refine squeeze_zero_norm (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    rw [Real.norm_eq_abs]
    exact (ht (σ j)).2 x
  · intro j
    exact (hflow (t (σ j)) (htpos (σ j)) X Y hX hY x hXX hYY hXY).deriv
  · exact ((h2 X hX (X x)).sub (h1 _)).add ((h2 Y hY (Y x)).sub (h1 _))
