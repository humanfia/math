import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Cutoff
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.IntData

/-!
# Interior derivative estimates of all orders for the chart equation

For a chart solution of `∂ₜw = k + e^{-2w}(Δw - κ)` on `(a, T) × Ω`, bounds on `w`, on its
gradient and on `Δw` over `[t₀, T) × closedBall z₀ R` (with `a < t₀`, so that the slice at `t₀`
is smooth) give bounds on all spatial derivatives over `[t₀, T) × closedBall z₀ (R / 2)`.

Proof: Bernstein's method with a cutoff, by induction on the order `m ≥ 2`, applied to
`ζ² |Dᵐw|² + Λ |Dᵐ⁻¹w|²`; the bound on `Δw` makes the equation for `D²w` linear in `D²w`.
The analytic input (the differentiated equation and its source terms) is in the helper modules
`IntCalc`, `IntBasis`, `IntSource`, `IntEvol` and `IntData`.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One step of the induction: bounds on the derivatives of order `< m` over a ball give a bound
on the derivatives of order `m` over a smaller ball. -/
theorem int_step {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k a t₀ T : ℝ} (hat₀ : a < t₀) (ht₀T : t₀ < T)
    {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w)
    {z₀ : E} {r R₁ : ℝ} (hr : 0 < r) (hrR : r < R₁) (hball : Metric.closedBall z₀ R₁ ⊆ Ω)
    {C₀ Λ K₀ : ℝ}
    (h0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁, |w t z| ≤ C₀)
    (hΛ : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁, |lapOp b P Γ (w t) z| ≤ Λ)
    (m : ℕ) (hm : 2 ≤ m)
    (hlow : ∀ i < m, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁,
      ‖iteratedFDeriv ℝ i (w t) z‖ ≤ K₀) :
    ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ r,
      ‖iteratedFDeriv ℝ m (w t) z‖ ≤ C := by
  obtain ⟨C, c, hc0, hAev, hBev, hDA, hBbd⟩ :=
    int_cutoff_data hc hκ hat₀ hw hball h0 hΛ m hm hlow
  have hU : IsOpen (Ioo a T ×ˢ Ω) := isOpen_Ioo.prod hc.isOpen
  have hF : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R₁,
      Real.exp (-2 * C₀) ≤ Real.exp (-2 * w t z) ∧ Real.exp (-2 * w t z) ≤ Real.exp (2 * C₀) := by
    intro t ht z hz
    have h := abs_le.mp (h0 t ht z hz)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  obtain ⟨C', hC'⟩ := cutoff_max_principle (b := b) (P := P) hc.isOpen hc.P_smooth hc.P_symm
    hc.P_pos hat₀ ht₀T hr hrR hball
    (A := fun t z => intCS b (iteratedFDeriv ℝ m (w t) z))
    (B := fun t z => intCS b (iteratedFDeriv ℝ (m - 1) (w t) z))
    (N := fun t z => intCS b (iteratedFDeriv ℝ (m + 1) (w t) z))
    (F := fun t z => Real.exp (-2 * w t z))
    (int_contDiffOn_cs hU hw.1 m) (int_contDiffOn_cs hU hw.1 (m - 1))
    (F₀ := Real.exp (-2 * C₀)) (F₁ := Real.exp (2 * C₀)) (C := C) (c := c) (Real.exp_pos _) hc0
    hF (fun t _ z _ => intCS_nonneg b _) (fun t _ z _ => intCS_nonneg b _) hAev hBev hDA
    (fun t _ z _ => intCS_nonneg b _) hBbd
  refine ⟨1 + intCb b ^ (2 * m) * 2 ^ m * C', fun t ht z hz => ?_⟩
  have h1 := int_norm_sq_le_cs b (iteratedFDeriv ℝ m (w t) z)
  have h2 : intCS b (iteratedFDeriv ℝ m (w t) z) ≤ C' := hC' t ht z hz
  have h3 : intCb b ^ (2 * m) * 2 ^ m * intCS b (iteratedFDeriv ℝ m (w t) z) ≤
      intCb b ^ (2 * m) * 2 ^ m * C' :=
    mul_le_mul_of_nonneg_left h2 (by have := intCb_nonneg b; positivity)
  have h4 : ‖iteratedFDeriv ℝ m (w t) z‖ ≤ 1 + ‖iteratedFDeriv ℝ m (w t) z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖iteratedFDeriv ℝ m (w t) z‖ - 1)]
  linarith

/-- Finitely many uniform bounds combine into one. -/
theorem int_uniform_bound {X : Type*} {S₁ : Set ℝ} {S₂ : Set X} {f : ℕ → ℝ → X → ℝ} (m : ℕ)
    (h : ∀ i < m, ∃ C : ℝ, ∀ t ∈ S₁, ∀ z ∈ S₂, f i t z ≤ C) :
    ∃ C : ℝ, ∀ i < m, ∀ t ∈ S₁, ∀ z ∈ S₂, f i t z ≤ C := by
  induction m with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨C₂, hC₂⟩ := h m (by omega)
    refine ⟨max C₁ C₂, fun i hi t ht z hz => ?_⟩
    rcases Nat.lt_or_ge i m with h' | h'
    · exact (hC₁ i h' t ht z hz).trans (le_max_left _ _)
    · obtain rfl : i = m := by omega
      exact (hC₂ t ht z hz).trans (le_max_right _ _)

theorem interior_estimates {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) {k a t₀ T : ℝ} (hat₀ : a < t₀) (ht₀T : t₀ < T)
    {w : ℝ → E → ℝ} (hw : ChartSol b P Γ κ k Ω a T w)
    {z₀ : E} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall z₀ R ⊆ Ω)
    {C₀ C₁ Λ : ℝ}
    (h0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, |w t z| ≤ C₀)
    (h1 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, ‖fderiv ℝ (w t) z‖ ≤ C₁)
    (hΛ : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, |lapOp b P Γ (w t) z| ≤ Λ) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ (R / 2),
      ‖iteratedFDeriv ℝ m (w t) z‖ ≤ C := by
  -- radii `ρ m = R / 2 + R / 2 ^ (m + 1)`, decreasing from `R` to `R / 2`
  set ρ : ℕ → ℝ := fun m => R / 2 + R / 2 ^ (m + 1) with hρ
  have hpow : ∀ m : ℕ, (2 : ℝ) ≤ 2 ^ (m + 1) := fun m => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hρR : ∀ m, ρ m ≤ R := by
    intro m
    have : R / 2 ^ (m + 1) ≤ R / 2 := div_le_div_of_nonneg_left hR.le (by norm_num) (hpow m)
    simp only [hρ]; linarith
  have hρhalf : ∀ m, R / 2 < ρ m := by
    intro m
    have : 0 < R / 2 ^ (m + 1) := by positivity
    simp only [hρ]; linarith
  have hρlt : ∀ m, ρ (m + 1) < ρ m := by
    intro m
    have h2 : (2 : ℝ) ^ (m + 1) < 2 ^ (m + 1 + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have : R / 2 ^ (m + 1 + 1) < R / 2 ^ (m + 1) :=
      div_lt_div_of_pos_left hR (by positivity) h2
    simp only [hρ]; linarith
  have hρanti : ∀ i j, i ≤ j → ρ j ≤ ρ i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hρlt j).le.trans ih
  have hsub : ∀ m, Metric.closedBall z₀ (ρ m) ⊆ Metric.closedBall z₀ R := fun m =>
    Metric.closedBall_subset_closedBall (hρR m)
  have key : ∀ m, ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ (ρ m),
      ‖iteratedFDeriv ℝ m (w t) z‖ ≤ C := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with hm | hm | hm
      · subst hm
        refine ⟨C₀, fun t ht z hz => ?_⟩
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact h0 t ht z (hsub 0 hz)
      · subst hm
        refine ⟨C₁, fun t ht z hz => ?_⟩
        rw [norm_iteratedFDeriv_one]
        exact h1 t ht z (hsub 1 hz)
      · obtain ⟨K₀, hK₀⟩ := int_uniform_bound
          (f := fun i t z => ‖iteratedFDeriv ℝ i (w t) z‖) (S₁ := Ico t₀ T)
          (S₂ := Metric.closedBall z₀ (ρ (m - 1))) m (fun i hi => by
            obtain ⟨C, hC⟩ := ih i hi
            exact ⟨C, fun t ht z hz => hC t ht z
              (Metric.closedBall_subset_closedBall (hρanti i (m - 1) (by omega)) hz)⟩)
        have hρm : ρ m < ρ (m - 1) := by
          have := hρlt (m - 1)
          rwa [show m - 1 + 1 = m by omega] at this
        exact int_step hc hκ hat₀ ht₀T hw (r := ρ m) (R₁ := ρ (m - 1))
          (lt_trans (by positivity) (hρhalf m)) hρm
          ((hsub (m - 1)).trans hball)
          (fun t ht z hz => h0 t ht z (hsub (m - 1) hz))
          (fun t ht z hz => hΛ t ht z (hsub (m - 1) hz)) m hm hK₀
  intro m
  obtain ⟨C, hC⟩ := key m
  exact ⟨C, fun t ht z hz => hC t ht z
    (Metric.closedBall_subset_closedBall (hρhalf m).le hz)⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
