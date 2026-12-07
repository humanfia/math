import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.WeightedEvolution

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {b : Module.Basis (Fin 2) ℝ E} {φ : M → PartialEquiv M E}
    {P : M → Fin 2 → Fin 2 → E → ℝ}
    {Γ : M → Fin 2 → Fin 2 → Fin 2 → E → ℝ} {K : M → ℝ}
    {k T : ℝ} {w pf Lf : ℝ → M → ℝ}

/-- The scalar used in the maximum principle. -/
noncomputable def weightedReciprocalGradient (c : ℝ) (w pf : ℝ → M → ℝ)
    (t : ℝ) (x : M) : ℝ :=
  Real.exp (c * Real.exp (-w t x)) * Glo_q w pf t x

/-- The chart estimate transfers to maxima of the globally defined gradient. -/
theorem weighted_gradient_step (S : Glo_Setup b φ P Γ K k T w pf Lf)
    {A H c Q : ℝ} (hA : 0 ≤ A)
    (hunif : ∀ y, ∃ x, y ∈ (φ x).source ∧
      Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x y) ≤ A)
    (habs : ∀ h q κ' : ℝ, 0 < h → h ≤ H → Q < q → κ' ≤ gradientErrorConst A →
      -2 * k * q + gradientErrorConst A * (h ^ 4 + h ^ 2 * q) +
        c * q * (-k * h + κ' * h ^ 3 - h * q) + c ^ 2 * h ^ 2 * q ^ 2 < 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {y : M}
    (hbound : Real.exp (-w t y) ≤ H) (hlarge : Q < Glo_q w pf t y)
    (hmax : ∀ y', weightedReciprocalGradient c w pf t y' ≤
      weightedReciprocalGradient c w pf t y) :
    ∃ d : ℝ, HasDerivAt (fun s => weightedReciprocalGradient c w pf s y) d t ∧ d < 0 := by
  obtain ⟨x, hyx, hm⟩ := hunif y
  have hc := S.coef x
  have hz := (φ x).map_source hyx
  have heq := (φ x).left_inv hyx
  have hlocal : IsLocalMax (fun z => Real.exp (c * Real.exp (-w t ((φ x).symm z))) *
      (Real.exp (-2 * w t ((φ x).symm z)) *
        gradSq b (P x) (fun z' => w t ((φ x).symm z')) z)) (φ x y) := by
    filter_upwards [hc.isOpen.mem_nhds hz] with z hz'
    rw [S.q_eq ht x hz', S.q_eq ht x hz, heq]
    exact hmax _
  obtain ⟨d, hd, hd0⟩ := chart_weighted_gradient_step hc (S.κ_smooth x) (S.sol x) hA habs
    ht hz hm (by simpa only [heq] using hbound)
    (by rw [S.q_eq ht x hz, heq]; exact hlarge) hlocal
  refine ⟨d, hd.congr_of_eventuallyEq ?_, hd0⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [S.q_eq hs x hz, heq]
  rfl

/-- A bound for the reciprocal conformal factor controls its gradient for all
later times. The constants are independent of the final time. -/
theorem weighted_gradient_bound_on (S : Glo_Setup b φ P Γ K k T w pf Lf)
    {A H c Q C₀ t₀ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hunif : ∀ y, ∃ x, y ∈ (φ x).source ∧
      Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x y) ≤ A)
    (habs : ∀ h q κ' : ℝ, 0 < h → h ≤ H → Q < q → κ' ≤ gradientErrorConst A →
      -2 * k * q + gradientErrorConst A * (h ^ 4 + h ^ 2 * q) +
        c * q * (-k * h + κ' * h ^ 3 - h * q) + c ^ 2 * h ^ 2 * q ^ 2 < 0)
    (hbound : ∀ t ∈ Ioo 0 T, ∀ y, Real.exp (-w t y) ≤ H)
    (ht₀ : 0 < t₀) (hinit : ∀ y, weightedReciprocalGradient c w pf t₀ y ≤ C₀) :
    ∀ t ∈ Ico t₀ T, ∀ y, Glo_q w pf t y ≤ max C₀ (Real.exp (c * H) * Q) := by
  let F := weightedReciprocalGradient c w pf
  have hFc : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    ((continuousOn_const.mul S.w_cont.neg.rexp).rexp).mul S.q_cont
  have hshift : ContinuousOn (fun p : ℝ × M => F (p.1 + t₀) p.2)
      (Ico 0 (T - t₀) ×ˢ univ) := by
    simpa only [add_comm t₀] using Glo_shift_cont hFc ht₀
  have hi : ∀ y : M, F (0 + t₀) y ≤ max C₀ (Real.exp (c * H) * Q) := by
    intro y
    simpa only [zero_add] using
      le_trans (hinit y) (le_max_left C₀ (Real.exp (c * H) * Q))
  have hbar := upper_bound_of_spatial_max_derivative
    (w := fun s y => F (s + t₀) y) (T := T - t₀)
    (C := max C₀ (Real.exp (c * H) * Q)) hshift hi
  have hstep : ∀ s : ℝ, 0 < s → s < T - t₀ → ∀ y : M,
      (∀ z : M, F (s + t₀) z ≤ F (s + t₀) y) →
      max C₀ (Real.exp (c * H) * Q) < F (s + t₀) y →
      ∃ d : ℝ, HasDerivAt (fun r => F (r + t₀) y) d s ∧ d ≤ 0 := by
    intro s hs hsT y hm hlarge
    have ht : s + t₀ ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hq0 : 0 ≤ Glo_q w pf (s + t₀) y :=
      mul_nonneg (Real.exp_pos _).le (S.pf_nonneg ht y)
    have hp : Real.exp (c * Real.exp (-w (s + t₀) y)) ≤ Real.exp (c * H) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbound _ ht y) hc.le)
    have hq : Q < Glo_q w pf (s + t₀) y := by
      by_contra hn
      have hu : F (s + t₀) y ≤ Real.exp (c * H) * Q :=
        mul_le_mul hp (le_of_not_gt hn) hq0 (Real.exp_pos _).le
      exact (not_lt_of_ge (hu.trans (le_max_right _ _))) hlarge
    obtain ⟨d, hd, hd0⟩ := weighted_gradient_step S hA hunif habs ht (hbound _ ht y) hq hm
    exact ⟨d, HasDerivAt.comp_add_const s t₀ hd, hd0.le⟩
  intro t ht y
  have hFt := hbar hstep (t - t₀) (by linarith [ht.1]) (by linarith [ht.2]) y
  rw [sub_add_cancel] at hFt
  have hq0 : 0 ≤ Glo_q w pf t y :=
    mul_nonneg (Real.exp_pos _).le (S.pf_nonneg ⟨ht₀.trans_le ht.1, ht.2⟩ y)
  have hp : 1 ≤ Real.exp (c * Real.exp (-w t y)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hc.le (Real.exp_pos _).le)
  exact (le_mul_of_one_le_left hq0 hp).trans hFt

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
