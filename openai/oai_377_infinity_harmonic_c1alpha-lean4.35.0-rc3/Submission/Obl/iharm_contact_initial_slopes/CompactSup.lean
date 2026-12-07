import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A common negative quadratic upper bound confines all maximizing points. -/
theorem quadratic_upper_compact {A B c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ F : E → ℝ,
      (∀ y, F y ≤ A - c * ‖y‖ ^ 2) → B ≤ F 0 →
      ∀ y, R ≤ ‖y‖ → F y < F 0 := by
  let q : ℝ := Real.sqrt ((|A| + |B| + 1) / c)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : c * q ^ 2 = |A| + |B| + 1 := by
    dsimp [q]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨q + 1, by positivity, ?_⟩
  intro F hF hF0 y hy
  have hnorm : q ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hmul := mul_lt_mul_of_pos_left hnorm hc
  have hupper := hF y
  have hA := le_abs_self A
  have hB := neg_abs_le B
  nlinarith

theorem exists_argmax_of_quadratic_upper {F : E → ℝ} (hF : Continuous F)
    {A c : ℝ} (hc : 0 < c) (hbound : ∀ y, F y ≤ A - c * ‖y‖ ^ 2) :
    ∃ y, ∀ w, F w ≤ F y := by
  obtain ⟨R, hR, hRbound⟩ := quadratic_upper_compact (E := E) (A := A) (B := F 0) hc
  obtain ⟨y, hy, hym⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, by simpa using hR.le⟩ hF.continuousOn
  refine ⟨y, fun w => ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : E) R
  · exact hym hw
  · have hn : R ≤ ‖w‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
      exact hw.le
    exact (hRbound F hbound le_rfl w hn).le.trans (hym (by simpa using hR.le))

/-- Continuity of compact suprema on a parameter set. -/
theorem continuousOn_compact_sup {X : Type*} [TopologicalSpace X]
    {U : Set X} {K : Set E} (hK : IsCompact K) {F : X → E → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ K)) :
    ContinuousOn (fun x => sSup (F x '' K)) U := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (fun p : U × K => F p.1.1 p.2.1) :=
    hF.comp_continuous (f := fun p : U × K => (p.1.1, p.2.1))
      (by fun_prop) (by intro p; exact ⟨p.1.2, p.2.2⟩)
  have hs := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup
    (f := fun x : U => fun y : K => F x.1 y.1) hf
  have heq : (fun x : U => sSup ((fun y : K => F x.1 y.1) '' univ)) =
      fun x : U => sSup (F x.1 '' K) := by
    funext x
    congr 1
    ext r
    simp
  rw [heq] at hs
  exact continuousOn_iff_continuous_restrict.mpr hs

end Submission.Obl.iharm_contact_initial_slopes
