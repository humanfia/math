import Submission.Obl.iharm_propagation_envelope_tests.Attainment
import Submission.Obl.iharm_propagation_envelope_tests.Growth

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positive-length continuity is joint in the center and length, on the time domain. -/
theorem Penv_continuousAt {f : E × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ I}) (hg : Subquadratic f I)
    (a₀ : ℝ × (E × ℝ)) (hr : 0 < a₀.1) (ht : a₀.2.2 + a₀.1 ∈ I) :
    ContinuousAt (fun a : ℝ × (E × ℝ) => Penv a.1 f a.2) a₀ := (by
  let R := a₀.1 + 1
  let B := 1 + ‖a₀.2.1‖ + |a₀.2.2 + a₀.1|
  have hR : 0 < R := by dsimp [R]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨D, hBD, hD, hd⟩ := hg.superlevel_bound hR hB
  let U : Set (ℝ × (E × ℝ)) := {a |
    (0 < a.1 ∧ a.1 < R) ∧ (‖a.2.1‖ < B ∧ |a.2.2 + a.1| < B) ∧ a.2.2 + a.1 ∈ I}
  have hU : IsOpen U := by
    have h₁ : IsOpen {a : ℝ × (E × ℝ) | 0 < a.1} :=
      isOpen_lt continuous_const continuous_fst
    have h₂ : IsOpen {a : ℝ × (E × ℝ) | a.1 < R} :=
      isOpen_lt continuous_fst continuous_const
    have h₃ : IsOpen {a : ℝ × (E × ℝ) | ‖a.2.1‖ < B} :=
      isOpen_lt (by fun_prop) continuous_const
    have h₄ : IsOpen {a : ℝ × (E × ℝ) | |a.2.2 + a.1| < B} :=
      isOpen_lt (by fun_prop) continuous_const
    have h₅ : IsOpen ((fun a : ℝ × (E × ℝ) => a.2.2 + a.1) ⁻¹' I) :=
      hI.preimage (by fun_prop)
    exact (h₁.inter h₂).inter ((h₃.inter h₄).inter h₅)
  have haU : a₀ ∈ U := by
    dsimp [U, R, B]
    exact ⟨⟨hr, by linarith⟩, ⟨⟨by linarith [abs_nonneg (a₀.2.2 + a₀.1)],
      by linarith [norm_nonneg a₀.2.1]⟩, ht⟩⟩
  let g : U → E → ℝ := fun a y =>
    f (y, a.1.2.2 + a.1.1) - ‖y - a.1.2.1‖ ^ 2 / (2 * a.1.1)
  have hgc : Continuous (Function.uncurry g) := by
    have hnum : Continuous (fun p : U × E => ‖p.2 - p.1.1.2.1‖ ^ 2) := by
      fun_prop
    have hden : Continuous (fun p : U × E => (2 : ℝ) * p.1.1.1) :=
      continuous_const.mul (by fun_prop)
    have hnz : ∀ p : U × E, (2 : ℝ) * p.1.1.1 ≠ 0 := fun p =>
      mul_ne_zero two_ne_zero p.1.property.1.1.ne'
    apply Continuous.sub
    · exact hc.comp_continuous (by fun_prop) (fun p => p.1.property.2.2)
    · exact hnum.div hden hnz
  have heq (a : U) : Penv a.1.1 f a.1.2 = sSup (g a '' Metric.closedBall 0 D) := by
    apply csSup_eq_csSup_of_forall_exists_le
    · rintro _ ⟨y, rfl⟩
      by_cases hy : y ∈ Metric.closedBall (0 : E) D
      · exact ⟨g a y, mem_image_of_mem _ hy, le_rfl⟩
      · have hxD : a.1.2.1 ∈ Metric.closedBall (0 : E) D := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using a.property.2.1.1.le.trans hBD
        refine ⟨g a a.1.2.1, mem_image_of_mem _ hxD, ?_⟩
        by_contra h
        have hb := hd a.1.1 a.1.2.1 (a.1.2.2 + a.1.1) y a.property.1.1
          a.property.1.2.le a.property.2.1.1.le a.property.2.2 a.property.2.1.2.le
          (by simpa [g] using (not_le.mp h).le)
        exact hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨g a y, mem_range_self y, le_rfl⟩
  have hpc : Continuous (fun a : U => Penv a.1.1 f a.1.2) := by
    simp_rw [heq]
    exact (isCompact_closedBall (0 : E) D).continuous_sSup hgc
  have hpc' : ContinuousOn (fun a : ℝ × (E × ℝ) => Penv a.1 f a.2) U :=
    continuousOn_iff_continuous_domRestrict.mpr hpc
  exact hpc'.continuousAt (hU.mem_nhds haU)
  )
theorem Penv_continuous {v : E × ℝ → ℝ} (hc : Continuous v) (hg : Growth v)
    {r : ℝ} (hr : 0 < r) : Continuous (Penv r v) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hcv : ContinuousOn v {w : E × ℝ | w.2 ∈ (univ : Set ℝ)} := by simpa using hc
  have hh := Penv_continuousAt isOpen_univ hcv hg.subquadratic (r, z) hr (mem_univ _)
  exact hh.comp (continuousAt_const.prodMk continuousAt_id)

end Submission.Obl.iharm_propagation_envelope_tests
