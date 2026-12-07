import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicNonsymmetry
import Submission.Obl.parabolic_basin_jordan_boundary.InverseBranches

/-!
# Repelling periodic points away from the postcritical closure

Inverse iterates on a disk avoiding the postcritical set shrink whenever the
 disk meets the escaping set. Their derivatives at a periodic point are inverse
powers of the multiplier, so that multiplier must have modulus greater than one.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

open Submission.Obl.parabolic_basin_jordan_boundary

/-- A periodic Julia point outside the postcritical closure is repelling. -/
theorem even_fixed_repelling_of_postcritical_avoidance {c p : ℂ} {m : ℕ}
    (hm : 0 < m) (hp : (Tantibar c)^[2 * m] p = p)
    (hpJ : p ∈ closure (filledJulia c)ᶜ)
    (hpP : p ∉ closure (criticalTail c)) :
    1 < ‖deriv ((Tantibar c)^[2 * m]) p‖ := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p hpP
  have hdisj : Disjoint (ball p r) (criticalTail c) :=
    Set.disjoint_left.mpr fun w hw hwP => hball hw (subset_closure hwP)
  have hbranches (n : ℕ) : ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball p r) ∧ g p = p ∧
      (∀ w ∈ ball p r, (Tantibar c)^[2 * (m * n)] (g w) = w) ∧
      InjOn g (ball p r) := by
    apply even_iterate_inverse_on_ball (m * n) hr ?_ hdisj
    rw [show 2 * (m * n) = (2 * m) * n by ring, Function.iterate_mul]
    exact (show IsFixedPt ((Tantibar c)^[2 * m]) p from hp).iterate n
  choose g hgd hgp hgi hginj using hbranches
  have houtside : (ball p r ∩ (filledJulia c)ᶜ).Nonempty := by
    obtain ⟨w, hw, hwp⟩ := Metric.mem_closure_iff.mp hpJ r hr
    exact ⟨w, by simpa only [mem_ball, dist_comm] using hwp, hw⟩
  have hν : Tendsto (fun n : ℕ => m * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hshrink := inverse_iterates_shrink isOpen_ball (convex_ball p r).isPreconnected
    (isBounded_ball) houtside hν hgd hgi (mem_ball_self hr)
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w => g n w - g n p) (ball p r) :=
    fun n => (hgd n).sub_const _
  have hderlim : Tendsto (fun n : ℕ => deriv (g n) p) atTop (𝓝 0) := by
    have hh := (hshrink.deriv (Eventually.of_forall hdiff) isOpen_ball).tendsto_at
      (mem_ball_self hr)
    simpa only [Function.comp_apply, deriv_sub_const, deriv_const] using hh
  have hF : Differentiable ℂ ((Tantibar c)^[2 * m]) := by
    simpa only [eval_evenPolynomial] using Polynomial.differentiable (evenPolynomial c m)
  have hmult (n : ℕ) : (deriv ((Tantibar c)^[2 * m]) p) ^ n * deriv (g n) p = 1 := by
    have hn : HasDerivAt ((Tantibar c)^[2 * (m * n)])
        ((deriv ((Tantibar c)^[2 * m]) p) ^ n) (g n p) := by
      rw [hgp n, show 2 * (m * n) = (2 * m) * n by ring, Function.iterate_mul]
      exact (hF p).hasDerivAt.iterate p hp n
    have hg : HasDerivAt (g n) (deriv (g n) p) p :=
      ((hgd n).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have he : ((Tantibar c)^[2 * (m * n)] ∘ g n) =ᶠ[𝓝 p] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
      exact hgi n w hw
    exact (hn.comp p hg).unique ((hasDerivAt_id p).congr_of_eventuallyEq he)
  by_contra hnot
  have hle : ‖deriv ((Tantibar c)^[2 * m]) p‖ ≤ 1 := le_of_not_gt hnot
  have hge (n : ℕ) : 1 ≤ ‖deriv (g n) p‖ := by
    have hh := congrArg norm (hmult n)
    rw [norm_mul, norm_pow, norm_one] at hh
    have hb : ‖deriv ((Tantibar c)^[2 * m]) p‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg (deriv ((Tantibar c)^[2 * m]) p)) hle
    calc
      1 = ‖deriv ((Tantibar c)^[2 * m]) p‖ ^ n * ‖deriv (g n) p‖ := hh.symm
      _ ≤ 1 * ‖deriv (g n) p‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖deriv (g n) p‖ := one_mul _
  have hh := ge_of_tendsto' hderlim.norm hge
  simp only [norm_zero] at hh
  linarith

theorem ray_landing_mem_closure_escape {c p : ℂ} {k : ℤ} (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    p ∈ closure (filledJulia c)ᶜ := by
  apply mem_closure_of_tendsto hl
  exact Eventually.of_forall fun s => (bchart_bottcher hc).ray_mem k s

theorem periodic_ray_repelling_of_postcritical_avoidance {c p : ℂ} {k : ℤ}
    (hc : c ∈ Mandelbar) (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p) (hpP : p ∉ closure (criticalTail c)) :
    1 < ‖deriv ((Tantibar c)^[10]) p‖ :=
  even_fixed_repelling_of_postcritical_avoidance (by norm_num : 0 < 5) hp
    (ray_landing_mem_closure_escape hc hl) hpP

end Submission.Obl.attachment_periodic_access_height
