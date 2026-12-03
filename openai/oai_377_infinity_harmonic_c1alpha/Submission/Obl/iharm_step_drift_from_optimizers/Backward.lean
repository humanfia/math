import Submission.Obl.iharm_constant_slope_comparison.Comparison
import Submission.Obl.iharm_constant_slope_comparison.Reflection

namespace Submission.Obl.iharm_step_drift_from_optimizers

open Submission.Obl.iharm_constant_slope_comparison
open Submission.Seed.IHarm Submission.Lib.IHarmTransform
open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The backwards midpoint inequality follows from forward slopes after time reversal. -/
lemma backward_midpoint {v : E × ℝ → ℝ}
    (hc : Continuous v)
    (hsuper : ∀ z : E × ℝ, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = v z →
      (∀ᶠ w in 𝓝 z, φ w ≤ v w) →
        fderiv ℝ (fderiv ℝ φ) z (spaceTimeDirection (fderiv ℝ φ z))
          (spaceTimeDirection (fderiv ℝ φ z)) ≤ 0)
    (hg : HasLogGrowth v) (M : ℝ → E × ℝ → ℝ)
    (hM : ∀ r z, M r z = sInf (Set.range fun w : E =>
      v (w, z.2 - r) + ‖w - z.1‖ ^ 2 / (2 * r)))
    (x : E) (t eps : ℝ) (heps : 0 < eps) :
    v (x, t) + M (2 * eps) (x, t) ≤ 2 * M eps (x, t) := by
  let vr : E × ℝ → ℝ := fun z => -v (z.1, -z.2)
  have hneg : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
      (fun z => -v z) := by
    apply dirSubsolution_neg_iff.mpr
    intro z _ φ hφ heq hlower
    exact hsuper z φ hφ heq hlower
  have hsub' := dirSubsolution_affine_pullback hneg (timeReflection (E := E)) 0
  simp only [add_zero, Set.preimage_univ, timeReflection_direction] at hsub'
  have hsub : IsDirSubsolution spaceTimeDirection Set.univ vr := by
    apply (dirSubsolution_smul_direction_iff (ξ := spaceTimeDirection (E := E))
      (fun _ => (-1 : ℝ)) (fun _ => by norm_num)).mp
    simpa only [neg_one_smul, timeReflection_apply, vr] using hsub'
  have hvc : Continuous vr := (hc.comp (by fun_prop)).neg
  have hgr : HasLogGrowth vr := hg.time_reverse_neg
  let Q : ℝ → E × ℝ → ℝ := fun r z => forwardEnvelope vr z.1 z.2 r
  have hcont := forward_continuity E vr Q hvc hgr (fun _ _ => rfl)
  have hatt : ∀ (x : E) (t r : ℝ), 0 < r → ∃ y : E,
      Q r (x, t) = vr (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) ∧
      ∀ w : E, vr (w, t + r) - ‖w - x‖ ^ 2 / (2 * r) ≤ Q r (x, t) := by
    intro x t r hr
    obtain ⟨y, hy⟩ := forwardEnvelope_attained hgr.quartic hvc x t r hr
    exact ⟨y, hy, fun w => le_forwardEnvelope hgr.quartic hvc x w t r hr⟩
  have hforward := forward_slopes E vr spaceTimeDirection Q (fun _ => rfl) hvc
    (fun z φ hφ heq hu => hsub z (Set.mem_univ z) φ hφ heq hu) hcont hatt
  have hval (r : ℝ) : forwardEnvelope vr x (-t) r = -M r (x, t) := by
    rw [forwardEnvelope, hM]
    change sSup (Set.range fun w : E => -v (w, -(-t + r)) - ‖w - x‖ ^ 2 / (2 * r)) = _
    rw [show -(-t + r) = t - r by ring]
    rw [← Real.sSup_neg]
    congr 1
    ext a
    simp only [Set.mem_range, Set.mem_neg]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      linarith only [hw]
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      linarith only [hw]
  have hs := hforward x (-t) eps (2 * eps) heps (by linarith)
  change (forwardEnvelope vr x (-t) eps - vr (x, -t)) / eps ≤
    (forwardEnvelope vr x (-t) (2 * eps) - vr (x, -t)) / (2 * eps) at hs
  rw [hval eps, hval (2 * eps)] at hs
  simp only [vr, neg_neg] at hs
  have hh := (div_le_div_iff₀ heps (by positivity : 0 < 2 * eps)).mp hs
  apply (mul_le_mul_iff_left₀ heps).mp
  nlinarith only [hh]

end Submission.Obl.iharm_step_drift_from_optimizers
