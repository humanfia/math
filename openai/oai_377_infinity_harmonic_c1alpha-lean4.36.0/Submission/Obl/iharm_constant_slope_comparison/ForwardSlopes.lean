import Submission.Obl.iharm_constant_slope_comparison.LiftedTest
import Submission.Obl.iharm_constant_slope_comparison.ScalarSlope

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

lemma forward_slopes : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E × ℝ → ℝ) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P : ℝ → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → Continuous v → (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → (∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → (∀ (x : E) (t : ℝ), ContinuousOn (fun r : ℝ => if r = 0 then v (x, t) else P r (x, t)) (Set.Ici 0)) → (∀ (x : E) (t r : ℝ), 0 < r → ∃ y : E, P r (x, t) = v (y, t + r) - ‖y - x‖ ^ 2 / (2 * r) ∧ ∀ z : E, v (z, t + r) - ‖z - x‖ ^ 2 / (2 * r) ≤ P r (x, t)) → ∀ (x : E) (t r R : ℝ), 0 < r → r ≤ R → (P r (x, t) - v (x, t)) / r ≤ (P R (x, t) - v (x, t)) / R := by
  intro E _ _ _ v d P hd hc hsub hcont hatt x t r R hr hrR
  let g : ℝ → ℝ := fun s => if s = 0 then v (x, t) else P s (x, t)
  have htests : ∀ z : ℝ, 0 < z → ∀ a b c : ℝ,
      a + b * z + c * z ^ 2 = g z →
      (∀ᶠ s : ℝ in 𝓝 z, g s ≤ a + b * s + c * s ^ 2) → 0 ≤ c := by
    intro z hz a b c heq hupper
    obtain ⟨y, hy, hdom⟩ := hatt x t z hz
    have hφ : ContDiffAt ℝ 2 (liftedQuadratic a b c x t) (y, t + z) :=
      liftedQuadratic_contDiffAt a b c x t (y, t + z) (by simpa using hz.ne')
    have hpoly : a + b * z + c * z ^ 2 = P z (x, t) := by
      simpa only [g, if_neg hz.ne'] using heq
    have htouch : liftedQuadratic a b c x t (y, t + z) = v (y, t + z) := by
      dsimp [liftedQuadratic]
      rw [add_sub_cancel_left]
      linarith only [hy, hpoly]
    have hlen : Tendsto (fun w : E × ℝ => w.2 - t) (𝓝 (y, t + z)) (𝓝 z) := by
      have hcontinuous : Continuous (fun w : E × ℝ => w.2 - t) := by fun_prop
      simpa only [add_sub_cancel_left] using hcontinuous.tendsto (y, t + z)
    have hupperv : ∀ᶠ w : E × ℝ in 𝓝 (y, t + z),
        v w ≤ liftedQuadratic a b c x t w := by
      filter_upwards [hlen.eventually hupper, hlen.eventually (Ioi_mem_nhds hz)] with w hw hpos
      change 0 < w.2 - t at hpos
      have hh := (hatt x t (w.2 - t) hpos).choose_spec.2 w.1
      rw [show t + (w.2 - t) = w.2 by ring] at hh
      simp only [g, if_neg hpos.ne'] at hw
      dsimp [liftedQuadratic]
      change v (w.1, w.2) - ‖w.1 - x‖ ^ 2 / (2 * (w.2 - t)) ≤ P (w.2 - t) (x, t) at hh
      have hweta : v w = v (w.1, w.2) := by rw [Prod.mk.eta]
      rw [hweta]
      linarith only [hw, hh]
    have hh := hsub (y, t + z) (liftedQuadratic a b c x t) hφ htouch hupperv
    have hh' : 0 ≤ fderiv ℝ (fderiv ℝ (liftedQuadratic a b c x t)) (y, t + z)
        (spaceTimeDirection (fderiv ℝ (liftedQuadratic a b c x t) (y, t + z)))
        (spaceTimeDirection (fderiv ℝ (liftedQuadratic a b c x t) (y, t + z))) := by
      simpa only [hd, spaceTimeDirection] using hh
    rw [liftedQuadratic_hessian a b c x t (y, t + z) (by simpa using hz.ne')] at hh'
    linarith only [hh']
  have hh := slope_monotone_of_quadratic_tests (g := g) (hcont x t) htests r R hr hrR
  simpa only [g, if_neg hr.ne', if_neg (hr.trans_le hrR).ne', if_pos rfl] using hh

end Submission.Obl.iharm_constant_slope_comparison
