import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_constant_slope_comparison.MemberGrowth
import Submission.Obl.iharm_constant_slope_comparison.Comparison
import Submission.Obl.iharm_constant_slope_comparison.Reflection
set_option linter.unusedVariables false

/-!
# `Submission.iharm_constant_slope_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_constant_slope_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_constant_slope_comparison/`
belong to this obligation.
-/

theorem Submission.iharm_constant_slope_comparison : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → ∀ (v : E × ℝ → ℝ) (b : E) (B : ℝ), A v → (∀ r : ℝ, 0 < r → P r v (b, 0) - v (b, 0) = B * r ∧ v (b, 0) - M r v (b, 0) = B * r) → (∀ (x y : E) (t r : ℝ), 0 < r → v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r)) ∧ (∀ r : ℝ, 0 < r → ∃ y : E, v (y, r) = v (b, 0) + B * r + ‖y - b‖ ^ 2 / (2 * r)) ∧ (∀ r : ℝ, 0 < r → ∃ y : E, v (y, -r) = v (b, 0) - B * r - ‖y - b‖ ^ 2 / (2 * r)) := by
  intro E _ _ _ C0 A d P M hd hA hP hM hGrowth v b B hv hconst
  let hg : Submission.Obl.iharm_constant_slope_comparison.HasLogGrowth v :=
    Submission.Obl.iharm_constant_slope_comparison.member_growth E C0 A d hd hA hGrowth v hv
  have hv' : Submission.Obl.iharm_constant_slope_comparison.Admissible C0 v := by
    simpa only [Submission.Obl.iharm_constant_slope_comparison.Admissible,
      Submission.Obl.iharm_constant_slope_comparison.HasFits,
      Submission.Obl.iharm_constant_slope_comparison.spaceTimeDirection, hd] using (hA v).mp hv
  have hPeq (r : ℝ) : P r v (b, 0) =
      Submission.Obl.iharm_constant_slope_comparison.forwardEnvelope v b 0 r := by
    rw [hP]
    rfl
  have hMeq (r : ℝ) : M r v (b, 0) =
      Submission.Obl.iharm_constant_slope_comparison.backwardEnvelope v b 0 r := by
    rw [hM]
    rfl
  have hcone : ∀ (y : E) (s : ℝ), 0 < s →
      v (y, s) ≤ v (b, 0) + B * s + ‖y - b‖ ^ 2 / (2 * s) := by
    intro y s hs
    have hh := Submission.Obl.iharm_constant_slope_comparison.le_forwardEnvelope
      hg.quartic hv'.1 b y 0 s hs
    have hcs := (hconst s hs).1
    rw [hPeq] at hcs
    simp only [zero_add] at hh
    linarith only [hh, hcs]
  have hback : ∀ (y : E) (s : ℝ), 0 < s →
      -v (y, -s) ≤ -v (b, 0) + B * s + ‖y - b‖ ^ 2 / (2 * s) := by
    intro y s hs
    have hh := Submission.Obl.iharm_constant_slope_comparison.backwardEnvelope_le
      hg.quartic hv'.1 b y 0 s hs
    have hcs := (hconst s hs).2
    rw [hMeq] at hcs
    simp only [zero_sub] at hh
    linarith only [hh, hcs]
  have hpos := Submission.Obl.iharm_constant_slope_comparison.directed_comparison_of_future_cone
    hg.quartic hv'.1
    (Submission.Obl.iharm_constant_slope_comparison.admissible_forward_monotone hv' hg)
    b B (v (b, 0)) hcone
  have hplus := Submission.Obl.iharm_constant_slope_comparison.directed_comparison_extend_zero
    hv'.1 B hpos
  let w : E × ℝ → ℝ := fun z => -v (z.1, -z.2)
  have hw : Submission.Obl.iharm_constant_slope_comparison.Admissible C0 w :=
    Submission.Obl.iharm_constant_slope_comparison.admissible_time_reverse_neg hv'
  have hwg : Submission.Obl.iharm_constant_slope_comparison.HasLogGrowth w := hg.time_reverse_neg
  have hwpos := Submission.Obl.iharm_constant_slope_comparison.directed_comparison_of_future_cone
    hwg.quartic hw.1
    (Submission.Obl.iharm_constant_slope_comparison.admissible_forward_monotone hw hwg)
    b B (-v (b, 0)) hback
  have hwplus := Submission.Obl.iharm_constant_slope_comparison.directed_comparison_extend_zero
    hw.1 B hwpos
  have hminus : ∀ (x y : E) (t r : ℝ), t + r ≤ 0 → 0 < r →
      v (y, t + r) - v (x, t) ≤ B * r + ‖y - x‖ ^ 2 / (2 * r) := by
    intro x y t r htr hr
    have hh := hwplus y x (-(t + r)) r (by linarith only [htr]) hr
    rw [show -(t + r) + r = -t by ring] at hh
    simpa only [w, neg_neg, neg_sub_neg, norm_sub_rev] using hh
  refine ⟨Submission.Obl.iharm_constant_slope_comparison.directed_comparison_join B hplus hminus, ?_, ?_⟩
  · intro r hr
    obtain ⟨y, hy⟩ := Submission.Obl.iharm_constant_slope_comparison.forwardEnvelope_attained
      hg.quartic hv'.1 b 0 r hr
    have hh := (hconst r hr).1
    rw [hPeq, hy] at hh
    simp only [zero_add] at hh
    exact ⟨y, by linarith only [hh]⟩
  · intro r hr
    obtain ⟨y, hy⟩ := Submission.Obl.iharm_constant_slope_comparison.backwardEnvelope_attained
      hg.quartic hv'.1 b 0 r hr
    have hh := (hconst r hr).2
    rw [hMeq, hy] at hh
    simp only [zero_sub] at hh
    exact ⟨y, by linarith only [hh]⟩
