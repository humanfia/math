import Submission.Port.RealIrreducible
import Submission.Seed.TauCeti.Analysis.Complex.Conformal.Rouche

/-! Elementary bookkeeping for zero counts `∑ᶠ z ∈ ball c R, analyticOrderNatAt f z` on a disc:
additivity for products, a single zero, a double zero `w ^ 2 * h w`, and two distinct zeros. -/

open Complex Function Metric Filter Topology Set

namespace Submission.Obl.localized_attachment_simple_root

section BallCount

variable {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}

lemma ballCount_support_finite (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    (ball c R ∩ Function.support fun z => analyticOrderNatAt f z).Finite := by
  refine Set.Finite.subset (MeromorphicOn.divisor_ball_support_finite hf.meromorphicOn) ?_
  rintro z ⟨hzb, hz⟩
  simp only [Function.mem_support, ne_eq] at hz ⊢
  rw [Submission.Seed.TauCeti.Contour.divisor_eq_analyticOrderNatAt
    (hf.mono ball_subset_closedBall).meromorphicOn (hf _ (ball_subset_closedBall hzb)) hzb]
  exact_mod_cast hz

lemma analyticOrderAt_ne_top_of_sphere (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hs : ∀ z ∈ sphere c R, f z ≠ 0) {z : ℂ} (hz : z ∈ closedBall c R) :
    analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw, hwne⟩ :=
    Submission.Seed.TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR hs
  exact hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected hw hz
    (by simp [(hf w hw).analyticOrderAt_eq_zero.2 hwne])

/-- Zero counts add over products. -/
theorem ballCount_mul (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (hfs : ∀ z ∈ sphere c R, f z ≠ 0) (hgs : ∀ z ∈ sphere c R, g z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w => f w * g w) z) =
      (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) + ∑ᶠ z ∈ ball c R, analyticOrderNatAt g z := by
  rw [← finsum_mem_add_distrib' (ballCount_support_finite hf) (ballCount_support_finite hg)]
  apply finsum_mem_congr rfl
  intro z hz
  have hzc := ball_subset_closedBall hz
  exact analyticOrderNatAt_mul (hf z hzc) (hg z hzc)
    (analyticOrderAt_ne_top_of_sphere hR hf hfs hzc)
    (analyticOrderAt_ne_top_of_sphere hR hg hgs hzc)

/-- A function with a single zero in the disc has its order there as zero count. -/
theorem ballCount_eq_single (hf : AnalyticOnNhd ℂ f (closedBall c R)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball c R) (hne : ∀ z ∈ ball c R, z ≠ z₀ → f z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) = analyticOrderNatAt f z₀ := by
  classical
  rw [finsum_eq_single (fun z => ∑ᶠ (_ : z ∈ ball c R), analyticOrderNatAt f z) z₀]
  · rw [finsum_eq_if, if_pos hz₀]
  · intro z hzne
    rw [finsum_eq_if]
    by_cases hz : z ∈ ball c R
    · rw [if_pos hz]
      simp [analyticOrderNatAt,
        (hf z (ball_subset_closedBall hz)).analyticOrderAt_eq_zero.2 (hne z hz hzne)]
    · rw [if_neg hz]

/-- A zero-free function has zero count `0`. -/
theorem ballCount_eq_zero (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt f z) = 0 :=
  Submission.Seed.TauCeti.finsum_analyticOrderNatAt_ball_eq_zero_of_forall_ne_zero
    (hf.mono ball_subset_closedBall) hne

lemma analyticOrderNatAt_sq_mul {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0) :
    analyticOrderNatAt (fun w => (w - z₀) ^ 2 * h w) z₀ = 2 := by
  have han : AnalyticAt ℂ (fun w => (w - z₀) ^ 2 * h w) z₀ :=
    ((analyticAt_id.sub analyticAt_const).pow 2).mul hh
  have h2 : analyticOrderAt (fun w => (w - z₀) ^ 2 * h w) z₀ = (2 : ℕ) := by
    rw [han.analyticOrderAt_eq_natCast]
    exact ⟨h, hh, h0, Filter.Eventually.of_forall fun w => by simp [smul_eq_mul]⟩
  simp [analyticOrderNatAt, h2]

/-- A double zero at the centre and no other zero: zero count `2`. -/
theorem ballCount_sq_mul {h : ℂ → ℂ} (hR : 0 < R) (hh : AnalyticOnNhd ℂ h (closedBall c R))
    (hne : ∀ z ∈ closedBall c R, h z ≠ 0) :
    (∑ᶠ z ∈ ball c R, analyticOrderNatAt (fun w => (w - c) ^ 2 * h w) z) = 2 := by
  have hf : AnalyticOnNhd ℂ (fun w => (w - c) ^ 2 * h w) (closedBall c R) := fun z hz =>
    ((analyticAt_id.sub analyticAt_const).pow 2).mul (hh z hz)
  rw [ballCount_eq_single hf (mem_ball_self hR)]
  · exact analyticOrderNatAt_sq_mul (hh c (mem_closedBall_self hR.le))
      (hne c (mem_closedBall_self hR.le))
  · intro z hz hzc
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hzc)) (hne z (ball_subset_closedBall hz))

/-- Two distinct zeros contribute their orders to the zero count. -/
theorem add_le_ballCount (hf : AnalyticOnNhd ℂ f (closedBall c R)) {x y : ℂ}
    (hx : x ∈ ball c R) (hy : y ∈ ball c R) (hxy : x ≠ y) :
    analyticOrderNatAt f x + analyticOrderNatAt f y ≤
      ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  classical
  set F : ℂ → ℕ := fun z => ∑ᶠ (_ : z ∈ ball c R), analyticOrderNatAt f z with hFdef
  have hFx : F x = analyticOrderNatAt f x := by simp only [F]; rw [finsum_eq_if, if_pos hx]
  have hFy : F y = analyticOrderNatAt f y := by simp only [F]; rw [finsum_eq_if, if_pos hy]
  have hfin : (Function.support F).Finite := by
    refine (ballCount_support_finite hf).subset ?_
    intro z hz
    simp only [F, Function.mem_support, ne_eq] at hz
    rw [finsum_eq_if] at hz
    by_cases hzb : z ∈ ball c R
    · rw [if_pos hzb] at hz
      exact ⟨hzb, hz⟩
    · rw [if_neg hzb] at hz
      exact absurd rfl hz
  have hsupp : Function.support F ⊆ ((hfin.toFinset ∪ {x, y} : Finset ℂ) : Set ℂ) := by
    intro z hz
    simp [hz]
  show analyticOrderNatAt f x + analyticOrderNatAt f y ≤ ∑ᶠ z, F z
  rw [finsum_eq_sum_of_support_subset F hsupp]
  calc analyticOrderNatAt f x + analyticOrderNatAt f y = ∑ z ∈ ({x, y} : Finset ℂ), F z := by
        rw [Finset.sum_pair hxy, hFx, hFy]
    _ ≤ ∑ z ∈ hfin.toFinset ∪ {x, y}, F z :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right

end BallCount

end Submission.Obl.localized_attachment_simple_root
