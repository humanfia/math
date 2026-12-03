import Submission.Obl.iharm_jensen_extremizing_sequence.ScalarRigidity

open Filter
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

open Submission.Lib.IHarmQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma temporal_quadratic_tests (P : E) (c : ℝ → ℝ)
    (hs : Solution (fun z : E × ℝ => inner ℝ P z.1 + c z.2))
    (A B D z : ℝ) (he : A * z ^ 2 + B * z + D = c z) :
    ((∀ᶠ s in 𝓝 z, c s ≤ A * s ^ 2 + B * s + D) → 0 ≤ A) ∧
    ((∀ᶠ s in 𝓝 z, A * s ^ 2 + B * s + D ≤ c s) → A ≤ 0) := by
  let T : (E × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  let L : (E × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ P).comp (ContinuousLinearMap.fst ℝ E ℝ) + B • T
  let Q : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ := (2 * A) • T.smulRight T
  let φ : E × ℝ → ℝ := bilinearTest D L Q 0
  have hφval (w : E × ℝ) : φ w = inner ℝ P w.1 + A * w.2 ^ 2 + B * w.2 + D := by
    simp [φ, bilinearTest, L, Q, T, innerSL_apply_apply]
    ring
  have hφ : ContDiffAt ℝ 2 φ (0, z) := (bilinearTest_contDiff D L Q 0).contDiffAt
  have htouch : φ (0, z) = inner ℝ P (0 : E) + c z := by
    rw [hφval]
    simpa only [Prod.fst, Prod.snd, inner_zero_right, zero_add] using he
  have hH : fderiv ℝ (fderiv ℝ φ) (0, z) (direction (fderiv ℝ φ (0, z)))
      (direction (fderiv ℝ φ (0, z))) = 2 * A := by
    rw [bilinearTest_hessian]
    simp [Q, T, direction]
  have h := hs (0, z) φ hφ htouch
  constructor
  · intro hu
    have hh : ∀ᶠ w in 𝓝 (0, z), inner ℝ P w.1 + c w.2 ≤ φ w := by
      filter_upwards [(continuous_snd.tendsto (0, z)).eventually hu] with w hw
      rw [hφval]
      linarith
    have hh' := h.1 hh
    rw [hH] at hh'
    linarith
  · intro hl
    have hh : ∀ᶠ w in 𝓝 (0, z), φ w ≤ inner ℝ P w.1 + c w.2 := by
      filter_upwards [(continuous_snd.tendsto (0, z)).eventually hl] with w hw
      rw [hφval]
      linarith
    have hh' := h.2 hh
    rw [hH] at hh'
    linarith

lemma temporal_affine (P : E) (c : ℝ → ℝ) (hc : Continuous c)
    (hs : Solution (fun z : E × ℝ => inner ℝ P z.1 + c z.2)) :
    ∃ q b : ℝ, ∀ t, c t = q * t + b :=
  affine_of_quadratic_tests c hc (temporal_quadratic_tests P c hs)

lemma affine_of_constant_spatial_slope {v : E × ℝ → ℝ} (hc : Continuous v)
    (hs : Solution v) (P : E)
    (hP : ∀ x t, v (x, t) = inner ℝ P x + v (0, t)) :
    ∃ (p : E) (q c : ℝ), ∀ x t, v (x, t) = inner ℝ p x + q * t + c := by
  have he : v = fun z : E × ℝ => inner ℝ P z.1 + v (0, z.2) :=
    funext fun z => hP z.1 z.2
  have hcont : Continuous (fun t : ℝ => v (0, t)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hsol : Solution (fun z : E × ℝ => inner ℝ P z.1 + v (0, z.2)) := he ▸ hs
  obtain ⟨q, c, ht⟩ := temporal_affine P (fun t => v (0, t)) hcont hsol
  refine ⟨P, q, c, fun x t => ?_⟩
  rw [hP, ht]
  ring

end Submission.Obl.iharm_jensen_extremizing_sequence
