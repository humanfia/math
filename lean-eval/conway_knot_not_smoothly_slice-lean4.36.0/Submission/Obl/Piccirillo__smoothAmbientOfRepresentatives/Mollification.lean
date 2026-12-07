import Mathlib
import ChallengeDeps

open Function Set Filter Metric MeasureTheory ContinuousLinearMap
open LeanEval.KnotTheory
open scoped Topology Convolution

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

/-- A scalar projection of the curve has a positive lower bound on its secant slopes. -/
def ProjectionBound (f : ℝ → R3) (S : Set ℝ) (L : R3 →L[ℝ] ℝ) (m : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≤ v → m * (v - u) ≤ L (f v - f u)

theorem ProjectionBound.mono {f S T L m} (h : ProjectionBound f S L m) (hT : T ⊆ S) :
    ProjectionBound f T L m :=
  fun _ hu _ hv => h _ (hT hu) _ (hT hv)

/-- Smoothing only affects the real curve parameter. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℝ)) (f : ℝ → R3) : ℝ → R3 :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem mollify_smooth (φ : ContDiffBump (0 : ℝ)) {f : ℝ → R3} (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable

theorem mollify_reverse (φ : ContDiffBump (0 : ℝ)) (f : ℝ → R3) (s : ℝ) :
    mollify φ (fun y => f (-y)) s = mollify φ f (-s) := by
  simp only [mollify, convolution_lsmul]
  rw [← integral_neg_eq_self (fun t : ℝ => φ.normed volume t • f (-s - t))]
  simp only [φ.normed_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

theorem mollify_periodic (φ : ContDiffBump (0 : ℝ)) {f : ℝ → R3} {p : ℝ}
    (hf : Periodic f p) : Periodic (mollify φ f) p := by
  intro s
  simp only [mollify, convolution_lsmul, add_sub_right_comm s p]
  simp_rw [show ∀ u, f (u+p) = f u from hf]

private theorem convolution_param_continuous {T : Type*} [TopologicalSpace T] {k : ℝ → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k) {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) :
    Continuous (fun z : T × ℝ => (k ⋆[lsmul ℝ ℝ, volume] q z.1) z.2) := by
  let g (z : T × ℝ) (y : ℝ) := k y • q z.1 (z.2 - y)
  have hg : Continuous (uncurry g) :=
    (hk.comp continuous_snd).smul (hq.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).sub continuous_snd)))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := volume) (f := g)
    hc hg.continuousOn fun _ y _ hy => by simp [g, image_eq_zero_of_notMem_tsupport hy])

theorem mollify_param_continuous {T : Type*} [TopologicalSpace T] {q : T → ℝ → R3}
    (hq : Continuous (uncurry q)) (φ : ContDiffBump (0 : ℝ)) :
    Continuous (fun z : T × ℝ => mollify φ (q z.1) z.2) ∧
    Continuous (fun z : T × ℝ => deriv (mollify φ (q z.1)) z.2) := by
  refine ⟨convolution_param_continuous (φ.contDiff_normed (n := ⊤)).continuous φ.hasCompactSupport_normed hq, ?_⟩
  have hder (z : T × ℝ) : deriv (mollify φ (q z.1)) z.2 =
      (deriv (φ.normed volume) ⋆[lsmul ℝ ℝ, volume] q z.1) z.2 :=
    (φ.hasCompactSupport_normed.hasDerivAt_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      (hq.comp (.prodMk_right z.1)).locallyIntegrable _).deriv
  simp_rw [hder]
  exact convolution_param_continuous ((φ.contDiff_normed (n := ⊤)).continuous_deriv (by simp))
    φ.hasCompactSupport_normed.deriv hq

/-- A positive mollifier preserves the secant estimate on an interval shrunk by its support radius. -/
theorem ProjectionBound.mollify {f : ℝ → R3} {s R r : ℝ} {L : R3 →L[ℝ] ℝ} {m : ℝ}
    (h : ProjectionBound f (ball s R) L m) (hf : Continuous f) (φ : ContDiffBump (0 : ℝ))
    (hr : r + φ.rOut ≤ R) : ProjectionBound (mollify φ f) (ball s r) L m := by
  let k := φ.normed volume
  intro u hu v hv huv
  have hi (a : ℝ) : Integrable (fun y => k y • f (a - y)) :=
    (φ.hasCompactSupport_normed.convolutionExists_left _ (φ.contDiff_normed (n := ⊤)).continuous
      hf.locallyIntegrable a : ConvolutionExistsAt _ _ _ (lsmul ℝ ℝ) _)
  change m * (v - u) ≤ L ((∫ y, k y • f (v - y)) - ∫ y, k y • f (u - y))
  have hdiff : Integrable (fun y => k y • f (v - y) - k y • f (u - y)) := (hi v).sub (hi u)
  rw [← integral_sub (hi v) (hi u), ← L.integral_comp_comm hdiff]
  calc
    _ = ∫ y, k y * (m * (v - u)) := by simp [k, integral_mul_const, φ.integral_normed]
    _ ≤ _ := by
      apply integral_mono (φ.integrable_normed.mul_const _) (L.integrable_comp hdiff)
      intro y
      change k y * (m * (v - u)) ≤ L (k y • f (v - y) - k y • f (u - y))
      rw [← smul_sub, map_smul, smul_eq_mul]
      by_cases hy : k y = 0
      · simp [hy]
      · have hmem : y ∈ ball (0 : ℝ) φ.rOut := by
          rw [← φ.support_normed_eq (μ := volume)]; exact hy
        have step {a : ℝ} (ha : a ∈ ball s r) : a - y ∈ ball s R := by
          refine mem_ball.mpr <| (dist_triangle (a-y) a s).trans_lt ?_
          have he : dist (a-y) a = dist y 0 := by simp
          rw [he]
          linarith [mem_ball.mp ha, mem_ball.mp hmem]
        have hb := h _ (step hu) _ (step hv) (sub_le_sub_right huv _)
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
        simpa only [sub_sub_sub_cancel_right] using hb

theorem ProjectionBound.deriv_ne {f : ℝ → R3} {s r m : ℝ} {L : R3 →L[ℝ] ℝ}
    (h : ProjectionBound f (ball s r) L m) (hr : 0 < r) (hm : 0 < m)
    (hf : DifferentiableAt ℝ f s) : deriv f s ≠ 0 := by
  have hmono : MonotoneOn (fun a => L (f a) - m * a) (ball s r) := by
    intro u hu v hv huv
    have hb := h u hu v hv huv
    rw [map_sub] at hb
    linarith
  have hder : HasDerivAt (fun a => L (f a) - m * a) (L (deriv f s) - m * 1) s :=
    (L.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).sub
    ((hasDerivAt_id s).const_mul m)
  have hd := hmono.derivWithin_nonneg (x := s)
  rw [derivWithin_of_mem_nhds (ball_mem_nhds _ hr), hder.deriv] at hd
  intro he
  simp [he, hm.not_ge] at hd

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
