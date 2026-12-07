import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.EuclidAux

/-!
# Auxiliary Euclidean estimates for `Sys/Euclid.lean`

`d`-dimensional version of `An/EuclidEst.lean` (o071).

Estimates for the convolution with the rescaled bump `mollA ε`: approximation of the identity
with rate (`kc_sub_sq_integral_le`), the Friedrichs commutator lemma (`friedrichs_aux`), and
bounds on the iterated derivatives of a mollified function (`kc_iteratedFDeriv_le`).
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Convolution

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.EuclidAux

variable {d : ℕ}

theorem kc_sub_sq_integral_le {ε : ℝ} (hε : 0 < ε) (g : Rn d → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    ∫ z, (kc (mollA ε) g z - g z) ^ 2 ≤ ε ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  set η : Rn d → ℝ := mollA ε with hηdef
  have hηc : Continuous η := (mollA_smooth ε).continuous
  have hηcs : HasCompactSupport η := mollA_hcs hε
  have hgc : Continuous g := hg.continuous
  have hη1 : ∫ y, η y = 1 := mollA_integral hε
  obtain ⟨R, hR0, hvan⟩ := exists_ball_vanish hc
  set Φ : Rn d → Rn d → ℝ := fun z u => η u * (g (z - u) - g z) ^ 2 with hΦdef
  have hΦc : Continuous (Function.uncurry Φ) :=
    (hηc.comp continuous_snd).mul (((hgc.comp (continuous_fst.sub continuous_snd)).sub
      (hgc.comp continuous_fst)).pow 2)
  have hΦcs : HasCompactSupport (Function.uncurry Φ) := by
    apply HasCompactSupport.intro (K := closedBall (0 : Rn d) (R + ε) ×ˢ closedBall (0 : Rn d) ε)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    rintro ⟨z, u⟩ hzu
    simp only [Function.uncurry_apply_pair, hΦdef]
    by_cases hu : u ∈ closedBall (0 : Rn d) ε
    · have hz : z ∉ closedBall (0 : Rn d) (R + ε) := fun hz => hzu ⟨hz, hu⟩
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      rw [mem_closedBall, dist_zero_right] at hu
      have h1 : g z = 0 := hvan z (by linarith)
      have h2 : g (z - u) = 0 := hvan _ (by have := norm_sub_norm_le z u; linarith)
      rw [h1, h2]; ring
    · have : η u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu (mollA_tsupport hε h))
      rw [this, zero_mul]
  have hΦi : Integrable (Function.uncurry Φ) (volume.prod volume) :=
    hΦc.integrable_of_hasCompactSupport hΦcs
  have hηzi : ∀ z, Integrable (fun y => η (z - y)) := fun z =>
    (hηc.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hcs_comp_sub hηcs z)
  have hpt : ∀ z, (kc η g z - g z) ^ 2 ≤ ∫ u, Φ z u := by
    intro z
    have e1 : kc η g z - g z = ∫ y, η (z - y) * (g y - g z) := by
      have i1 : Integrable (fun y => η (z - y) * g y) := integrable_kmul hηc hηcs hgc z
      have i2 : Integrable (fun y => η (z - y) * g z) := (hηzi z).mul_const _
      simp_rw [mul_sub]
      rw [integral_sub i1 i2, integral_mul_const, integral_sub_left_eq_self η volume z, hη1,
        one_mul]
      rfl
    have hw := wcs (μ := volume) (fun y => η (z - y)) (fun y => g y - g z)
      (fun y => mollA_nonneg _ _) (hηzi z)
      (integrable_kmul hηc hηcs (hgc.sub continuous_const) z)
      (integrable_kmul hηc hηcs ((hgc.sub continuous_const).pow 2) z)
    rw [integral_sub_left_eq_self η volume z, hη1, one_mul] at hw
    rw [e1]
    refine hw.trans (le_of_eq ?_)
    rw [← integral_sub_left_eq_self (fun y => η (z - y) * (g y - g z) ^ 2) volume z]
    simp only [hΦdef, sub_sub_cancel]
  have hInt : Integrable (fun z => ∫ u, Φ z u) := hΦi.integral_prod_left
  have hD0 : 0 ≤ ∫ z, ‖fderiv ℝ g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  calc ∫ z, (kc η g z - g z) ^ 2 ≤ ∫ z, ∫ u, Φ z u :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hInt
          (Eventually.of_forall hpt)
    _ = ∫ u, ∫ z, Φ z u := integral_integral_swap_of_hasCompactSupport hΦc hΦcs
    _ = ∫ u, η u * ∫ z, (g (z - u) - g z) ^ 2 := by
        congr 1
        ext u
        simp only [hΦdef]
        exact integral_const_mul _ _
    _ ≤ ∫ u, η u * (ε ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun u =>
            mul_nonneg (mollA_nonneg _ _) (integral_nonneg fun z => sq_nonneg _)
        · exact (hηc.integrable_of_hasCompactSupport hηcs).mul_const _
        · refine Eventually.of_forall fun u => ?_
          by_cases hu : u ∈ tsupport η
          · have hu' := mollA_tsupport hε hu
            rw [mem_closedBall, dist_zero_right] at hu'
            apply mul_le_mul_of_nonneg_left _ (mollA_nonneg _ _)
            refine (l2_translate g hg hc u).trans ?_
            apply mul_le_mul_of_nonneg_right _ hD0
            exact pow_le_pow_left₀ (norm_nonneg _) hu' 2
          · have : η u = 0 := image_eq_zero_of_notMem_tsupport hu
            simp [this]
    _ = ε ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by rw [integral_mul_const, hη1, one_mul]

theorem friedrichs_aux {ε : ℝ} (hε : 0 < ε) (c : Rn d → ℝ) (L : ℝ) (hc : ContDiff ℝ 1 c)
    (hL : ∀ z, ‖fderiv ℝ c z‖ ≤ L) (g : Rn d → ℝ) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : Rn d) :
    ∫ z, (c z * kc (mollA ε) (fun y => fderiv ℝ g y v) z -
        kc (mollA ε) (fun y => c y * fderiv ℝ g y v) z) ^ 2 ≤
      (Acst d + 1) ^ 2 * L ^ 2 * ‖v‖ ^ 2 * ∫ z, (g z) ^ 2 := by
  set η : Rn d → ℝ := mollA ε with hηdef
  set K : Rn d → ℝ := fK ε with hKdef
  have hηs : ContDiff ℝ ∞ η := mollA_smooth ε
  have hηc : Continuous η := hηs.continuous
  have hηcs : HasCompactSupport η := mollA_hcs hε
  have hηd : Differentiable ℝ η := hηs.differentiable (by simp)
  have hDηc : Continuous (fderiv ℝ η) := hηs.continuous_fderiv (by simp)
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hDcc : Continuous (fderiv ℝ c) := hc.continuous_fderiv (by simp)
  have hcc : Continuous c := hc.continuous
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hgcont : Continuous g := hg.continuous
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ z y, |c z - c y| ≤ L * ‖z - y‖ := by
    intro z y
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hcd x) (fun x _ => hL x)
      convex_univ (mem_univ y) (mem_univ z)
    simpa [Real.norm_eq_abs] using this
  have hgv : Continuous (fun y => fderiv ℝ g y v) := hDgc.clm_apply continuous_const
  have hgvcs : HasCompactSupport (fun y => fderiv ℝ g y v) := hgc.fderiv_apply ℝ v
  have hpt : ∀ z, |c z * kc η (fun y => fderiv ℝ g y v) z - kc η (fun y => c y * fderiv ℝ g y v) z|
      ≤ L * ‖v‖ * kc K (fun y => |g y|) z := by
    intro z
    set f : Rn d → ℝ := fun y => η (z - y) * (c z - c y) with hfdef
    set f' : Rn d → (Rn d →L[ℝ] ℝ) := fun y =>
      η (z - y) • (-(fderiv ℝ c y)) + (c z - c y) • (-(fderiv ℝ η (z - y))) with hf'def
    have hfc : Continuous f :=
      (hηc.comp (continuous_const.sub continuous_id)).mul (continuous_const.sub hcc)
    have hf' : ∀ y, HasFDerivAt f (f' y) y := by
      intro y
      have h1 : HasFDerivAt (fun y => η (z - y)) (-(fderiv ℝ η (z - y))) y := by
        have := (hηd (z - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub z)
        refine this.congr_fderiv ?_
        ext w; simp
      have h2 : HasFDerivAt (fun y => c z - c y) (-(fderiv ℝ c y)) y :=
        (hcd y).hasFDerivAt.const_sub (c z)
      exact h1.mul h2
    have hf'v : ∀ y, f' y v =
        η (z - y) * (-(fderiv ℝ c y v)) + (c z - c y) * (-(fderiv ℝ η (z - y) v)) := by
      intro y; simp [hf'def]
    have hf'vc : Continuous (fun y => f' y v) := by
      have : (fun y => f' y v) = fun y =>
          η (z - y) * (-(fderiv ℝ c y v)) + (c z - c y) * (-(fderiv ℝ η (z - y) v)) :=
        funext hf'v
      rw [this]
      exact ((hηc.comp (continuous_const.sub continuous_id)).mul
        (hDcc.clm_apply continuous_const).neg).add ((continuous_const.sub hcc).mul
        ((hDηc.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).neg)
    have e1 : c z * kc η (fun y => fderiv ℝ g y v) z - kc η (fun y => c y * fderiv ℝ g y v) z =
        ∫ y, f y * fderiv ℝ g y v := by
      have i1 : Integrable (fun y => η (z - y) * fderiv ℝ g y v) := integrable_kmul hηc hηcs hgv z
      have i2 : Integrable (fun y => η (z - y) * (c y * fderiv ℝ g y v)) :=
        integrable_kmul hηc hηcs (hcc.mul hgv) z
      simp only [kc]
      rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
      congr 1; ext y; simp only [hfdef]; ring
    have j1 : Integrable (fun y => (ContinuousLinearMap.mul ℝ ℝ) (f' y v) (g y)) := by
      simp only [ContinuousLinearMap.mul_apply']
      exact (hf'vc.mul hgcont).integrable_of_hasCompactSupport hgc.mul_left
    have j2 : Integrable (fun y => (ContinuousLinearMap.mul ℝ ℝ) (f y) (fderiv ℝ g y v)) := by
      simp only [ContinuousLinearMap.mul_apply']
      exact (hfc.mul hgv).integrable_of_hasCompactSupport hgvcs.mul_left
    have j3 : Integrable (fun y => (ContinuousLinearMap.mul ℝ ℝ) (f y) (g y)) := by
      simp only [ContinuousLinearMap.mul_apply']
      exact (hfc.mul hgcont).integrable_of_hasCompactSupport hgc.mul_left
    have e2 : ∫ y, f y * fderiv ℝ g y v = - ∫ y, f' y v * g y := by
      have := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := g) (g' := fderiv ℝ g)
        (v := v) (μ := volume) j1 j2 j3 (fun y _ => hf' y) (fun y _ => (hgd y).hasFDerivAt)
      simpa only [ContinuousLinearMap.mul_apply'] using this
    have hbd : ∀ y, |f' y v| ≤ L * ‖v‖ * K (z - y) := by
      intro y
      rw [hf'v]
      have a1 : |c z - c y| ≤ L * ‖z - y‖ := hlip z y
      have a2 : |fderiv ℝ η (z - y) v| ≤ ‖fderiv ℝ η (z - y)‖ * ‖v‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      have a3 : |fderiv ℝ c y v| ≤ L * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))
      have a4 : 0 ≤ η (z - y) := mollA_nonneg _ _
      calc |η (z - y) * (-(fderiv ℝ c y v)) + (c z - c y) * (-(fderiv ℝ η (z - y) v))|
          ≤ η (z - y) * |fderiv ℝ c y v| + |c z - c y| * |fderiv ℝ η (z - y) v| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg a4]
        _ ≤ η (z - y) * (L * ‖v‖) + (L * ‖z - y‖) * (‖fderiv ℝ η (z - y)‖ * ‖v‖) := by
            apply add_le_add (mul_le_mul_of_nonneg_left a3 a4)
            exact mul_le_mul a1 a2 (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _))
        _ = L * ‖v‖ * K (z - y) := by simp only [hKdef, fK, hηdef]; ring
    rw [e1, e2, abs_neg]
    have hbi : Integrable (fun y => L * ‖v‖ * (K (z - y) * |g y|)) :=
      (integrable_kmul (fK_continuous ε) (fK_hcs hε) hgcont.abs z).const_mul _
    calc |∫ y, f' y v * g y| ≤ ∫ y, L * ‖v‖ * (K (z - y) * |g y|) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hbi (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _)
      _ = L * ‖v‖ * kc K (fun y => |g y|) z := by rw [integral_const_mul]; rfl
  have hKc : Continuous K := fK_continuous ε
  have hKcs : HasCompactSupport K := fK_hcs hε
  have hgabs : HasCompactSupport (fun y => |g y|) := hgc.comp_left (g := abs) abs_zero
  have hbi : Integrable (fun z => (L * ‖v‖) ^ 2 * (kc K (fun y => |g y|) z) ^ 2) := by
    apply Integrable.const_mul
    exact ((kc_continuous hKc hKcs hgcont.abs).pow 2).integrable_of_hasCompactSupport
      (hcs_sq (kc_hasCompactSupport hKcs hgabs))
  calc ∫ z, (c z * kc η (fun y => fderiv ℝ g y v) z - kc η (fun y => c y * fderiv ℝ g y v) z) ^ 2
      ≤ ∫ z, (L * ‖v‖) ^ 2 * (kc K (fun y => |g y|) z) ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hbi
          (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
    _ = (L * ‖v‖) ^ 2 * ∫ z, (kc K (fun y => |g y|) z) ^ 2 := integral_const_mul _ _
    _ ≤ (L * ‖v‖) ^ 2 * ((∫ z, K z) ^ 2 * ∫ z, |g z| ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact integral_kc_sq_le (fK_nonneg ε) hKc hKcs hgcont.abs hgabs
    _ = (Acst d + 1) ^ 2 * L ^ 2 * ‖v‖ ^ 2 * ∫ z, (g z) ^ 2 := by
        rw [hKdef, integral_fK hε]
        simp only [sq_abs]
        ring

theorem integral_abs_le_of_tsupport {g : Rn d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {B R : ℝ} (hB : ∀ y, |g y| ≤ B) (hR : tsupport g ⊆ closedBall 0 R) :
    ∫ y, |g y| ≤ (volume (closedBall (0 : Rn d) 1)).toReal * (|R| + 1) ^ d * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : ∀ y, |g y| ≤ (closedBall (0 : Rn d) R).indicator (fun _ => B) y := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Rn d) R
    · rw [indicator_of_mem hy]; exact hB y
    · rw [indicator_of_notMem hy]
      have : g y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hR h))
      simp [this]
  have hi : Integrable ((closedBall (0 : Rn d) R).indicator (fun _ => B)) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R)).integrable_indicator
      measurableSet_closedBall
  have h2 : ∫ y, |g y| ≤ ∫ y, (closedBall (0 : Rn d) R).indicator (fun _ => B) y :=
    integral_mono (hg.abs.integrable_of_hasCompactSupport (hgc.comp_left (g := abs) abs_zero))
      hi h1
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at h2
  refine h2.trans ?_
  have hV0 : 0 ≤ (volume (closedBall (0 : Rn d) 1)).toReal := ENNReal.toReal_nonneg
  have hV : volume.real (closedBall (0 : Rn d) R) ≤
      (volume (closedBall (0 : Rn d) 1)).toReal * (|R| + 1) ^ d := by
    rcases lt_or_ge R 0 with hRneg | hRnn
    · rw [closedBall_eq_empty.2 hRneg]
      simp only [measureReal_empty]
      positivity
    · rw [Measure.addHaar_real_closedBall' volume 0 hRnn, finrank_euclideanSpace_fin,
        measureReal_def, mul_comm]
      have : R ^ d ≤ (|R| + 1) ^ d :=
        pow_le_pow_left₀ hRnn (by linarith [le_abs_self R]) d
      exact mul_le_mul_of_nonneg_left this hV0
  exact mul_le_mul_of_nonneg_right hV hB0

theorem kc_iteratedFDeriv_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∃ C : ℝ, ∀ (g : Rn d → ℝ),
    Continuous g → HasCompactSupport g → ∀ (B : ℝ), (∀ y, |g y| ≤ B) →
    ∀ (R : ℝ), tsupport g ⊆ Metric.closedBall 0 R → ∀ z,
    ‖iteratedFDeriv ℝ m (kc (mollA ε) g) z‖ ≤ C * (|R| + 1) ^ d * B := by
  obtain ⟨M, hM⟩ := ((mollA_smooth ε).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    ((mollA_hcs hε).iteratedFDeriv m)
  set Ls : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ with hLs
  refine ⟨‖Ls‖ * M * (volume (closedBall (0 : Rn d) 1)).toReal, ?_⟩
  intro g hg hgc B hB R hR z
  rw [kc_eq]
  have h1 := norm_iteratedFDeriv_conv_le m Ls (mollA ε)
    (mollA_smooth ε) (mollA_hcs hε) M hM g hg hgc z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h2 := integral_abs_le_of_tsupport hg hgc hB hR
  calc _ ≤ _ := h1
    _ ≤ ‖Ls‖ * M *
        ((volume (closedBall (0 : Rn d) 1)).toReal * (|R| + 1) ^ d * B) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.EuclidAux
