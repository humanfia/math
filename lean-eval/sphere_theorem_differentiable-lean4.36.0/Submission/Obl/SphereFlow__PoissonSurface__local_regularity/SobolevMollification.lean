import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.EllipticBootstrap
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.SobolevLimit

open Set MeasureTheory
open scoped Pointwise

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

/-- A scalar weak partial commutes with convolution. -/
theorem HasWeakPartial.mollify_eq {f g K : R2 → ℝ} {i : Fin 2}
    (h : HasWeakPartial f g i) (hf : LocallyIntegrable f volume)
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K) :
    pderiv i (mollify volume K f) = mollify volume K g := by
  funext x
  have htest : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => K (x-y)) :=
    hK.comp (contDiff_const.sub contDiff_id)
  have htestc := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hder (y : R2) : pderiv i (fun z => K (x-z)) y = -pderiv i K (x-y) := by
    change fderiv ℝ (K ∘ (fun z : R2 => x-z)) y (eb i) = _
    rw [((hK.differentiable (by simp) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).fderiv]
    simp [pderiv, B1.pd]
  have hh := h _ htest htestc
  simp_rw [hder, mul_neg, integral_neg] at hh
  change fderiv ℝ (mollify volume K f) x (eb i) = _
  rw [fderiv_mollify hK hKc hf]
  exact neg_injective hh

theorem CompactSobolev.mollify_word {n : ℕ} {f : R2 → ℝ}
    (hf : CompactSobolev n f) (wd : Fin n → Fin 2) :
    ∃ g : R2 → ℝ, CompactSobolev 0 g ∧ ∀ K : R2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) K → HasCompactSupport K →
      B1.dw wd (mollify volume K f) = mollify volume K g := by
  induction n generalizing f with
  | zero => exact ⟨f, hf, fun K hK hKc => B1.dw_zero wd _⟩
  | succ n ih =>
    obtain ⟨g, hg, hgS⟩ := hf.2 (wd 0)
    obtain ⟨h, hh, heq⟩ := ih hgS (Fin.tail wd)
    refine ⟨h, hh, fun K hK hKc => ?_⟩
    have hs := contDiff_mollify hK hKc hf.locallyIntegrable
    have hd : B1.dw wd (mollify volume K f) =
        B1.dw (Fin.tail wd) (pderiv (wd 0) (mollify volume K f)) := by
      funext x
      conv_lhs => rw [← Fin.cons_self_tail wd]
      rw [B1.dw_cons hs.contDiffAt]
      exact (B1.dw_pd_comm isOpen_univ hs.contDiffOn (eb (wd 0)) (Fin.tail wd) x (mem_univ x)).symm
    rw [hd, hg.mollify_eq hf.locallyIntegrable hK hKc, heq K hK hKc]

theorem CompactSobolev.mollify_hs2_bound {n : ℕ} {f : R2 → ℝ}
    (hf : CompactSobolev n f) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → ∫ x, hs2 n (mollify volume (mollA ε) f) x ≤ B := by
  classical
  choose g hg heq using hf.mollify_word
  refine ⟨∑ wd : Fin n → Fin 2, ∫ x, g wd x ^ 2, fun ε hε => ?_⟩
  have hm (wd : Fin n → Fin 2) := mollify_memLp_and_sq_le (mollA_smooth ε).continuous
    (mollA_hcs hε) (mollA_nonneg ε) (hg wd).memLp
  have hd (wd : Fin n → Fin 2) : B1.dw wd (mollify volume (mollA ε) f) =
      mollify volume (mollA ε) (g wd) := heq wd _ (mollA_smooth ε) (mollA_hcs hε)
  change (∫ x, ∑ wd : Fin n → Fin 2, B1.dw wd (mollify volume (mollA ε) f) x ^ 2) ≤ _
  simp_rw [hd]
  rw [integral_finsetSum _ (fun wd _ => (hm wd).1.integrable_sq)]
  apply Finset.sum_le_sum
  intro wd hwd
  simpa only [mollA_integral hε, one_pow, one_mul] using (hm wd).2

theorem CompactSobolev.mollify_Nm_bound {n : ℕ} {f : R2 → ℝ}
    (hf : CompactSobolev n f) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → CA.Nm n (mollify volume (mollA ε) f) ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B, hB⟩ := hf.mollify_hs2_bound
    refine ⟨B, fun ε hε => ?_⟩
    simpa [CA.Nm] using hB ε hε
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih hf.lower
    obtain ⟨C, hC⟩ := hf.mollify_hs2_bound
    refine ⟨B+C, fun ε hε => ?_⟩
    rw [CA.Nm_succ]
    exact add_le_add (hB ε hε) (hC ε hε)

set_option maxHeartbeats 20000000 in
theorem mollify_support_in_compact {f : R2 → ℝ} (hfc : HasCompactSupport f) :
    ∃ K : Set R2, IsCompact K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      tsupport (mollify volume (mollA ε) f) ⊆ K := by
  refine ⟨tsupport f + Metric.closedBall 0 1, IsCompact.add hfc (isCompact_closedBall 0 1), ?_⟩
  intro ε hε hε1
  apply closure_minimal _ (IsCompact.add hfc (isCompact_closedBall 0 1)).isClosed
  change Function.support (convolution f (mollA ε) (ContinuousLinearMap.mul ℝ ℝ) volume) ⊆ _
  apply (support_convolution_subset (μ := volume) (ContinuousLinearMap.mul ℝ ℝ)).trans
  exact add_subset_add (subset_tsupport f)
    ((subset_tsupport _).trans ((mollA_tsupport hε).trans (Metric.closedBall_subset_closedBall hε1)))

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
