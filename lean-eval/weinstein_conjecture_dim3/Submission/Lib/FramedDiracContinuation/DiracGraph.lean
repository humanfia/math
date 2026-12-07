-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracNormal

/-! # Graph estimates for the smooth framed Dirac operator -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open MeasureTheory Set
open scoped Manifold ContDiff InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]

theorem integrable_pair (u v : Section I M) : Integrable (fun x => spinPair (u x) (v x)) μ :=
  ((spinPair.continuous.comp u.contMDiff.continuous).clm_apply v.contMDiff.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sq_l2 (u : Section I M) : ‖toL2 μ u‖ ^ 2 = ∫ x, spinPair (u x) (u x) ∂μ :=
  (real_inner_self_eq_norm_sq _).symm.trans (inner_toL2 μ u u)

theorem norm_of_fiber_bound (u v : Section I M) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, spinPair (u x) (u x) ≤ K^2 * spinPair (v x) (v x)) :
    ‖toL2 μ u‖ ≤ K * ‖toL2 μ v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow, sq_l2, sq_l2, ← integral_const_mul]
  exact integral_mono (integrable_pair μ u u) ((integrable_pair μ v v).const_mul _) h

private theorem fiber_norm_bounds (s : Spinor) :
    ‖s‖^2 ≤ spinPair s s ∧ spinPair s s ≤ 2 * ‖s‖^2 := by
  rw [spinPair_self, Prod.norm_def]
  rcases le_total ‖s.1‖ ‖s.2‖ with h | h
  · rw [max_eq_right h]
    have hl := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    constructor <;> linarith only [hl, sq_nonneg ‖s.1‖]
  · rw [max_eq_left h]
    have hl := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    constructor <;> linarith only [hl, sq_nonneg ‖s.2‖]

theorem norm_mult_bound (b : Coefficient I M) : ∃ K ≥ (0:ℝ), ∀ u : Section I M,
    ‖toL2 μ (mult b u)‖ ≤ K * ‖toL2 μ u‖ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn b.contMDiff.continuous.continuousOn
  let L := max 1 C
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  refine ⟨2*L,by positivity,fun u => norm_of_fiber_bound μ _ _ (by positivity) (fun x => ?_)⟩
  have hn : ‖b x (u x)‖ ≤ L*‖u x‖ := ((b x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x (mem_univ _)).trans (le_max_right _ _)) (norm_nonneg _))
  have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hn
  have hv := mul_le_mul_of_nonneg_left (fiber_norm_bounds (u x)).1 (sq_nonneg L)
  change spinPair (b x (u x)) (b x (u x)) ≤ _
  nlinarith only [(fiber_norm_bounds (b x (u x))).2,h2,hv,mul_nonneg (sq_nonneg L) (spinPair_nonneg (u x))]

variable [IsManifold I ∞ M] (f : Frame I M)

/-- A first-order operator is dominated by any bound for the test section
and its three first derivatives. -/
theorem order_bound {A : Operator I M} (h : A ∈ firstOrder f) (J : Section I M → ℝ)
    (hu : ∀ u : Section I M, ‖toL2 μ u‖ ≤ J u) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ (u : Section I M) (i : Fin 3), ‖toL2 μ (d f i u)‖ ≤ D*J u) :
    ∃ K ≥ (0:ℝ), ∀ u : Section I M, ‖toL2 μ (A u)‖ ≤ K*J u := by
  induction h using Submodule.span_induction with
  | mem A hA =>
    rcases hA with ⟨z,rfl⟩ | ⟨z,i,rfl⟩
    · obtain ⟨K,hK,hz⟩ := norm_mult_bound μ z
      exact ⟨K,hK,fun u => (hz u).trans (mul_le_mul_of_nonneg_left (hu u) hK)⟩
    · obtain ⟨C,hC,hz⟩ := norm_mult_bound μ z
      exact ⟨C*D,mul_nonneg hC hD,fun u => (hz (d f i u)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd u i) hC)⟩
  | zero => exact ⟨0,le_rfl,fun _ => by simp⟩
  | add A P _ _ hA hP =>
    obtain ⟨K,hK,ha⟩ := hA
    obtain ⟨L,hL,hp⟩ := hP
    refine ⟨K+L,add_nonneg hK hL,fun u => ?_⟩
    rw [LinearMap.add_apply,map_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add (ha _) (hp _))
  | smul t A _ hA =>
    obtain ⟨K,hK,ha⟩ := hA
    refine ⟨‖t‖*K,mul_nonneg (norm_nonneg _) hK,fun u => ?_⟩
    rw [LinearMap.smul_apply,map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha u) (norm_nonneg _)

end Submission.Lib.FramedDiracContinuation
