-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/DuhamelMap.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/Contraction.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/MildSolutionExistence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/DuhamelMap.lean ======
section



noncomputable section

open Set Filter Topology MeasureTheory

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

noncomputable def duhamel (S : BoundedC0Semigroup X) (u₀ : X)
    (F : ℝ → X) (t : ℝ) : X :=
  S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (F τ)

private noncomputable def duhamelKernelClipped (S : BoundedC0Semigroup X)
    (F : ℝ → X) (t τ : ℝ) : X :=
  S (max 0 (t - τ)) (F τ)

omit [CompleteSpace X] in
private lemma continuous_duhamelKernelClipped (S : BoundedC0Semigroup X)
    {F : ℝ → X} (hF : Continuous F) :
    Continuous (Function.uncurry (duhamelKernelClipped S F)) := by
  have h_inner : Continuous
      (fun p : ℝ × ℝ => (max 0 (p.1 - p.2), F p.2)) := by
    refine Continuous.prodMk ?_ (hF.comp continuous_snd)
    exact continuous_const.max (continuous_fst.sub continuous_snd)
  have h_maps : ∀ p : ℝ × ℝ,
      (max 0 (p.1 - p.2), F p.2) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
    intro p
    exact ⟨Set.mem_Ici.mpr (le_max_left _ _), Set.mem_univ _⟩
  have h_comp :=
    (S.continuousOn_uncurry).comp_continuous h_inner h_maps
  exact h_comp

omit [CompleteSpace X] in
theorem duhamel_zero (S : BoundedC0Semigroup X) (u₀ : X) (F : ℝ → X) :
    duhamel S u₀ F 0 = u₀ := by
  unfold duhamel
  rw [intervalIntegral.integral_same, add_zero]
  rw [S.apply_zero]
  rfl

omit [CompleteSpace X] in
theorem duhamel_integrable (S : BoundedC0Semigroup X) {F : ℝ → X}
    (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => S (t - τ) (F τ))
      MeasureTheory.volume 0 t := by
  have h_clip_cont :
      Continuous (fun τ : ℝ => duhamelKernelClipped S F t τ) :=
    (continuous_duhamelKernelClipped S hF).comp
      (continuous_const.prodMk continuous_id)
  have h_clip_ii :
      IntervalIntegrable (fun τ : ℝ => duhamelKernelClipped S F t τ)
        MeasureTheory.volume 0 t :=
    h_clip_cont.intervalIntegrable 0 t
  refine h_clip_ii.congr ?_
  intro τ hτ
  rw [Set.uIoc_of_le ht] at hτ
  have h_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
  change duhamelKernelClipped S F t τ = S (t - τ) (F τ)
  unfold duhamelKernelClipped
  rw [max_eq_right h_nn]

omit [CompleteSpace X] in
theorem duhamel_continuousOn (S : BoundedC0Semigroup X) (u₀ : X)
    {F : ℝ → X} (hF : Continuous F) :
    ContinuousOn (duhamel S u₀ F) (Set.Ici 0) := by
  have h_first_cont : ContinuousOn (fun t : ℝ => S t u₀) (Set.Ici 0) :=
    S.continuousOn_apply u₀
  have h_clip_eq : ∀ t : ℝ, 0 ≤ t →
      duhamel S u₀ F t =
        S t u₀ +
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ := by
    intro t ht
    unfold duhamel
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    have h_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    change S (t - τ) (F τ) = duhamelKernelClipped S F t τ
    unfold duhamelKernelClipped
    rw [max_eq_right h_nn]
  have h_int_cont :
      Continuous (fun t : ℝ =>
        ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (continuous_duhamelKernelClipped S hF) continuous_id
  intro t₀ ht₀
  have h_t₀_nn : 0 ≤ t₀ := Set.mem_Ici.mp ht₀
  have h_clipped_cont : ContinuousWithinAt
      (fun t : ℝ =>
        S t u₀ +
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ)
      (Set.Ici 0) t₀ := by
    have h1 := h_first_cont t₀ ht₀
    have h2 : ContinuousWithinAt
        (fun t : ℝ =>
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ)
        (Set.Ici 0) t₀ :=
      h_int_cont.continuousWithinAt
    exact h1.add h2
  apply h_clipped_cont.congr_of_eventuallyEq
  · rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, ?_⟩
    intro t ht
    exact h_clip_eq t (Set.mem_Ici.mp ht)
  · exact h_clip_eq t₀ h_t₀_nn

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/DuhamelMap.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/Contraction.lean ======
section



noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

noncomputable def nlDuhamel (S : BoundedC0Semigroup X) (u₀ : X)
    (N : X → X) (u : ℝ → X) (t : ℝ) : X :=
  duhamel S u₀ (fun τ => N (u τ)) t

omit [CompleteSpace X] in
theorem nlDuhamel_zero (S : BoundedC0Semigroup X) (u₀ : X) (N : X → X)
    (u : ℝ → X) : nlDuhamel S u₀ N u 0 = u₀ := by
  unfold nlDuhamel
  exact duhamel_zero S u₀ (fun τ => N (u τ))

omit [CompleteSpace X] in
theorem nlDuhamel_continuousOn (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {u : ℝ → X}
    (hu : Continuous u) :
    ContinuousOn (nlDuhamel S u₀ N u) (Set.Ici 0) := by
  unfold nlDuhamel
  exact duhamel_continuousOn S u₀ (hN.continuous.comp hu)

omit [CompleteSpace X] in
private lemma continuousOn_semigroup_apply (S : BoundedC0Semigroup X)
    {w : ℝ → X} (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun τ : ℝ => S (t - τ) (w τ)) (Set.uIcc 0 t) := by
  have h_inner : Continuous
      (fun τ : ℝ => (max 0 (t - τ), w τ)) := by
    refine Continuous.prodMk ?_ hw
    exact continuous_const.max (continuous_const.sub continuous_id)
  have h_maps : ∀ τ : ℝ,
      (max 0 (t - τ), w τ) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
    intro τ
    exact ⟨Set.mem_Ici.mpr (le_max_left _ _), Set.mem_univ _⟩
  have h_clip_cont : Continuous
      (fun τ : ℝ => S (max 0 (t - τ)) (w τ)) :=
    (S.continuousOn_uncurry).comp_continuous h_inner h_maps
  refine (h_clip_cont.continuousOn).congr ?_
  intro τ hτ
  rw [Set.uIcc_of_le ht] at hτ
  have h_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
  change S (t - τ) (w τ) = S (max 0 (t - τ)) (w τ)
  rw [max_eq_right h_nn]

omit [CompleteSpace X] in
private lemma intervalIntegrable_semigroup_apply (S : BoundedC0Semigroup X)
    {w : ℝ → X} (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => S (t - τ) (w τ))
      MeasureTheory.volume 0 t :=
  (continuousOn_semigroup_apply S hw ht).intervalIntegrable

omit [CompleteSpace X] in
theorem nlDuhamel_dist_le (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {u v : ℝ → X}
    (hu : Continuous u) (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t)
    {C : ℝ} (hC : ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖u τ - v τ‖ ≤ C) :
    ‖nlDuhamel S u₀ N u t - nlDuhamel S u₀ N v t‖ ≤ (L : ℝ) * t * C := by
  have hNu : Continuous (fun τ => N (u τ)) := hN.continuous.comp hu
  have hNv : Continuous (fun τ => N (v τ)) := hN.continuous.comp hv
  have h_diff_eq :
      nlDuhamel S u₀ N u t - nlDuhamel S u₀ N v t =
        (∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ))) -
          ∫ τ in (0 : ℝ)..t, S (t - τ) (N (v τ)) := by
    unfold nlDuhamel duhamel
    abel
  have hI_u : IntervalIntegrable (fun τ => S (t - τ) (N (u τ)))
      MeasureTheory.volume 0 t :=
    duhamel_integrable S hNu ht
  have hI_v : IntervalIntegrable (fun τ => S (t - τ) (N (v τ)))
      MeasureTheory.volume 0 t :=
    duhamel_integrable S hNv ht
  have h_one_integral :
      (∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ))) -
          (∫ τ in (0 : ℝ)..t, S (t - τ) (N (v τ))) =
        ∫ τ in (0 : ℝ)..t,
          (S (t - τ) (N (u τ)) - S (t - τ) (N (v τ))) :=
    (intervalIntegral.integral_sub hI_u hI_v).symm
  have h_integrand_eq :
      (∫ τ in (0 : ℝ)..t,
          (S (t - τ) (N (u τ)) - S (t - τ) (N (v τ)))) =
        ∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ) - N (v τ)) := by
    refine intervalIntegral.integral_congr ?_
    intro τ _
    change S (t - τ) (N (u τ)) - S (t - τ) (N (v τ)) =
      S (t - τ) (N (u τ) - N (v τ))
    rw [(S (t - τ)).map_sub]
  have hw_cont : Continuous (fun τ => N (u τ) - N (v τ)) :=
    hNu.sub hNv
  have h_norm_le :
      ‖∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ) - N (v τ))‖ ≤
        ∫ τ in (0 : ℝ)..t, ‖S (t - τ) (N (u τ) - N (v τ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht
  have h_cont_integrand :
      ContinuousOn (fun τ : ℝ => S (t - τ) (N (u τ) - N (v τ)))
        (Set.uIcc 0 t) :=
    continuousOn_semigroup_apply S hw_cont ht
  have hI_norm : IntervalIntegrable
      (fun τ => ‖S (t - τ) (N (u τ) - N (v τ))‖)
      MeasureTheory.volume 0 t :=
    h_cont_integrand.norm.intervalIntegrable
  have hI_const : IntervalIntegrable (fun _ : ℝ => (L : ℝ) * C)
      MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have h_pointwise : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖S (t - τ) (N (u τ) - N (v τ))‖ ≤ (L : ℝ) * C := by
    intro τ hτ
    obtain ⟨hτ0, hτt⟩ := hτ
    have h_t_sub_nn : 0 ≤ t - τ := sub_nonneg.mpr hτt
    have h_sg : ‖S (t - τ) (N (u τ) - N (v τ))‖ ≤
        ‖N (u τ) - N (v τ)‖ :=
      S.norm_apply_le h_t_sub_nn (N (u τ) - N (v τ))
    have h_lip : ‖N (u τ) - N (v τ)‖ ≤ (L : ℝ) * ‖u τ - v τ‖ := by
      have h_dist : dist (N (u τ)) (N (v τ)) ≤
          (L : ℝ) * dist (u τ) (v τ) := hN.dist_le_mul (u τ) (v τ)
      rwa [dist_eq_norm, dist_eq_norm] at h_dist
    have h_C : ‖u τ - v τ‖ ≤ C := hC τ ⟨hτ0, hτt⟩
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
    calc ‖S (t - τ) (N (u τ) - N (v τ))‖
        ≤ ‖N (u τ) - N (v τ)‖ := h_sg
      _ ≤ (L : ℝ) * ‖u τ - v τ‖ := h_lip
      _ ≤ (L : ℝ) * C := by
          exact mul_le_mul_of_nonneg_left h_C hL_nn
  have h_int_mono :
      (∫ τ in (0 : ℝ)..t, ‖S (t - τ) (N (u τ) - N (v τ))‖) ≤
        ∫ _ in (0 : ℝ)..t, (L : ℝ) * C :=
    intervalIntegral.integral_mono_on ht hI_norm hI_const h_pointwise
  have h_const_eval :
      (∫ _ in (0 : ℝ)..t, (L : ℝ) * C) = (L : ℝ) * C * t := by
    rw [intervalIntegral.integral_const]
    rw [sub_zero, smul_eq_mul, mul_comm]
  calc ‖nlDuhamel S u₀ N u t - nlDuhamel S u₀ N v t‖
      = ‖∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ) - N (v τ))‖ := by
        rw [h_diff_eq, h_one_integral, h_integrand_eq]
    _ ≤ ∫ τ in (0 : ℝ)..t, ‖S (t - τ) (N (u τ) - N (v τ))‖ :=
        h_norm_le
    _ ≤ ∫ _ in (0 : ℝ)..t, (L : ℝ) * C := h_int_mono
    _ = (L : ℝ) * C * t := h_const_eval
    _ = (L : ℝ) * t * C := by ring

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/Contraction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/MildSolutionExistence.lean ======
section



noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

instance instCompleteSpaceContinuousMapIcc {T : ℝ} :
    CompleteSpace C(↑(Set.Icc (0 : ℝ) T), X) :=
  (ContinuousMap.isometryEquivBoundedOfCompact
    (↑(Set.Icc (0 : ℝ) T)) X).completeSpace

private def pathOfCM {T : ℝ} (hT0 : (0 : ℝ) ≤ T)
    (u : C(↑(Set.Icc (0 : ℝ) T), X)) : ℝ → X :=
  Set.IccExtend hT0 u

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem continuous_pathOfCM {T : ℝ} (hT0 : (0 : ℝ) ≤ T)
    (u : C(↑(Set.Icc (0 : ℝ) T), X)) : Continuous (pathOfCM hT0 u) :=
  Continuous.Icc_extend' u.continuous

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem pathOfCM_apply_mem {T : ℝ} (hT0 : (0 : ℝ) ≤ T)
    (u : C(↑(Set.Icc (0 : ℝ) T), X)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) T) :
    pathOfCM hT0 u τ = u ⟨τ, hτ⟩ :=
  Set.IccExtend_of_mem hT0 u hτ

def duhamelCM (S : BoundedC0Semigroup X) (u₀ : X) {N : X → X} {L : ℝ≥0}
    (hN : LipschitzWith L N) {T : ℝ} (hT0 : (0 : ℝ) ≤ T) :
    C(↑(Set.Icc (0 : ℝ) T), X) → C(↑(Set.Icc (0 : ℝ) T), X) :=
  fun u =>
    ⟨fun t => nlDuhamel S u₀ N (pathOfCM hT0 u) t,
      by
        have h_on : ContinuousOn
            (nlDuhamel S u₀ N (pathOfCM hT0 u)) (Set.Ici 0) :=
          nlDuhamel_continuousOn S u₀ hN (continuous_pathOfCM hT0 u)
        have h_sub : Set.Icc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) :=
          Set.Icc_subset_Ici_self
        exact (h_on.mono h_sub).domRestrict⟩

omit [CompleteSpace X] in
@[simp]
theorem duhamelCM_apply (S : BoundedC0Semigroup X) (u₀ : X) {N : X → X}
    {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ} (hT0 : (0 : ℝ) ≤ T)
    (u : C(↑(Set.Icc (0 : ℝ) T), X)) (t : ↑(Set.Icc (0 : ℝ) T)) :
    duhamelCM S u₀ hN hT0 u t =
      nlDuhamel S u₀ N (pathOfCM hT0 u) (t : ℝ) :=
  rfl

omit [CompleteSpace X] in
private theorem duhamelCM_dist_apply_le (S : BoundedC0Semigroup X)
    (u₀ : X) {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ}
    (hT0 : (0 : ℝ) ≤ T) (u v : C(↑(Set.Icc (0 : ℝ) T), X))
    (t : ↑(Set.Icc (0 : ℝ) T)) :
    dist (duhamelCM S u₀ hN hT0 u t) (duhamelCM S u₀ hN hT0 v t) ≤
      (L : ℝ) * T * dist u v := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨ht0, htT⟩ := ht
  have h_forcing_bound : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖pathOfCM hT0 u τ - pathOfCM hT0 v τ‖ ≤ dist u v := by
    intro τ hτ
    have hτT : τ ∈ Set.Icc (0 : ℝ) T :=
      ⟨hτ.1, le_trans hτ.2 htT⟩
    rw [pathOfCM_apply_mem hT0 u hτT, pathOfCM_apply_mem hT0 v hτT,
      ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  have h_t_le :
      ‖nlDuhamel S u₀ N (pathOfCM hT0 u) t -
          nlDuhamel S u₀ N (pathOfCM hT0 v) t‖ ≤
        (L : ℝ) * t * dist u v :=
    nlDuhamel_dist_le S u₀ hN (continuous_pathOfCM hT0 u)
      (continuous_pathOfCM hT0 v) ht0 h_forcing_bound
  have h_dist_nn : (0 : ℝ) ≤ dist u v := dist_nonneg
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have h_mono : (L : ℝ) * t * dist u v ≤ (L : ℝ) * T * dist u v := by
    have : (L : ℝ) * t ≤ (L : ℝ) * T :=
      mul_le_mul_of_nonneg_left htT hL_nn
    exact mul_le_mul_of_nonneg_right this h_dist_nn
  calc dist (duhamelCM S u₀ hN hT0 u ⟨t, _⟩)
        (duhamelCM S u₀ hN hT0 v ⟨t, _⟩)
      = ‖nlDuhamel S u₀ N (pathOfCM hT0 u) t -
          nlDuhamel S u₀ N (pathOfCM hT0 v) t‖ := by
        rw [duhamelCM_apply, duhamelCM_apply, dist_eq_norm]
    _ ≤ (L : ℝ) * t * dist u v := h_t_le
    _ ≤ (L : ℝ) * T * dist u v := h_mono

omit [CompleteSpace X] in
private theorem duhamelCM_dist_le (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ}
    (hT0 : (0 : ℝ) ≤ T) (hTL_nn : (0 : ℝ) ≤ (L : ℝ) * T)
    (u v : C(↑(Set.Icc (0 : ℝ) T), X)) :
    dist (duhamelCM S u₀ hN hT0 u) (duhamelCM S u₀ hN hT0 v) ≤
      ((L : ℝ) * T) * dist u v := by
  refine (ContinuousMap.dist_le ?_).mpr ?_
  · exact mul_nonneg hTL_nn dist_nonneg
  · intro t
    exact duhamelCM_dist_apply_le S u₀ hN hT0 u v t

omit [CompleteSpace X] in
theorem duhamelCM_contractingWith (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ}
    (hT0 : (0 : ℝ) ≤ T) (hTL : (L : ℝ) * T < 1) :
    ContractingWith ⟨(L : ℝ) * T, mul_nonneg L.coe_nonneg hT0⟩
      (duhamelCM S u₀ hN hT0) := by
  have hTL_nn : (0 : ℝ) ≤ (L : ℝ) * T := mul_nonneg L.coe_nonneg hT0
  let q : ℝ≥0 := ⟨(L : ℝ) * T, hTL_nn⟩
  change ContractingWith q (duhamelCM S u₀ hN hT0)
  refine ⟨?_, ?_⟩
  · change (q : ℝ) < 1
    exact hTL
  · refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    have h := duhamelCM_dist_le S u₀ hN hT0 hTL_nn u v
    change dist (duhamelCM S u₀ hN hT0 u) (duhamelCM S u₀ hN hT0 v) ≤
      (q : ℝ) * dist u v
    exact h

theorem semilinear_mild_solution_existence (S : BoundedC0Semigroup X)
    (u₀ : X) {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → X,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        u t = S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ)) := by
  set T : ℝ := 1 / ((L : ℝ) + 1) with hT_def
  have hLp1_pos : (0 : ℝ) < (L : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  have hT_pos : 0 < T := by
    rw [hT_def]
    positivity
  have hT0 : (0 : ℝ) ≤ T := le_of_lt hT_pos
  have hTL : (L : ℝ) * T < 1 := by
    rw [hT_def, mul_one_div, div_lt_one hLp1_pos]
    linarith
  have h_contr := duhamelCM_contractingWith S u₀ hN hT0 hTL
  have : Nonempty (↑(Set.Icc (0 : ℝ) T)) :=
    ⟨⟨0, Set.left_mem_Icc.mpr hT0⟩⟩
  set uStar : C(↑(Set.Icc (0 : ℝ) T), X) :=
    ContractingWith.fixedPoint (duhamelCM S u₀ hN hT0) h_contr
      with huStar_def
  have huStar_fix : duhamelCM S u₀ hN hT0 uStar = uStar :=
    (ContractingWith.fixedPoint_isFixedPt h_contr)
  refine ⟨T, hT_pos, pathOfCM hT0 uStar, ?_, ?_, ?_⟩
  · exact (continuous_pathOfCM hT0 uStar).continuousOn
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T :=
      Set.left_mem_Icc.mpr hT0
    rw [pathOfCM_apply_mem hT0 uStar h0_mem]
    have h_fix0 :
        (duhamelCM S u₀ hN hT0 uStar) ⟨0, h0_mem⟩ =
          uStar ⟨0, h0_mem⟩ := by
      rw [huStar_fix]
    rw [← h_fix0, duhamelCM_apply]
    exact nlDuhamel_zero S u₀ N (pathOfCM hT0 uStar)
  · intro t ht
    rw [pathOfCM_apply_mem hT0 uStar ht]
    have h_fixt :
        (duhamelCM S u₀ hN hT0 uStar) ⟨t, ht⟩ = uStar ⟨t, ht⟩ := by
      rw [huStar_fix]
    rw [← h_fixt, duhamelCM_apply]
    unfold nlDuhamel duhamel
    rfl

omit [CompleteSpace X] in
private theorem duhamel_congr (S : BoundedC0Semigroup X) (u₀ : X)
    {F₁ F₂ : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hF : Set.EqOn F₁ F₂ (Set.Icc 0 t)) :
    duhamel S u₀ F₁ t = duhamel S u₀ F₂ t := by
  unfold duhamel
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro τ hτ
  rw [Set.uIcc_of_le ht] at hτ
  change S (t - τ) (F₁ τ) = S (t - τ) (F₂ τ)
  rw [hF hτ]

omit [CompleteSpace X] in
private theorem nlDuhamel_congr (S : BoundedC0Semigroup X) (u₀ : X)
    (N : X → X) {u₁ u₂ : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hu : Set.EqOn u₁ u₂ (Set.Icc 0 t)) :
    nlDuhamel S u₀ N u₁ t = nlDuhamel S u₀ N u₂ t := by
  unfold nlDuhamel
  refine duhamel_congr S u₀ ht ?_
  intro τ hτ
  change N (u₁ τ) = N (u₂ τ)
  rw [hu hτ]

omit [CompleteSpace X] in
private theorem isFixedPt_of_duhamel_solution (S : BoundedC0Semigroup X)
    (u₀ : X) {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ}
    (hT0 : (0 : ℝ) ≤ T) {u : ℝ → X}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ))) :
    duhamelCM S u₀ hN hT0 ⟨_, hu.domRestrict⟩ = ⟨_, hu.domRestrict⟩ := by
  ext t
  obtain ⟨t, ht⟩ := t
  have h_eqOn : Set.EqOn
      (pathOfCM hT0 (⟨_, hu.domRestrict⟩ : C(↑(Set.Icc (0 : ℝ) T), X)))
      u (Set.Icc 0 t) := by
    intro τ hτ
    have hτT : τ ∈ Set.Icc (0 : ℝ) T :=
      ⟨hτ.1, le_trans hτ.2 ht.2⟩
    rw [pathOfCM_apply_mem hT0 _ hτT]
    rfl
  rw [duhamelCM_apply]
  have h_congr :
      nlDuhamel S u₀ N
          (pathOfCM hT0 (⟨_, hu.domRestrict⟩ : C(↑(Set.Icc (0 : ℝ) T), X)))
          t =
        nlDuhamel S u₀ N u t :=
    nlDuhamel_congr S u₀ N ht.1 h_eqOn
  rw [h_congr]
  change nlDuhamel S u₀ N u t = u t
  unfold nlDuhamel duhamel
  rw [hu_eq t ht]

theorem semilinear_mild_solution_unique (S : BoundedC0Semigroup X) (u₀ : X)
    {N : X → X} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ} (hT : 0 < T)
    (hTL : (L : ℝ) * T < 1) {u v : ℝ → X}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (N (u τ)))
    (hv_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      v t = S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (N (v τ))) :
    Set.EqOn u v (Set.Icc 0 T) := by
  have hT0 : (0 : ℝ) ≤ T := le_of_lt hT
  have h_contr := duhamelCM_contractingWith S u₀ hN hT0 hTL
  have : Nonempty (↑(Set.Icc (0 : ℝ) T)) :=
    ⟨⟨0, Set.left_mem_Icc.mpr hT0⟩⟩
  have hu_fix :
      duhamelCM S u₀ hN hT0 ⟨_, hu.domRestrict⟩ = ⟨_, hu.domRestrict⟩ :=
    isFixedPt_of_duhamel_solution S u₀ hN hT0 hu hu_eq
  have hv_fix :
      duhamelCM S u₀ hN hT0 ⟨_, hv.domRestrict⟩ = ⟨_, hv.domRestrict⟩ :=
    isFixedPt_of_duhamel_solution S u₀ hN hT0 hv hv_eq
  have h_eq :
      (⟨_, hu.domRestrict⟩ : C(↑(Set.Icc (0 : ℝ) T), X)) =
        ⟨_, hv.domRestrict⟩ := by
    rw [ContractingWith.fixedPoint_unique h_contr hu_fix,
      ContractingWith.fixedPoint_unique h_contr hv_fix]
  intro t ht
  have h_ap := ContinuousMap.congr_fun h_eq ⟨t, ht⟩
  simpa using h_ap

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/Semigroup/MildSolutionExistence.lean ======
