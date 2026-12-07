-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/CoproductDerivative.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderExistence.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/SuccessorExistence.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/ZerothOrderExistence.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/LinearMapSmoothness.lean, DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Solution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderSmoothness
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.LocallyConstant.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/CoproductDerivative.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section VariationalLinearMapCongr

variable {f : ℝ → E → E} {t₀ : ℝ}

theorem variationalLinearMapAt_congr_of_eqOn
    {α₁ α₂ : ℝ → E} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont_1 : ContinuousOn (fun t => fderiv ℝ (f t) (α₁ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd_1 : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₁ t)‖ ≤ M)
    (hA_cont_2 : ContinuousOn (fun t => fderiv ℝ (f t) (α₂ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd_2 : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₂ t)‖ ≤ M)
    (h_eq : EqOn α₁ α₂ (Icc (t₀ - T) (t₀ + T)))
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA_cont_1 hA_bd_1 ht
      = variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA_cont_2 hA_bd_2 ht := by
  apply ContinuousLinearMap.ext
  intro δ
  have h_solution_1 := variationalSolutionFun_isSolution hT hM hMT hA_cont_1 hA_bd_1 δ
  have h_solution_2 := variationalSolutionFun_isSolution hT hM hMT hA_cont_2 hA_bd_2 δ
  set y₂ : ℝ → E := variationalSolutionFun hT hM hMT hA_cont_2 hA_bd_2 δ
  have h_solution_2_as_1 : IsVariationalSolutionOn f α₁ δ t₀ y₂ (Icc (t₀ - T) (t₀ + T)) := by
    refine ⟨h_solution_2.initial, fun s hs => ?_⟩
    have h_dw := h_solution_2.hasDerivWithinAt s hs
    have hα_eq : α₁ s = α₂ s := h_eq hs
    rw [hα_eq]
    exact h_dw
  have h_eq_y := IsVariationalSolutionOn.unique_Icc hT hA_cont_1 h_solution_1 h_solution_2_as_1
  rw [variationalLinearMapAt_apply, variationalLinearMapAt_apply]
  exact h_eq_y ht

end VariationalLinearMapCongr

section CoproductHelper

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
private theorem fderiv_along_continuousOn
    {f : ℝ → E → E} {γ : ℝ → E} {K : Set ℝ}
    (hf : ContDiffOn ℝ 0 (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) Set.univ)
    (hγ : ContinuousOn γ K) :
    ContinuousOn (fun s : ℝ => fderiv ℝ (f s) (γ s)) K := by
  have hpair : ContinuousOn (fun s : ℝ => (s, γ s)) K :=
    continuousOn_id.prodMk hγ
  exact hf.continuousOn.comp hpair (fun _ _ => mem_univ _)

theorem exists_fderiv_eq_fromAugmentedFlow_coprod_timePieceFn
    [FiniteDimensional ℝ E]
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    (ht₀_a_Ioo : t₀ ∈ Ioo tmin_a tmax_a)
    (hR_aug_pos : (0 : ℝ) < (R_aug : ℝ)) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ)),
      ∀ q ∈ (Metric.ball x₀ (ρ : ℝ)) ×ˢ Set.Ioo (t₀ - T) (t₀ + T),
        fderiv ℝ Φ q = (fromAugmentedFlow aΦ q).coprod (timePieceFn f Φ q) := by
  classical
  set p₀ : E × (E →L[ℝ] E) := (x₀, ContinuousLinearMap.id ℝ E) with hp₀_def
  have ht₀_minus_tmin : 0 < t₀ - tmin := by linarith [ht₀_Ioo.1]
  have htmax_minus_t₀ : 0 < tmax - t₀ := by linarith [ht₀_Ioo.2]
  have ht₀_minus_tmin_a : 0 < t₀ - tmin_a := by linarith [ht₀_a_Ioo.1]
  have htmax_a_minus_t₀ : 0 < tmax_a - t₀ := by linarith [ht₀_a_Ioo.2]
  set T_outer : ℝ := min (min (t₀ - tmin) (tmax - t₀))
      (min (t₀ - tmin_a) (tmax_a - t₀)) / 2 with hT_outer_def
  have hT_outer_pos : 0 < T_outer := by
    rw [hT_outer_def]
    exact div_pos
      (lt_min (lt_min ht₀_minus_tmin htmax_minus_t₀)
        (lt_min ht₀_minus_tmin_a htmax_a_minus_t₀)) (by norm_num)
  have hT_outer_le_tmin_half : T_outer ≤ (t₀ - tmin) / 2 := by
    rw [hT_outer_def]
    have h1 : min (min (t₀ - tmin) (tmax - t₀)) (min (t₀ - tmin_a) (tmax_a - t₀))
        ≤ min (t₀ - tmin) (tmax - t₀) := min_le_left _ _
    have h2 : min (t₀ - tmin) (tmax - t₀) ≤ t₀ - tmin := min_le_left _ _
    linarith
  have hT_outer_le_tmax_half : T_outer ≤ (tmax - t₀) / 2 := by
    rw [hT_outer_def]
    have h1 : min (min (t₀ - tmin) (tmax - t₀)) (min (t₀ - tmin_a) (tmax_a - t₀))
        ≤ min (t₀ - tmin) (tmax - t₀) := min_le_left _ _
    have h2 : min (t₀ - tmin) (tmax - t₀) ≤ tmax - t₀ := min_le_right _ _
    linarith
  have hT_outer_le_tmin_a_half : T_outer ≤ (t₀ - tmin_a) / 2 := by
    rw [hT_outer_def]
    have h1 : min (min (t₀ - tmin) (tmax - t₀)) (min (t₀ - tmin_a) (tmax_a - t₀))
        ≤ min (t₀ - tmin_a) (tmax_a - t₀) := min_le_right _ _
    have h2 : min (t₀ - tmin_a) (tmax_a - t₀) ≤ t₀ - tmin_a := min_le_left _ _
    linarith
  have hT_outer_le_tmax_a_half : T_outer ≤ (tmax_a - t₀) / 2 := by
    rw [hT_outer_def]
    have h1 : min (min (t₀ - tmin) (tmax - t₀)) (min (t₀ - tmin_a) (tmax_a - t₀))
        ≤ min (t₀ - tmin_a) (tmax_a - t₀) := min_le_right _ _
    have h2 : min (t₀ - tmin_a) (tmax_a - t₀) ≤ tmax_a - t₀ := min_le_right _ _
    linarith
  have hsub_outer_orig : Icc (t₀ - T_outer) (t₀ + T_outer) ⊆ Icc tmin tmax :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_outer_aug : Icc (t₀ - T_outer) (t₀ + T_outer) ⊆ Icc tmin_a tmax_a :=
    Icc_subset_Icc (by linarith) (by linarith)
  set ρ_outer : ℝ := (r : ℝ) / 2 with hρ_outer_def
  have hρ_outer_pos : 0 < ρ_outer := by rw [hρ_outer_def]; linarith
  have hρ_outer_le_r : ρ_outer ≤ (r : ℝ) := by rw [hρ_outer_def]; linarith
  set R_aug_out : ℝ := (R_aug : ℝ) / 2 with hR_aug_out_def
  have hR_aug_out_pos : 0 < R_aug_out := by rw [hR_aug_out_def]; linarith
  have hR_aug_out_lt : R_aug_out < (R_aug : ℝ) := by rw [hR_aug_out_def]; linarith
  set Slab_a_outer : Set ((E × (E →L[ℝ] E)) × ℝ) :=
    closedBall p₀ R_aug_out ×ˢ Icc (t₀ - T_outer) (t₀ + T_outer) with hSlab_a_outer_def
  have hSlab_a_outer_compact : IsCompact Slab_a_outer :=
    (isCompact_closedBall (p₀ : E × (E →L[ℝ] E)) R_aug_out).prod isCompact_Icc
  have hSlab_a_outer_ne : Slab_a_outer.Nonempty :=
    ⟨(p₀, t₀), Metric.mem_closedBall_self (le_of_lt hR_aug_out_pos),
      ⟨by linarith, by linarith⟩⟩
  have hslab_aug_sub : closedBall p₀ R_aug_out ×ˢ Icc (t₀ - T_outer) (t₀ + T_outer)
      ⊆ closedBall p₀ (R_aug : ℝ) ×ˢ Icc tmin_a tmax_a := by
    exact Set.prod_mono (closedBall_subset_closedBall (le_of_lt hR_aug_out_lt))
      hsub_outer_aug
  have haΦ_cont_full : ContinuousOn aΦ
      (closedBall p₀ (R_aug : ℝ) ×ˢ Icc tmin_a tmax_a) := haΦ.continuousOn
  have haΦ_cont : ContinuousOn aΦ Slab_a_outer :=
    haΦ_cont_full.mono hslab_aug_sub
  have h_aΦ_norm_cont : ContinuousOn (fun q : (E × (E →L[ℝ] E)) × ℝ => ‖(aΦ q).1 - x₀‖)
      Slab_a_outer := by
    have h_fst_cont : ContinuousOn (fun q : (E × (E →L[ℝ] E)) × ℝ => (aΦ q).1) Slab_a_outer :=
      continuous_fst.continuousOn.comp haΦ_cont (fun _ _ => mem_univ _)
    have h_sub_cont : ContinuousOn (fun q : (E × (E →L[ℝ] E)) × ℝ => (aΦ q).1 - x₀)
        Slab_a_outer := h_fst_cont.sub continuousOn_const
    exact continuous_norm.comp_continuousOn h_sub_cont
  rcases hSlab_a_outer_compact.exists_isMaxOn hSlab_a_outer_ne h_aΦ_norm_cont
    with ⟨qmax_R, _, hqmax_R⟩
  set R_aΦ_image_pre : ℝ := ‖(aΦ qmax_R).1 - x₀‖ with hR_aΦ_image_pre_def
  have hR_aΦ_image_pre_nn : 0 ≤ R_aΦ_image_pre := norm_nonneg _
  have hR_aΦ_image_pre_bd : ∀ q ∈ Slab_a_outer, ‖(aΦ q).1 - x₀‖ ≤ R_aΦ_image_pre :=
    fun q hq => hqmax_R hq
  set Slab_Φ_outer : Set (E × ℝ) :=
    closedBall x₀ ρ_outer ×ˢ Icc (t₀ - T_outer) (t₀ + T_outer) with hSlab_Φ_outer_def
  have hSlab_Φ_outer_compact : IsCompact Slab_Φ_outer :=
    (isCompact_closedBall x₀ ρ_outer).prod isCompact_Icc
  have hSlab_Φ_outer_ne : Slab_Φ_outer.Nonempty :=
    ⟨(x₀, t₀), Metric.mem_closedBall_self (le_of_lt hρ_outer_pos),
      ⟨by linarith, by linarith⟩⟩
  have hSlab_Φ_outer_sub_orig : Slab_Φ_outer ⊆ closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax := by
    exact Set.prod_mono (closedBall_subset_closedBall hρ_outer_le_r) hsub_outer_orig
  have hΦ_cont_slab : ContinuousOn Φ Slab_Φ_outer := hΦ.continuousOn.mono hSlab_Φ_outer_sub_orig
  have h_Φ_norm_cont : ContinuousOn (fun p : E × ℝ => ‖Φ p - x₀‖) Slab_Φ_outer := by
    have h_sub_cont : ContinuousOn (fun p : E × ℝ => Φ p - x₀) Slab_Φ_outer :=
      hΦ_cont_slab.sub continuousOn_const
    exact continuous_norm.comp_continuousOn h_sub_cont
  rcases hSlab_Φ_outer_compact.exists_isMaxOn hSlab_Φ_outer_ne h_Φ_norm_cont
    with ⟨pmax_R, _, hpmax_R⟩
  set R_Φ_image_pre : ℝ := ‖Φ pmax_R - x₀‖ with hR_Φ_image_pre_def
  have hR_Φ_image_pre_nn : 0 ≤ R_Φ_image_pre := norm_nonneg _
  have hR_Φ_image_pre_bd : ∀ p ∈ Slab_Φ_outer, ‖Φ p - x₀‖ ≤ R_Φ_image_pre :=
    fun p hp => hpmax_R hp
  set r₀_lip : ℝ := max R_aΦ_image_pre R_Φ_image_pre + 1 with hr₀_lip_def
  have hr₀_lip_pos : 0 < r₀_lip := by
    rw [hr₀_lip_def]
    have : 0 ≤ max R_aΦ_image_pre R_Φ_image_pre :=
      le_max_of_le_left hR_aΦ_image_pre_nn
    linarith
  have hr₀_lip_ge_aΦ : R_aΦ_image_pre ≤ r₀_lip := by
    rw [hr₀_lip_def]
    have : R_aΦ_image_pre ≤ max R_aΦ_image_pre R_Φ_image_pre := le_max_left _ _
    linarith
  have hr₀_lip_ge_Φ : R_Φ_image_pre ≤ r₀_lip := by
    rw [hr₀_lip_def]
    have : R_Φ_image_pre ≤ max R_aΦ_image_pre R_Φ_image_pre := le_max_right _ _
    linarith
  set Slab_f : Set (ℝ × E) :=
    Icc (t₀ - T_outer) (t₀ + T_outer) ×ˢ closedBall x₀ r₀_lip with hSlab_f_def
  have hSlab_f_compact : IsCompact Slab_f :=
    isCompact_Icc.prod (isCompact_closedBall x₀ r₀_lip)
  have hSlab_f_ne : Slab_f.Nonempty :=
    ⟨(t₀, x₀), ⟨by linarith, by linarith⟩, Metric.mem_closedBall_self (le_of_lt hr₀_lip_pos)⟩
  have hpartial_f : ContDiffOn ℝ 0 (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) :=
    contDiffOn_partial_fderiv_of_succ (f := f) (k := (0 : ℕ∞))
      (by simpa using hf_C1)
  have hpartial_f_cont : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) Slab_f :=
    hpartial_f.continuousOn.mono (subset_univ _)
  have hpartial_f_norm_cont : ContinuousOn (fun p : ℝ × E => ‖fderiv ℝ (f p.1) p.2‖) Slab_f :=
    continuous_norm.comp_continuousOn hpartial_f_cont
  rcases hSlab_f_compact.exists_isMaxOn hSlab_f_ne hpartial_f_norm_cont
    with ⟨pmax_K, _, hpmax_K⟩
  set K_pre : ℝ := ‖fderiv ℝ (f pmax_K.1) pmax_K.2‖ with hK_pre_def
  have hK_pre_nn : 0 ≤ K_pre := norm_nonneg _
  have hK_pre_bd : ∀ p ∈ Slab_f, ‖fderiv ℝ (f p.1) p.2‖ ≤ K_pre := fun p hp => hpmax_K hp
  set K_orig : ℝ := K_pre + 1 with hK_orig_def
  have hK_orig_pos : 0 < K_orig := by rw [hK_orig_def]; linarith
  have hK_orig_nn : 0 ≤ K_orig := le_of_lt hK_orig_pos
  set K_origN : ℝ≥0 := ⟨K_orig, hK_orig_nn⟩ with hK_origN_def
  have hK_origN_eq : (K_origN : ℝ) = K_orig := rfl
  set T_mid : ℝ := min (T_outer * 3 / 4) (1 / (2 * K_orig)) with hT_mid_def
  have hT_mid_pos : 0 < T_mid := by
    have hleft : 0 < T_outer * 3 / 4 := by positivity
    have hright : 0 < 1 / (2 * K_orig) := by positivity
    exact lt_min hleft hright
  have hT_mid_lt_outer : T_mid < T_outer := by
    have h1 : T_mid ≤ T_outer * 3 / 4 := min_le_left _ _
    linarith
  have hKT_mid : K_orig * T_mid < 1 := by
    have h1 : T_mid ≤ 1 / (2 * K_orig) := min_le_right _ _
    have h2 : K_orig * T_mid ≤ K_orig * (1 / (2 * K_orig)) :=
      mul_le_mul_of_nonneg_left h1 hK_orig_nn
    have h3 : K_orig * (1 / (2 * K_orig)) = 1 / 2 := by field_simp
    linarith
  set T_final : ℝ := T_mid / 2 with hT_final_def
  have hT_final_pos : 0 < T_final := by rw [hT_final_def]; linarith
  have hT_final_lt_mid : T_final < T_mid := by rw [hT_final_def]; linarith
  set ρ_final : ℝ := min ρ_outer R_aug_out / 8 with hρ_final_def
  have hρ_final_pos : 0 < ρ_final := by
    rw [hρ_final_def]
    exact div_pos (lt_min hρ_outer_pos hR_aug_out_pos) (by norm_num)
  have hρ_final_le_outer_8 : ρ_final ≤ ρ_outer / 8 := by
    rw [hρ_final_def]
    have : min ρ_outer R_aug_out ≤ ρ_outer := min_le_left _ _
    linarith
  have hρ_final_le_outer : ρ_final ≤ ρ_outer := by linarith
  have hρ_final_le_R_aug_out_8 : ρ_final ≤ R_aug_out / 8 := by
    rw [hρ_final_def]
    have : min ρ_outer R_aug_out ≤ R_aug_out := min_le_right _ _
    linarith
  have hρ_final_le_R_aug_out : ρ_final ≤ R_aug_out := by linarith
  set ρ_finalN : ℝ≥0 := ⟨ρ_final, le_of_lt hρ_final_pos⟩ with hρ_finalN_def
  have hρ_finalN_eq : (ρ_finalN : ℝ) = ρ_final := rfl
  suffices hfinal : ∀ q ∈
      (Metric.ball x₀ (ρ_finalN : ℝ)) ×ˢ Set.Ioo (t₀ - T_final) (t₀ + T_final),
      fderiv ℝ Φ q = (fromAugmentedFlow aΦ q).coprod (timePieceFn f Φ q) by
    exact ⟨T_final, ρ_finalN, hT_final_pos, hρ_final_pos, hfinal⟩
  intro q hq
  rcases hq with ⟨hq_x, hq_t⟩
  obtain ⟨x, t⟩ := q
  rw [mem_ball] at hq_x
  change dist x x₀ < ρ_final at hq_x
  have hx_closed_ρ_final : x ∈ closedBall x₀ ρ_final := mem_closedBall.mpr (le_of_lt hq_x)
  have hx_closed_ρ_outer : x ∈ closedBall x₀ ρ_outer :=
    closedBall_subset_closedBall hρ_final_le_outer hx_closed_ρ_final
  have hx_closed_r : x ∈ closedBall x₀ (r : ℝ) :=
    closedBall_subset_closedBall hρ_outer_le_r hx_closed_ρ_outer
  have hx_id_closed_R_aug_out : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall p₀ R_aug_out := by
    rw [mem_closedBall]
    change max (dist x x₀) (dist (ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E)) ≤ R_aug_out
    rw [dist_self, max_eq_left dist_nonneg]
    rw [mem_closedBall] at hx_closed_ρ_final
    exact le_trans hx_closed_ρ_final hρ_final_le_R_aug_out
  have hx_id_closed_R_aug : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall p₀ (R_aug : ℝ) :=
    closedBall_subset_closedBall (le_of_lt hR_aug_out_lt) hx_id_closed_R_aug_out
  have ht_Ioo_final : t ∈ Ioo (t₀ - T_final) (t₀ + T_final) := hq_t
  have ht_Icc_final : t ∈ Icc (t₀ - T_final) (t₀ + T_final) := Ioo_subset_Icc_self ht_Ioo_final
  have hsub_final_outer : Icc (t₀ - T_final) (t₀ + T_final) ⊆ Icc (t₀ - T_outer) (t₀ + T_outer) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_final_orig : Icc (t₀ - T_final) (t₀ + T_final) ⊆ Icc tmin tmax :=
    hsub_final_outer.trans hsub_outer_orig
  have hsub_final_aug : Icc (t₀ - T_final) (t₀ + T_final) ⊆ Icc tmin_a tmax_a :=
    hsub_final_outer.trans hsub_outer_aug
  have h_Φ_in_r₀ : ∀ s ∈ Ioo (t₀ - T_final) (t₀ + T_final), Φ ⟨x, s⟩ ∈ closedBall x₀ r₀_lip := by
    intro s hs
    have hs_Icc_outer : s ∈ Icc (t₀ - T_outer) (t₀ + T_outer) :=
      hsub_final_outer (Ioo_subset_Icc_self hs)
    have h_pair_in_outer : ((x, s) : E × ℝ) ∈ Slab_Φ_outer :=
      ⟨hx_closed_ρ_outer, hs_Icc_outer⟩
    have h_pre : ‖Φ (x, s) - x₀‖ ≤ R_Φ_image_pre := hR_Φ_image_pre_bd _ h_pair_in_outer
    rw [mem_closedBall, dist_eq_norm]
    exact le_trans h_pre hr₀_lip_ge_Φ
  have h_aΦ_fst_in_r₀ : ∀ s ∈ Ioo (t₀ - T_final) (t₀ + T_final),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ r₀_lip := by
    intro s hs
    have hs_Icc_outer : s ∈ Icc (t₀ - T_outer) (t₀ + T_outer) :=
      hsub_final_outer (Ioo_subset_Icc_self hs)
    have h_pair_in_a_outer : (((x, ContinuousLinearMap.id ℝ E), s) :
        (E × (E →L[ℝ] E)) × ℝ) ∈ Slab_a_outer :=
      ⟨hx_id_closed_R_aug_out, hs_Icc_outer⟩
    have h_pre : ‖(aΦ ((x, ContinuousLinearMap.id ℝ E), s)).1 - x₀‖ ≤ R_aΦ_image_pre :=
      hR_aΦ_image_pre_bd _ h_pair_in_a_outer
    rw [mem_closedBall, dist_eq_norm]
    exact le_trans h_pre hr₀_lip_ge_aΦ
  have h_lip_on_r₀ : ∀ τ ∈ Ioo (t₀ - T_final) (t₀ + T_final),
      LipschitzOnWith K_origN (f τ) (closedBall x₀ r₀_lip) := by
    intro τ hτ
    have hτ_Icc : τ ∈ Icc (t₀ - T_outer) (t₀ + T_outer) :=
      hsub_final_outer (Ioo_subset_Icc_self hτ)
    have hf_τ_diff_at : ∀ z, DifferentiableAt ℝ (f τ) z := fun z => by
      have hcd_at : ContDiffAt ℝ 1 (uncurry f) (τ, z) :=
        hf_C1.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))
      exact (hcd_at.differentiableAt one_ne_zero).comp z
        (((differentiableAt_const τ).prodMk differentiableAt_id))
    have hbound : ∀ z ∈ closedBall x₀ r₀_lip, ‖fderiv ℝ (f τ) z‖₊ ≤ K_origN := by
      intro z hz
      have hp_in : ((τ, z) : ℝ × E) ∈ Slab_f := ⟨hτ_Icc, hz⟩
      have h_pre : ‖fderiv ℝ (f τ) z‖ ≤ K_pre :=
        hK_pre_bd ((τ, z) : ℝ × E) hp_in
      have h_le_K_orig : ‖fderiv ℝ (f τ) z‖ ≤ K_orig := by rw [hK_orig_def]; linarith
      rw [← NNReal.coe_le_coe, coe_nnnorm, hK_origN_eq]
      exact h_le_K_orig
    exact (convex_closedBall x₀ r₀_lip).lipschitzOnWith_of_nnnorm_fderiv_le
      (f := f τ) (C := K_origN) (fun z _ => hf_τ_diff_at z) hbound
  have ht₀_Ioo_final : t₀ ∈ Ioo (t₀ - T_final) (t₀ + T_final) :=
    ⟨by linarith, by linarith⟩
  have h_orbit_eqOn : EqOn (fun s => Φ ⟨x, s⟩)
      (fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)
      (Icc (t₀ - T_final) (t₀ + T_final)) :=
    orbit_eq_Icc_of_augmentedFlow_isLocalFlow hΦ haΦ hx_closed_r hx_id_closed_R_aug
      hsub_final_orig hsub_final_aug ht₀_Ioo_final
      (r₀ := r₀_lip) (K := K_origN) h_Φ_in_r₀ h_aΦ_fst_in_r₀ h_lip_on_r₀
  have hA_cont_orbit_a : ContinuousOn (fun s : ℝ => fderiv ℝ (f s)
      ((aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)) (Icc (t₀ - T_final) (t₀ + T_final)) := by
    have h_pair_cont : ContinuousOn (fun s : ℝ => (s, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1))
        (Icc (t₀ - T_final) (t₀ + T_final)) := by
      have h_orbit_cont : ContinuousOn
          (fun s : ℝ => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)
          (Icc (t₀ - T_final) (t₀ + T_final)) :=
        (haΦ.orbit_continuousOn (x, ContinuousLinearMap.id ℝ E) hx_id_closed_R_aug).mono
          (by intro s hs; exact hsub_final_aug hs)
      have h_fst_cont : ContinuousOn (fun s : ℝ => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)
          (Icc (t₀ - T_final) (t₀ + T_final)) :=
        continuous_fst.continuousOn.comp h_orbit_cont (fun _ _ => mem_univ _)
      exact continuousOn_id.prodMk h_fst_cont
    have hpartial_cont : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
        (Set.univ : Set (ℝ × E)) := hpartial_f.continuousOn
    have hmaps : MapsTo (fun s : ℝ => (s, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1))
        (Icc (t₀ - T_final) (t₀ + T_final)) (Set.univ : Set (ℝ × E)) :=
      fun _ _ => mem_univ _
    exact hpartial_cont.comp h_pair_cont hmaps
  have hA_bd_orbit_a : ∀ s ∈ Icc (t₀ - T_final) (t₀ + T_final),
      ‖fderiv ℝ (f s) ((aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)‖ ≤ K_orig := by
    intro s hs
    have hs_outer_Icc : s ∈ Icc (t₀ - T_outer) (t₀ + T_outer) := hsub_final_outer hs
    have h_orbit_in_r₀ : (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ r₀_lip := by
      have h_pair_in_a_outer : (((x, ContinuousLinearMap.id ℝ E), s) :
          (E × (E →L[ℝ] E)) × ℝ) ∈ Slab_a_outer :=
        ⟨hx_id_closed_R_aug_out, hs_outer_Icc⟩
      have h_pre : ‖(aΦ ((x, ContinuousLinearMap.id ℝ E), s)).1 - x₀‖ ≤ R_aΦ_image_pre :=
        hR_aΦ_image_pre_bd _ h_pair_in_a_outer
      rw [mem_closedBall, dist_eq_norm]
      exact le_trans h_pre hr₀_lip_ge_aΦ
    have h_pair_in_f : ((s, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) : ℝ × E) ∈ Slab_f :=
      ⟨hs_outer_Icc, h_orbit_in_r₀⟩
    have h_pre : ‖fderiv ℝ (f s) ((aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)‖ ≤ K_pre :=
      hK_pre_bd ((s, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) : ℝ × E) h_pair_in_f
    rw [hK_orig_def]
    exact h_pre.trans (le_add_of_nonneg_right zero_le_one)
  have h_KT_final : K_orig * T_final < 1 := by
    have : K_orig * T_final < K_orig * T_mid :=
      mul_lt_mul_of_pos_left hT_final_lt_mid hK_orig_pos
    linarith
  have h_aΦ_snd_eq : (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2
      = variationalLinearMapAt (f := f)
          (α := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) (t₀ := t₀)
          hT_final_pos hK_orig_nn h_KT_final hA_cont_orbit_a hA_bd_orbit_a ht_Icc_final :=
    augmentedFlow_snd_eq_variationalLinearMapAt (aΦ := aΦ) (R := R_aug) (tmin' := tmin_a)
      (tmax' := tmax_a) (p₀ := p₀) haΦ
      (T := T_final) (M := K_orig) hT_final_pos hK_orig_nn h_KT_final hsub_final_aug
      (x := x) hx_id_closed_R_aug hA_cont_orbit_a hA_bd_orbit_a ht_Icc_final
  have hA_cont_orbit_Φ : ContinuousOn (fun s : ℝ => fderiv ℝ (f s) (Φ ⟨x, s⟩))
      (Icc (t₀ - T_final) (t₀ + T_final)) := by
    have h_orbit_cont : ContinuousOn (fun s : ℝ => Φ ⟨x, s⟩) (Icc tmin tmax) :=
      hΦ.orbit_continuousOn x hx_closed_r
    exact fderiv_along_continuousOn (E := E) (f := f)
      (γ := fun s : ℝ => Φ ⟨x, s⟩)
      (K := Icc (t₀ - T_final) (t₀ + T_final)) hpartial_f
      (h_orbit_cont.mono hsub_final_orig)
  have hA_bd_orbit_Φ : ∀ s ∈ Icc (t₀ - T_final) (t₀ + T_final),
      ‖fderiv ℝ (f s) (Φ ⟨x, s⟩)‖ ≤ K_orig := by
    intro s hs
    have hs_outer_Icc : s ∈ Icc (t₀ - T_outer) (t₀ + T_outer) := hsub_final_outer hs
    have h_pair_in_outer : ((x, s) : E × ℝ) ∈ Slab_Φ_outer :=
      ⟨hx_closed_ρ_outer, hs_outer_Icc⟩
    have h_orbit_in_r₀ : Φ ⟨x, s⟩ ∈ closedBall x₀ r₀_lip := by
      have h_pre : ‖Φ (x, s) - x₀‖ ≤ R_Φ_image_pre := hR_Φ_image_pre_bd _ h_pair_in_outer
      rw [mem_closedBall, dist_eq_norm]
      exact le_trans h_pre hr₀_lip_ge_Φ
    have h_pair_in_f : ((s, Φ ⟨x, s⟩) : ℝ × E) ∈ Slab_f := ⟨hs_outer_Icc, h_orbit_in_r₀⟩
    have h_pre : ‖fderiv ℝ (f s) (Φ ⟨x, s⟩)‖ ≤ K_pre :=
      hK_pre_bd ((s, Φ ⟨x, s⟩) : ℝ × E) h_pair_in_f
    rw [hK_orig_def]
    exact h_pre.trans (le_add_of_nonneg_right zero_le_one)
  have h_var_congr := variationalLinearMapAt_congr_of_eqOn (f := f)
    (α₁ := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)
    (α₂ := fun s => Φ ⟨x, s⟩) (t₀ := t₀) (T := T_final) (M := K_orig)
    hT_final_pos hK_orig_nn h_KT_final
    hA_cont_orbit_a hA_bd_orbit_a hA_cont_orbit_Φ hA_bd_orbit_Φ
    h_orbit_eqOn.symm ht_Icc_final
  have h_aΦ_snd_eq_Φ : (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2
      = variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
          hT_final_pos hK_orig_nn h_KT_final hA_cont_orbit_Φ hA_bd_orbit_Φ ht_Icc_final := by
    rw [h_aΦ_snd_eq, h_var_congr]
  set ρ_outerN : ℝ≥0 := ⟨ρ_outer, le_of_lt hρ_outer_pos⟩
  set r'_φ : ℝ≥0 := ⟨ρ_outer / 2, by positivity⟩
  have hr'_φ_pos : (0 : ℝ) < (r'_φ : ℝ) := by change 0 < ρ_outer / 2; linarith
  have hρρ'_φ : (ρ_outerN : ℝ) + (r'_φ : ℝ) ≤ (r : ℝ) := by
    change ρ_outer + ρ_outer / 2 ≤ (r : ℝ)
    have : ρ_outer + ρ_outer / 2 = ρ_outer * 3 / 2 := by ring
    rw [this, hρ_outer_def]
    have : (r : ℝ) / 2 * 3 / 2 ≤ (r : ℝ) := by linarith
    linarith
  have hA_bd_Φ_jointly : ∀ y ∈ closedBall x₀ (ρ_outerN : ℝ),
      ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
        ‖fderiv ℝ (f τ) (Φ ⟨y, τ⟩)‖ ≤ K_orig := by
    intro y hy τ hτ
    have hy_closed_ρ_outer : y ∈ closedBall x₀ ρ_outer := by
      change dist y x₀ ≤ ρ_outer
      rw [mem_closedBall] at hy
      exact hy
    have hy_closed_r : y ∈ closedBall x₀ (r : ℝ) :=
      closedBall_subset_closedBall hρ_outer_le_r hy_closed_ρ_outer
    have hτ_outer : τ ∈ Icc (t₀ - T_outer) (t₀ + T_outer) := by
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h_pair_in_outer : ((y, τ) : E × ℝ) ∈ Slab_Φ_outer := ⟨hy_closed_ρ_outer, hτ_outer⟩
    have h_orbit_in_r₀ : Φ ⟨y, τ⟩ ∈ closedBall x₀ r₀_lip := by
      have h_pre : ‖Φ (y, τ) - x₀‖ ≤ R_Φ_image_pre := hR_Φ_image_pre_bd _ h_pair_in_outer
      rw [mem_closedBall, dist_eq_norm]
      exact le_trans h_pre hr₀_lip_ge_Φ
    have h_pair_in_f : ((τ, Φ ⟨y, τ⟩) : ℝ × E) ∈ Slab_f := ⟨hτ_outer, h_orbit_in_r₀⟩
    have h_pre : ‖fderiv ℝ (f τ) (Φ ⟨y, τ⟩)‖ ≤ K_pre :=
      hK_pre_bd ((τ, Φ ⟨y, τ⟩) : ℝ × E) h_pair_in_f
    rw [hK_orig_def]
    exact h_pre.trans (le_add_of_nonneg_right zero_le_one)
  have hsub_mid_orig : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := by
    exact Icc_subset_Icc (by linarith [hT_mid_lt_outer])
      (by linarith [hT_mid_lt_outer])
  have ht_Ioo_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) := by
    exact ⟨by linarith [ht_Ioo_final.1, hT_final_lt_mid],
      by linarith [ht_Ioo_final.2, hT_final_lt_mid]⟩
  have hx_closed_ρ_outerN : x ∈ closedBall x₀ (ρ_outerN : ℝ) := by
    change dist x x₀ ≤ ρ_outer
    rw [mem_closedBall] at hx_closed_ρ_outer
    exact hx_closed_ρ_outer
  have h_jointFD := hasFDerivAt_flow_jointly_at hΦ hf_C1
    hT_mid_pos hK_orig_nn hKT_mid hsub_mid_orig hr'_φ_pos hρρ'_φ hA_bd_Φ_jointly
    hx_closed_ρ_outerN ht_Ioo_mid
  have hfderiv_Φ_eq := h_jointFD.fderiv
  set Lmap_mid := variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
    hT_mid_pos hK_orig_nn hKT_mid
    ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x hx_closed_r).mono hsub_mid_orig)
    (fun τ hτ => hA_bd_Φ_jointly x hx_closed_ρ_outerN τ hτ)
    (Ioo_subset_Icc_self ht_Ioo_mid)
  set Lti : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))
  have hgoal_lhs : fderiv ℝ Φ (x, t) = Lmap_mid.coprod Lti := hfderiv_Φ_eq
  have hLmap_mid_restricted_to_final : Lmap_mid =
      variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
        hT_final_pos hK_orig_nn h_KT_final hA_cont_orbit_Φ hA_bd_orbit_Φ ht_Icc_final := by
    apply ContinuousLinearMap.ext
    intro δ
    have h_solution_mid := variationalSolutionFun_isSolution hT_mid_pos hK_orig_nn hKT_mid
      ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x hx_closed_r).mono hsub_mid_orig)
      (fun τ hτ => hA_bd_Φ_jointly x hx_closed_ρ_outerN τ hτ) δ
    have h_solution_final := variationalSolutionFun_isSolution hT_final_pos hK_orig_nn h_KT_final
      hA_cont_orbit_Φ hA_bd_orbit_Φ δ
    have hsub_final_mid : Icc (t₀ - T_final) (t₀ + T_final) ⊆ Icc (t₀ - T_mid) (t₀ + T_mid) :=
      Icc_subset_Icc
        (sub_le_sub_left (le_of_lt hT_final_lt_mid) t₀)
        (add_le_add_right (le_of_lt hT_final_lt_mid) t₀)
    have h_solution_mid_restricted := h_solution_mid.mono hsub_final_mid
    have h_eq_y := IsVariationalSolutionOn.unique_Icc hT_final_pos hA_cont_orbit_Φ
      h_solution_mid_restricted h_solution_final
    rw [variationalLinearMapAt_apply, variationalLinearMapAt_apply]
    exact h_eq_y ht_Icc_final
  have hLmap_mid_eq_aΦ_snd : Lmap_mid = (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2 := by
    rw [hLmap_mid_restricted_to_final, ← h_aΦ_snd_eq_Φ]
  rw [hgoal_lhs, hLmap_mid_eq_aΦ_snd]
  rfl

end CoproductHelper

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/CoproductDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderExistence.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section LevelOneWitness

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_isVariationalFlowProjection_one_of_C2
    [FiniteDimensional ℝ E]
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E))) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (Y : E × ℝ → (E →L[ℝ] E)),
      IsVariationalFlowProjection hΦ T ρ Y 1 := by
  classical
  obtain ⟨R_aug, ε_aug, hR_aug_pos, hε_aug_pos, aΦ, T_final, ρ_finalN,
      hT_final_pos, hρ_final_pos, haΦ, h_Y_smooth⟩ :=
    exists_isLocalFlow_augmentedVectorField_and_contDiffOn_fromAugmentedFlow_one_of_C2
      hf_C2 t₀ x₀
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((2 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2)
    exact hf_C2.of_le h_le
  have hR_aug_R : (0 : ℝ) < (R_aug : ℝ) := by
    exact_mod_cast hR_aug_pos
  have ht₀_a_Ioo : t₀ ∈ Ioo (t₀ - ε_aug) (t₀ + ε_aug) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨T_help, ρ_help, hT_help_pos, hρ_help_pos, h_help⟩ :=
    exists_fderiv_eq_fromAugmentedFlow_coprod_timePieceFn
      (Φ := Φ) hΦ hf_C1 ht₀_Ioo hr_pos haΦ ht₀_a_Ioo hR_aug_R
  set T_effective : ℝ := min T_final T_help with hT_effective_def
  have hT_effective_pos : 0 < T_effective := lt_min hT_final_pos hT_help_pos
  have hT_effective_le_final : T_effective ≤ T_final := min_le_left _ _
  have hT_effective_le_help : T_effective ≤ T_help := min_le_right _ _
  set ρ_effective : ℝ := min (ρ_finalN : ℝ) (ρ_help : ℝ) with hρ_effective_def
  have hρ_effective_pos : 0 < ρ_effective := lt_min hρ_final_pos hρ_help_pos
  set ρ_effectiveN : ℝ≥0 := ⟨ρ_effective, le_of_lt hρ_effective_pos⟩
  have hρ_effectiveN_eq : (ρ_effectiveN : ℝ) = ρ_effective := rfl
  have hρ_effective_le_finalN : ρ_effective ≤ (ρ_finalN : ℝ) := min_le_left _ _
  have hρ_effective_le_help : ρ_effective ≤ (ρ_help : ℝ) := min_le_right _ _
  have hρ_effectiveN_le_finalN : (ρ_effectiveN : ℝ) ≤ (ρ_finalN : ℝ) := by
    rw [hρ_effectiveN_eq]
    exact hρ_effective_le_finalN
  have hρ_effectiveN_le_help : (ρ_effectiveN : ℝ) ≤ (ρ_help : ℝ) := by
    rw [hρ_effectiveN_eq]
    exact hρ_effective_le_help
  have h_effective_sub_smooth : (ball x₀ (ρ_effectiveN : ℝ)) ×ˢ Ioo (t₀ - T_effective) (t₀ + T_effective)
      ⊆ (ball x₀ (ρ_finalN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final) := by
    refine Set.prod_mono ?_ ?_
    · intro y hy
      rw [mem_ball] at hy ⊢
      exact lt_of_lt_of_le hy hρ_effectiveN_le_finalN
    · intro s hs
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  have h_effective_sub_help : (ball x₀ (ρ_effectiveN : ℝ)) ×ˢ Ioo (t₀ - T_effective) (t₀ + T_effective)
      ⊆ (ball x₀ (ρ_help : ℝ)) ×ˢ Ioo (t₀ - T_help) (t₀ + T_help) := by
    refine Set.prod_mono ?_ ?_
    · intro y hy
      rw [mem_ball] at hy ⊢
      exact lt_of_lt_of_le hy hρ_effectiveN_le_help
    · intro s hs
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  refine ⟨T_effective, ρ_effectiveN, hT_effective_pos, hρ_effective_pos, fromAugmentedFlow aΦ, ?_⟩
  refine { contDiffOn := h_Y_smooth.mono h_effective_sub_smooth, fderiv_eq := ?_ }
  intro q hq
  exact h_help q (h_effective_sub_help hq)

end LevelOneWitness

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderExistence.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/SuccessorExistence.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section SuccStepWitness

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_isVariationalFlowProjection_succ_C_step
    [FiniteDimensional ℝ E]
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    (n : ℕ)
    (hf_C : ContDiffOn ℝ ((n : ℕ∞) + 2) (uncurry f) (Set.univ : Set (ℝ × E)))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    (ht₀_a_Ioo : t₀ ∈ Ioo tmin_a tmax_a)
    (hR_aug_pos : (0 : ℝ) < (R_aug : ℝ))
    {T_ih : ℝ} {ρ_ih : ℝ≥0}
    {Y_ih : (E × (E →L[ℝ] E)) × ℝ → ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)))}
    (_hT_ih_pos : 0 < T_ih) (_hρ_ih_pos : 0 < (ρ_ih : ℝ))
    (hY_ih : IsVariationalFlowProjection haΦ T_ih ρ_ih Y_ih (n : ℕ∞)) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (Y : E × ℝ → (E →L[ℝ] E)),
      IsVariationalFlowProjection hΦ T ρ Y ((n : ℕ∞) + 1) := by
  classical
  set p₀ : E × (E →L[ℝ] E) := (x₀, ContinuousLinearMap.id ℝ E) with hp₀_def
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    refine hf_C.of_le ?_
    have h1 : (1 : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) + 2 := by
      have h2 : (1 : WithTop ℕ∞) ≤ 2 := by decide
      have h3 : (2 : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) + 2 := le_add_self
      exact le_trans h2 h3
    exact h1
  have hf_Cn_plus_2_as_succ : ContDiffOn ℝ (((n : ℕ∞) + 1) + 1) (uncurry f)
      (Set.univ : Set (ℝ × E)) := by
    have h_eq_wt :
        ((((n : ℕ∞) : WithTop ℕ∞) + 1) + 1 : WithTop ℕ∞) =
        (((n : ℕ∞) : WithTop ℕ∞) + 2 : WithTop ℕ∞) := by
      have h2 : ((2 : WithTop ℕ∞) = 1 + 1) := by decide
      rw [h2, ← add_assoc]
    rw [h_eq_wt]
    exact hf_C
  have h_augmentedVectorField_Cn_plus_1 : ContDiffOn ℝ ((n : ℕ∞) + 1) (uncurry (augmentedVectorField f))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    augmentedVectorField_uncurry_contDiff (k := ((n : ℕ∞) + 1)) hf_Cn_plus_2_as_succ
  have ht₀_minus_tmin_a : 0 < t₀ - tmin_a := by linarith [ht₀_a_Ioo.1]
  have htmax_a_minus_t₀ : 0 < tmax_a - t₀ := by linarith [ht₀_a_Ioo.2]
  set T_a_out : ℝ := min (t₀ - tmin_a) (tmax_a - t₀) / 2 with hT_a_out_def
  have hT_a_out_pos : 0 < T_a_out := by
    rw [hT_a_out_def]; refine div_pos (lt_min ht₀_minus_tmin_a htmax_a_minus_t₀) (by norm_num)
  have hT_a_out_le_tmin_a_half : T_a_out ≤ (t₀ - tmin_a) / 2 := by
    rw [hT_a_out_def]
    have : min (t₀ - tmin_a) (tmax_a - t₀) ≤ t₀ - tmin_a := min_le_left _ _
    linarith
  have hT_a_out_le_tmax_a_half : T_a_out ≤ (tmax_a - t₀) / 2 := by
    rw [hT_a_out_def]
    have : min (t₀ - tmin_a) (tmax_a - t₀) ≤ tmax_a - t₀ := min_le_right _ _
    linarith
  have hsub_T_a_out_aug : Icc (t₀ - T_a_out) (t₀ + T_a_out) ⊆ Icc tmin_a tmax_a :=
    Icc_subset_Icc (by linarith) (by linarith)
  set R_a_out : ℝ := (R_aug : ℝ) / 2 with hR_a_out_def
  have hR_a_out_pos : 0 < R_a_out := by rw [hR_a_out_def]; linarith
  have hR_a_out_lt : R_a_out < (R_aug : ℝ) := by rw [hR_a_out_def]; linarith
  set R_a_mid : ℝ := R_a_out * 3 / 4 with hR_a_mid_def
  have hR_a_mid_pos : 0 < R_a_mid := by rw [hR_a_mid_def]; positivity
  have hR_a_mid_lt_out : R_a_mid < R_a_out := by rw [hR_a_mid_def]; linarith
  set R_a : ℝ := min R_a_mid (ρ_ih : ℝ) / 2 with hR_a_def
  have hR_a_pos : 0 < R_a := by
    rw [hR_a_def]; refine div_pos (lt_min hR_a_mid_pos _hρ_ih_pos) (by norm_num)
  have hR_a_lt_mid : R_a < R_a_mid := by
    rw [hR_a_def]
    have : min R_a_mid (ρ_ih : ℝ) ≤ R_a_mid := min_le_left _ _
    linarith
  have hR_a_le_ρ_ih : R_a ≤ (ρ_ih : ℝ) := by
    rw [hR_a_def]
    have : min R_a_mid (ρ_ih : ℝ) ≤ (ρ_ih : ℝ) := min_le_right _ _
    linarith
  set R_aN : ℝ≥0 := ⟨R_a, le_of_lt hR_a_pos⟩
  set R_a_midN : ℝ≥0 := ⟨R_a_mid, le_of_lt hR_a_mid_pos⟩
  set R_a_outN : ℝ≥0 := ⟨R_a_out, le_of_lt hR_a_out_pos⟩
  set r'a : ℝ≥0 := ⟨R_aug / 8, by positivity⟩
  have hr'a_pos : (0 : ℝ) < (r'a : ℝ) := by
    change 0 < (R_aug : ℝ) / 8; linarith
  have hR_aN_eq : (R_aN : ℝ) = R_a := rfl
  have hR_a_midN_eq : (R_a_midN : ℝ) = R_a_mid := rfl
  have hR_a_outN_eq : (R_a_outN : ℝ) = R_a_out := rfl
  have hρρ_aux : (R_a_midN : ℝ) + (r'a : ℝ) ≤ (R_aug : ℝ) := by
    rw [hR_a_midN_eq, hR_a_mid_def, hR_a_out_def]
    change (R_aug : ℝ) / 2 * 3 / 4 + (R_aug : ℝ) / 8 ≤ (R_aug : ℝ)
    linarith
  have hR_a_out_le_R_aug : (R_a_outN : ℝ) ≤ (R_aug : ℝ) := by
    rw [hR_a_outN_eq, hR_a_out_def]; linarith
  set Slab_a : Set ((E × (E →L[ℝ] E)) × ℝ) :=
    closedBall p₀ R_a_out ×ˢ Icc (t₀ - T_a_out) (t₀ + T_a_out)
  have hSlab_a_compact : IsCompact Slab_a :=
    (isCompact_closedBall (p₀ : E × (E →L[ℝ] E)) R_a_out).prod isCompact_Icc
  have hSlab_a_ne : Slab_a.Nonempty :=
    ⟨(p₀, t₀), Metric.mem_closedBall_self (le_of_lt hR_a_out_pos),
      ⟨by linarith, by linarith⟩⟩
  have hslab_a_sub_full : Slab_a ⊆ closedBall p₀ (R_aug : ℝ) ×ˢ Icc tmin_a tmax_a := by
    refine Set.prod_mono ?_ ?_
    · exact closedBall_subset_closedBall (le_of_lt hR_a_out_lt)
    · exact hsub_T_a_out_aug
  have haΦ_cont : ContinuousOn aΦ Slab_a := haΦ.continuousOn.mono hslab_a_sub_full
  have hpartial_a : ContDiffOn ℝ 0 (fun p : ℝ × (E × (E →L[ℝ] E)) =>
      fderiv ℝ (augmentedVectorField f p.1) p.2) (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
    have h_augmentedVectorField_C1 : ContDiffOn ℝ 1 (uncurry (augmentedVectorField f))
        (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
      refine h_augmentedVectorField_Cn_plus_1.of_le ?_
      have h1 : (1 : ℕ∞) ≤ (n : ℕ∞) + 1 := le_add_self
      exact_mod_cast h1
    exact contDiffOn_partial_fderiv_of_succ (f := augmentedVectorField f) (k := (0 : ℕ∞))
      (by simpa using h_augmentedVectorField_C1)
  have hpartial_a_cont : ContinuousOn (fun p : ℝ × (E × (E →L[ℝ] E)) =>
      fderiv ℝ (augmentedVectorField f p.1) p.2) (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    hpartial_a.continuousOn
  have h_pair_cont_a : ContinuousOn (fun q : (E × (E →L[ℝ] E)) × ℝ => (q.2, aΦ q)) Slab_a :=
    ContinuousOn.prodMk continuous_snd.continuousOn haΦ_cont
  have h_fderiv_a_cont : ContinuousOn
      (fun q : (E × (E →L[ℝ] E)) × ℝ => fderiv ℝ (augmentedVectorField f q.2) (aΦ q)) Slab_a := by
    have hmaps : MapsTo (fun q : (E × (E →L[ℝ] E)) × ℝ => (q.2, aΦ q))
        Slab_a (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := fun _ _ => mem_univ _
    exact hpartial_a_cont.comp h_pair_cont_a hmaps
  have h_norm_cont_a : ContinuousOn
      (fun q : (E × (E →L[ℝ] E)) × ℝ => ‖fderiv ℝ (augmentedVectorField f q.2) (aΦ q)‖) Slab_a := by
    have hnorm : Continuous
        (fun A : (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)) => ‖A‖) :=
      continuous_norm
    exact hnorm.comp_continuousOn h_fderiv_a_cont
  rcases hSlab_a_compact.exists_isMaxOn hSlab_a_ne h_norm_cont_a with ⟨qmax, _, hqmax⟩
  set M_aug_pre : ℝ := ‖fderiv ℝ (augmentedVectorField f qmax.2) (aΦ qmax)‖ with hM_aug_pre_def
  have hM_aug_pre_nn : 0 ≤ M_aug_pre := norm_nonneg _
  have hM_aug_pre_bd : ∀ q ∈ Slab_a, ‖fderiv ℝ (augmentedVectorField f q.2) (aΦ q)‖ ≤ M_aug_pre :=
    fun q hq => hqmax hq
  set M_aug : ℝ := M_aug_pre + 1 with hM_aug_def
  have hM_aug_nn : 0 ≤ M_aug := by rw [hM_aug_def]; linarith
  have hM_aug_pos : 0 < M_aug := by rw [hM_aug_def]; linarith
  set T_a_mid : ℝ := min (T_a_out * 3 / 4) (1 / (2 * M_aug)) with hT_a_mid_def
  have hT_a_mid_pos : 0 < T_a_mid := by
    refine lt_min ?_ ?_
    · positivity
    · have : 0 < 2 * M_aug := by linarith
      positivity
  have hT_a_mid_lt_out : T_a_mid < T_a_out := by
    have h1 : T_a_mid ≤ T_a_out * 3 / 4 := min_le_left _ _
    linarith
  have hMTa_mid : M_aug * T_a_mid < 1 := by
    have h1 : T_a_mid ≤ 1 / (2 * M_aug) := min_le_right _ _
    have h2 : M_aug * T_a_mid ≤ M_aug * (1 / (2 * M_aug)) :=
      mul_le_mul_of_nonneg_left h1 hM_aug_nn
    have h3 : M_aug * (1 / (2 * M_aug)) = 1 / 2 := by field_simp
    linarith
  set T_a : ℝ := min T_a_mid T_ih / 2 with hT_a_def
  have hT_a_pos : 0 < T_a := by
    rw [hT_a_def]; refine div_pos (lt_min hT_a_mid_pos _hT_ih_pos) (by norm_num)
  have hT_a_lt_mid : T_a < T_a_mid := by
    rw [hT_a_def]
    have : min T_a_mid T_ih ≤ T_a_mid := min_le_left _ _
    linarith
  have hT_a_le_T_ih : T_a ≤ T_ih := by
    rw [hT_a_def]
    have h1 : min T_a_mid T_ih ≤ T_ih := min_le_right _ _
    linarith
  have hA_bd_a : ∀ p ∈ closedBall p₀ (R_a_outN : ℝ),
      ∀ τ ∈ Icc (t₀ - T_a_out) (t₀ + T_a_out),
        ‖fderiv ℝ (augmentedVectorField f τ) (aΦ ⟨p, τ⟩)‖ ≤ M_aug := by
    intro p hp τ hτ
    have hq_in : ((p, τ) : (E × (E →L[ℝ] E)) × ℝ) ∈ Slab_a := by
      refine ⟨?_, hτ⟩
      rw [hR_a_outN_eq] at hp; exact hp
    have h_pre : ‖fderiv ℝ (augmentedVectorField f τ) (aΦ ⟨p, τ⟩)‖ ≤ M_aug_pre :=
      hM_aug_pre_bd ((p, τ) : (E × (E →L[ℝ] E)) × ℝ) hq_in
    rw [hM_aug_def]
    exact h_pre.trans (le_add_of_nonneg_right zero_le_one)
  have hR_aN_le_ρ_ih : (R_aN : ℝ) ≤ (ρ_ih : ℝ) := by rw [hR_aN_eq]; exact hR_a_le_ρ_ih
  have h_shrink_sub : (ball p₀ (R_aN : ℝ)) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a)
      ⊆ (ball p₀ (ρ_ih : ℝ)) ×ˢ Ioo (t₀ - T_ih) (t₀ + T_ih) := by
    refine Set.prod_mono ?_ ?_
    · intro y hy
      rw [mem_ball] at hy ⊢
      exact lt_of_lt_of_le hy hR_aN_le_ρ_ih
    · intro s hs
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  have hY_ih_shrunk : IsVariationalFlowProjection haΦ T_a R_aN Y_ih (n : ℕ∞) := by
    refine
    { contDiffOn := hY_ih.contDiffOn.mono h_shrink_sub,
      fderiv_eq := fun q hq => hY_ih.fderiv_eq q (h_shrink_sub hq) }
  have hk_pos : (1 : ℕ) ≤ n + 1 := by omega
  have hk_minus_one : ((n + 1 - 1 : ℕ) : ℕ∞) = (n : ℕ∞) := by
    have : n + 1 - 1 = n := by omega
    rw [this]
  have hY_ih_at_top : IsVariationalFlowProjection haΦ T_a R_aN Y_ih
      ((n + 1 - 1 : ℕ) : ℕ∞) := by rw [hk_minus_one]; exact hY_ih_shrunk
  have h_aug_Cn_plus_1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) aΦ
      ((ball p₀ (R_aN : ℝ)) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a)) := by
    refine contDiffOn_flow_of_isVariationalFlowProjection_top
      (f := augmentedVectorField f) (t₀ := t₀) (x₀ := p₀) (r := R_aug) (tmin := tmin_a)
        (tmax := tmax_a)
      (Φ := aΦ) haΦ hT_a_pos hT_a_lt_mid hT_a_mid_lt_out hM_aug_nn hMTa_mid hsub_T_a_out_aug
      (ρ_out := R_a_outN) (ρ_mid := R_a_midN) (ρ := R_aN) (NNReal.coe_pos.mp hr'a_pos) ?_ ?_ ?_ ?_ hA_bd_a
      (n + 1) hk_pos ?_ hY_ih_at_top
    · rw [hR_aN_eq, hR_a_midN_eq]; linarith
    · rw [hR_a_midN_eq, hR_a_outN_eq]; linarith
    · exact hρρ_aux
    · exact hR_a_out_le_R_aug
    · have h_eq_succ : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) =
          ((n : ℕ∞) : WithTop ℕ∞) + 1 := by push_cast; ring
      rw [h_eq_succ]
      exact h_augmentedVectorField_Cn_plus_1
  have h_aug_Cn_plus_1' : ContDiffOn ℝ ((n : ℕ∞) + 1) aΦ
      ((ball p₀ (R_aN : ℝ)) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a)) := by
    have h_eq_succ : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) =
        ((n : ℕ∞) : WithTop ℕ∞) + 1 := by push_cast; ring
    rw [← h_eq_succ]
    exact h_aug_Cn_plus_1
  set U_E : Set (E × ℝ) := ball x₀ (R_aN : ℝ) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a) with hU_E_def
  set U_a : Set ((E × (E →L[ℝ] E)) × ℝ) :=
    ball p₀ (R_aN : ℝ) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a) with hU_a_def
  have hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2)) U_E U_a := by
    intro q hq
    rcases hq with ⟨hq_x, hq_t⟩
    refine ⟨?_, hq_t⟩
    rw [mem_ball] at hq_x ⊢
    have hd : dist ((q.1, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) p₀
        = dist q.1 x₀ := by
      change max (dist q.1 x₀) (dist (ContinuousLinearMap.id ℝ E)
        (ContinuousLinearMap.id ℝ E)) = dist q.1 x₀
      rw [dist_self, max_eq_left dist_nonneg]
    rw [hd]; exact hq_x
  have h_Y_smooth : ContDiffOn ℝ ((n : ℕ∞) + 1) (fromAugmentedFlow aΦ) U_E :=
    contDiffOn_fromAugmentedFlow (k := ((n : ℕ∞) + 1)) (Ω := U_a) (U := U_E)
      h_aug_Cn_plus_1' hmap
  obtain ⟨T_help, ρ_help, hT_help_pos, hρ_help_pos, h_help⟩ :=
    exists_fderiv_eq_fromAugmentedFlow_coprod_timePieceFn
      (Φ := Φ) hΦ hf_C1 ht₀_Ioo hr_pos haΦ ht₀_a_Ioo hR_aug_pos
  set T_effective : ℝ := min T_a T_help with hT_effective_def
  have hT_effective_pos : 0 < T_effective := lt_min hT_a_pos hT_help_pos
  have hT_effective_le_T_a : T_effective ≤ T_a := min_le_left _ _
  have hT_effective_le_T_help : T_effective ≤ T_help := min_le_right _ _
  set ρ_effective : ℝ := min (R_aN : ℝ) (ρ_help : ℝ) with hρ_effective_def
  have hρ_effective_pos : 0 < ρ_effective := lt_min hR_a_pos hρ_help_pos
  set ρ_effectiveN : ℝ≥0 := ⟨ρ_effective, le_of_lt hρ_effective_pos⟩
  have hρ_effectiveN_eq : (ρ_effectiveN : ℝ) = ρ_effective := rfl
  have hρ_effective_le_R_a : ρ_effective ≤ (R_aN : ℝ) := min_le_left _ _
  have hρ_effective_le_help : ρ_effective ≤ (ρ_help : ℝ) := min_le_right _ _
  have hρ_effectiveN_le_R_a : (ρ_effectiveN : ℝ) ≤ (R_aN : ℝ) := by rw [hρ_effectiveN_eq]; exact hρ_effective_le_R_a
  have hρ_effectiveN_le_help : (ρ_effectiveN : ℝ) ≤ (ρ_help : ℝ) := by rw [hρ_effectiveN_eq]; exact hρ_effective_le_help
  have h_effective_sub_smooth : (ball x₀ (ρ_effectiveN : ℝ)) ×ˢ Ioo (t₀ - T_effective) (t₀ + T_effective) ⊆ U_E := by
    rw [hU_E_def]
    refine Set.prod_mono ?_ ?_
    · intro y hy
      rw [mem_ball] at hy ⊢
      exact lt_of_lt_of_le hy hρ_effectiveN_le_R_a
    · intro s hs
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  have h_effective_sub_help : (ball x₀ (ρ_effectiveN : ℝ)) ×ˢ Ioo (t₀ - T_effective) (t₀ + T_effective)
      ⊆ (ball x₀ (ρ_help : ℝ)) ×ˢ Ioo (t₀ - T_help) (t₀ + T_help) := by
    refine Set.prod_mono ?_ ?_
    · intro y hy
      rw [mem_ball] at hy ⊢
      exact lt_of_lt_of_le hy hρ_effectiveN_le_help
    · intro s hs
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  refine ⟨T_effective, ρ_effectiveN, hT_effective_pos, hρ_effective_pos, fromAugmentedFlow aΦ, ?_⟩
  refine { contDiffOn := h_Y_smooth.mono h_effective_sub_smooth, fderiv_eq := ?_ }
  intro q hq
  exact h_help q (h_effective_sub_help hq)

end SuccStepWitness

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/SuccessorExistence.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/ZerothOrderExistence.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section LevelZeroWitness

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_isVariationalFlowProjection_zero_of_C1
    [FiniteDimensional ℝ E]
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E))) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (Y : E × ℝ → (E →L[ℝ] E)),
      IsVariationalFlowProjection hΦ T ρ Y (0 : ℕ∞) := by
  classical
  set CE : ((E →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((E × ℝ) →L[ℝ] E) :=
    ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := E) (F := ℝ) (G := E) ℝ
    with hCE_def
  have ht₀_minus_tmin : 0 < t₀ - tmin := by linarith [ht₀_Ioo.1]
  have htmax_minus_t₀ : 0 < tmax - t₀ := by linarith [ht₀_Ioo.2]
  set T_outer : ℝ := min (t₀ - tmin) (tmax - t₀) / 2 with hT_outer_def
  have hT_outer_pos : 0 < T_outer := by
    rw [hT_outer_def]
    exact div_pos (lt_min ht₀_minus_tmin htmax_minus_t₀) (by norm_num)
  have hT_outer_le_tmin_half : T_outer ≤ (t₀ - tmin) / 2 := by
    rw [hT_outer_def]
    have h1 : min (t₀ - tmin) (tmax - t₀) ≤ t₀ - tmin := min_le_left _ _
    linarith
  have hT_outer_le_tmax_half : T_outer ≤ (tmax - t₀) / 2 := by
    rw [hT_outer_def]
    have h1 : min (t₀ - tmin) (tmax - t₀) ≤ tmax - t₀ := min_le_right _ _
    linarith
  have hsub_outer_orig : Icc (t₀ - T_outer) (t₀ + T_outer) ⊆ Icc tmin tmax :=
    Icc_subset_Icc (by linarith) (by linarith)
  set ρ_outer : ℝ := (r : ℝ) / 2 with hρ_outer_def
  have hρ_outer_pos : 0 < ρ_outer := by rw [hρ_outer_def]; linarith
  have hρ_outer_le_r : ρ_outer ≤ (r : ℝ) := by rw [hρ_outer_def]; linarith
  set ρ_outerN : ℝ≥0 := ⟨ρ_outer, le_of_lt hρ_outer_pos⟩ with hρ_outerN_def
  have hρ_outerN_eq : (ρ_outerN : ℝ) = ρ_outer := rfl
  set Slab_Φ_outer : Set (E × ℝ) :=
    closedBall x₀ ρ_outer ×ˢ Icc (t₀ - T_outer) (t₀ + T_outer) with hSlab_Φ_outer_def
  have hSlab_Φ_outer_compact : IsCompact Slab_Φ_outer :=
    (isCompact_closedBall x₀ ρ_outer).prod isCompact_Icc
  have hSlab_Φ_outer_ne : Slab_Φ_outer.Nonempty :=
    ⟨(x₀, t₀), Metric.mem_closedBall_self (le_of_lt hρ_outer_pos),
      ⟨by linarith, by linarith⟩⟩
  have hSlab_Φ_outer_sub_orig : Slab_Φ_outer ⊆ closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax := by
    exact Set.prod_mono (closedBall_subset_closedBall hρ_outer_le_r) hsub_outer_orig
  have hΦ_cont_slab : ContinuousOn Φ Slab_Φ_outer :=
    hΦ.continuousOn.mono hSlab_Φ_outer_sub_orig
  have h_Φ_norm_cont : ContinuousOn (fun p : E × ℝ => ‖Φ p - x₀‖) Slab_Φ_outer := by
    have h_sub_cont : ContinuousOn (fun p : E × ℝ => Φ p - x₀) Slab_Φ_outer :=
      hΦ_cont_slab.sub continuousOn_const
    exact continuous_norm.comp_continuousOn h_sub_cont
  rcases hSlab_Φ_outer_compact.exists_isMaxOn hSlab_Φ_outer_ne h_Φ_norm_cont
    with ⟨pmax_R, _, hpmax_R⟩
  set R_Φ_image_pre : ℝ := ‖Φ pmax_R - x₀‖ with hR_Φ_image_pre_def
  have hR_Φ_image_pre_nn : 0 ≤ R_Φ_image_pre := norm_nonneg _
  have hR_Φ_image_pre_bd : ∀ p ∈ Slab_Φ_outer, ‖Φ p - x₀‖ ≤ R_Φ_image_pre :=
    fun p hp => hpmax_R hp
  set r₀_lip : ℝ := R_Φ_image_pre + 1 with hr₀_lip_def
  have hr₀_lip_pos : 0 < r₀_lip := by rw [hr₀_lip_def]; linarith
  have hr₀_lip_ge_Φ : R_Φ_image_pre ≤ r₀_lip := by rw [hr₀_lip_def]; linarith
  set Slab_f : Set (ℝ × E) :=
    Icc (t₀ - T_outer) (t₀ + T_outer) ×ˢ closedBall x₀ r₀_lip with hSlab_f_def
  have hSlab_f_compact : IsCompact Slab_f :=
    isCompact_Icc.prod (isCompact_closedBall x₀ r₀_lip)
  have hSlab_f_ne : Slab_f.Nonempty :=
    ⟨(t₀, x₀), ⟨by linarith, by linarith⟩, Metric.mem_closedBall_self (le_of_lt hr₀_lip_pos)⟩
  have hpartial_f : ContDiffOn ℝ 0 (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) :=
    contDiffOn_partial_fderiv_of_succ (f := f) (k := (0 : ℕ∞))
      (by simpa using hf_C1)
  have hpartial_f_cont : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) Slab_f :=
    hpartial_f.continuousOn.mono (subset_univ _)
  have hpartial_f_norm_cont : ContinuousOn (fun p : ℝ × E => ‖fderiv ℝ (f p.1) p.2‖) Slab_f :=
    continuous_norm.comp_continuousOn hpartial_f_cont
  rcases hSlab_f_compact.exists_isMaxOn hSlab_f_ne hpartial_f_norm_cont
    with ⟨pmax_K, _, hpmax_K⟩
  set K_pre : ℝ := ‖fderiv ℝ (f pmax_K.1) pmax_K.2‖ with hK_pre_def
  have hK_pre_nn : 0 ≤ K_pre := norm_nonneg _
  have hK_pre_bd : ∀ p ∈ Slab_f, ‖fderiv ℝ (f p.1) p.2‖ ≤ K_pre := fun p hp => hpmax_K hp
  set K_orig : ℝ := K_pre + 1 with hK_orig_def
  have hK_orig_pos : 0 < K_orig := by rw [hK_orig_def]; linarith
  have hK_orig_nn : 0 ≤ K_orig := le_of_lt hK_orig_pos
  set T_mid : ℝ := min (T_outer * 3 / 4) (1 / (2 * K_orig)) with hT_mid_def
  have hT_mid_pos : 0 < T_mid := by
    have hleft : 0 < T_outer * 3 / 4 := by positivity
    have hright : 0 < 1 / (2 * K_orig) := by positivity
    exact lt_min hleft hright
  have hT_mid_lt_outer : T_mid < T_outer := by
    have h1 : T_mid ≤ T_outer * 3 / 4 := min_le_left _ _
    linarith
  have hKT_mid : K_orig * T_mid < 1 := by
    have h1 : T_mid ≤ 1 / (2 * K_orig) := min_le_right _ _
    have h2 : K_orig * T_mid ≤ K_orig * (1 / (2 * K_orig)) :=
      mul_le_mul_of_nonneg_left h1 hK_orig_nn
    have h3 : K_orig * (1 / (2 * K_orig)) = 1 / 2 := by field_simp
    linarith
  set T_final : ℝ := T_mid / 2 with hT_final_def
  have hT_final_pos : 0 < T_final := by rw [hT_final_def]; linarith
  have hT_final_lt_mid : T_final < T_mid := by rw [hT_final_def]; linarith
  set ρ_mid : ℝ := ρ_outer * 3 / 4 with hρ_mid_def
  have hρ_mid_pos : 0 < ρ_mid := by rw [hρ_mid_def]; positivity
  have hρ_mid_lt_outer : ρ_mid < ρ_outer := by rw [hρ_mid_def]; linarith
  set ρ_inner : ℝ := ρ_outer / 2 with hρ_inner_def
  have hρ_inner_pos : 0 < ρ_inner := by rw [hρ_inner_def]; linarith
  have hρ_inner_lt_mid : ρ_inner < ρ_mid := by
    rw [hρ_inner_def, hρ_mid_def]; linarith
  set ρ_innerN : ℝ≥0 := ⟨ρ_inner, le_of_lt hρ_inner_pos⟩
  set ρ_midN : ℝ≥0 := ⟨ρ_mid, le_of_lt hρ_mid_pos⟩
  have hρ_innerN_eq : (ρ_innerN : ℝ) = ρ_inner := rfl
  have hρ_midN_eq : (ρ_midN : ℝ) = ρ_mid := rfl
  have hρ_outerN_le_r : (ρ_outerN : ℝ) ≤ (r : ℝ) := by
    rw [hρ_outerN_eq]; exact hρ_outer_le_r
  have hρ_innerN_lt_midN : (ρ_innerN : ℝ) < (ρ_midN : ℝ) := by
    rw [hρ_innerN_eq, hρ_midN_eq]; exact hρ_inner_lt_mid
  have hρ_midN_lt_outerN : (ρ_midN : ℝ) < (ρ_outerN : ℝ) := by
    rw [hρ_midN_eq, hρ_outerN_eq]; exact hρ_mid_lt_outer
  set r'_φ : ℝ≥0 := ⟨ρ_outer / 2, by positivity⟩
  have hr'_φ_pos : (0 : ℝ) < (r'_φ : ℝ) := by
    change 0 < ρ_outer / 2
    linarith
  have hρρ'_φ_outer : (ρ_outerN : ℝ) + (r'_φ : ℝ) ≤ (r : ℝ) := by
    rw [hρ_outerN_eq]
    change ρ_outer + ρ_outer / 2 ≤ (r : ℝ)
    have h_eq : ρ_outer + ρ_outer / 2 = ρ_outer * 3 / 2 := by ring
    rw [h_eq, hρ_outer_def]
    linarith
  have hρρ'_φ : (ρ_midN : ℝ) + (r'_φ : ℝ) ≤ (r : ℝ) := by
    have h1 : (ρ_midN : ℝ) + (r'_φ : ℝ) ≤ (ρ_outerN : ℝ) + (r'_φ : ℝ) := by
      linarith [hρ_midN_lt_outerN]
    linarith [hρρ'_φ_outer]
  have hA_bd_outer : ∀ x ∈ closedBall x₀ (ρ_outerN : ℝ),
      ∀ τ ∈ Icc (t₀ - T_outer) (t₀ + T_outer),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ K_orig := by
    intro x hx τ hτ
    have hx_closed_ρ_outer : x ∈ closedBall x₀ ρ_outer := by
      change dist x x₀ ≤ ρ_outer
      rw [mem_closedBall] at hx
      exact hx
    have h_pair_in_outer : ((x, τ) : E × ℝ) ∈ Slab_Φ_outer :=
      ⟨hx_closed_ρ_outer, hτ⟩
    have h_orbit_in_r₀ : Φ ⟨x, τ⟩ ∈ closedBall x₀ r₀_lip := by
      have h_pre : ‖Φ (x, τ) - x₀‖ ≤ R_Φ_image_pre := hR_Φ_image_pre_bd _ h_pair_in_outer
      rw [mem_closedBall, dist_eq_norm]
      exact le_trans h_pre hr₀_lip_ge_Φ
    have h_pair_in_f : ((τ, Φ ⟨x, τ⟩) : ℝ × E) ∈ Slab_f := ⟨hτ, h_orbit_in_r₀⟩
    have h_pre : ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ K_pre :=
      hK_pre_bd ((τ, Φ ⟨x, τ⟩) : ℝ × E) h_pair_in_f
    linarith
  have h_fderiv_cont : ContinuousOn (fderiv ℝ Φ)
      ((ball x₀ (ρ_innerN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final)) :=
    continuousOn_fderiv_flow_of_isLocalFlow hΦ hf_C1
      hT_final_pos hT_final_lt_mid hT_mid_lt_outer hK_orig_nn hKT_mid hsub_outer_orig
      hr'_φ_pos hρ_innerN_lt_midN hρ_midN_lt_outerN hρρ'_φ hρ_outerN_le_r hA_bd_outer
  set Y : E × ℝ → (E →L[ℝ] E) := fun q => (CE.symm (fderiv ℝ Φ q)).1 with hY_def
  have hY_cont : ContinuousOn Y
      ((ball x₀ (ρ_innerN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final)) := by
    have h1 : ContinuousOn (fun q => CE.symm (fderiv ℝ Φ q))
        ((ball x₀ (ρ_innerN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final)) :=
      CE.symm.continuous.comp_continuousOn h_fderiv_cont
    exact continuous_fst.comp_continuousOn h1
  have hY_C0 : ContDiffOn ℝ 0 Y
      ((ball x₀ (ρ_innerN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final)) :=
    contDiffOn_zero.mpr hY_cont
  have h_fderiv_eq : ∀ q ∈ ((ball x₀ (ρ_innerN : ℝ)) ×ˢ Ioo (t₀ - T_final) (t₀ + T_final)),
      fderiv ℝ Φ q = (Y q).coprod (timePieceFn f Φ q) := by
    intro q hq
    rcases hq with ⟨hq_x, hq_t⟩
    obtain ⟨x, t⟩ := q
    rw [mem_ball] at hq_x
    have hx_cb_inner : x ∈ closedBall x₀ (ρ_innerN : ℝ) := mem_closedBall.mpr (le_of_lt hq_x)
    have hx_cb_mid : x ∈ closedBall x₀ (ρ_midN : ℝ) :=
      closedBall_subset_closedBall (le_of_lt hρ_innerN_lt_midN) hx_cb_inner
    have hx_cb_outer : x ∈ closedBall x₀ (ρ_outerN : ℝ) :=
      closedBall_subset_closedBall (le_of_lt hρ_midN_lt_outerN) hx_cb_mid
    have ht_Ioo_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) := by
      exact ⟨by linarith [hq_t.1, hT_final_lt_mid],
        by linarith [hq_t.2, hT_final_lt_mid]⟩
    have hsub_mid_orig : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := by
      have hsub_mid_outer : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc (t₀ - T_outer) (t₀ + T_outer) :=
        Icc_subset_Icc (by linarith) (by linarith)
      exact hsub_mid_outer.trans hsub_outer_orig
    have hA_bd_mid : ∀ y ∈ closedBall x₀ (ρ_outerN : ℝ),
        ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
          ‖fderiv ℝ (f τ) (Φ ⟨y, τ⟩)‖ ≤ K_orig := by
      intro y hy τ hτ
      have hτ_outer : τ ∈ Icc (t₀ - T_outer) (t₀ + T_outer) := by
        exact ⟨by linarith [hτ.1, hT_mid_lt_outer],
          by linarith [hτ.2, hT_mid_lt_outer]⟩
      exact hA_bd_outer y hy τ hτ_outer
    have h_fd := hasFDerivAt_flow_jointly_at (ρ := ρ_outerN) hΦ hf_C1
      hT_mid_pos hK_orig_nn hKT_mid hsub_mid_orig hr'_φ_pos hρρ'_φ_outer hA_bd_mid
      hx_cb_outer ht_Ioo_mid
    have hfd_eq : fderiv ℝ Φ (x, t) =
        (variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
            hT_mid_pos hK_orig_nn hKT_mid
            (((((hΦ.restrict_center_of_norm_le
                (x₁ := x) (r' := r'_φ) (by
                  rw [mem_closedBall] at hx_cb_outer
                  have hx_le : dist x x₀ ≤ (ρ_outerN : ℝ) := hx_cb_outer
                  linarith))).continuousOn_fderiv_along_orbit hf_C1 x
              (Metric.mem_closedBall_self
                (by exact_mod_cast (le_of_lt hr'_φ_pos))))).mono hsub_mid_orig)
            (fun τ hτ => hA_bd_mid x hx_cb_outer τ hτ)
            (Ioo_subset_Icc_self ht_Ioo_mid)).coprod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))) := h_fd.fderiv
    have h_timePiece_eq : (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))
        = timePieceFn f Φ (x, t) := rfl
    set Lmap : E →L[ℝ] E :=
      variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
        hT_mid_pos hK_orig_nn hKT_mid
        (((((hΦ.restrict_center_of_norm_le
            (x₁ := x) (r' := r'_φ) (by
              rw [mem_closedBall] at hx_cb_outer
              have hx_le : dist x x₀ ≤ (ρ_outerN : ℝ) := hx_cb_outer
              linarith))).continuousOn_fderiv_along_orbit hf_C1 x
          (Metric.mem_closedBall_self
            (by exact_mod_cast (le_of_lt hr'_φ_pos))))).mono hsub_mid_orig)
        (fun τ hτ => hA_bd_mid x hx_cb_outer τ hτ)
        (Ioo_subset_Icc_self ht_Ioo_mid) with hLmap_def
    set Lti : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))
      with hLti_def
    have hfd_eq' : fderiv ℝ Φ (x, t) = Lmap.coprod Lti := hfd_eq
    have hCE_apply : CE (Lmap, Lti) = Lmap.coprod Lti := rfl
    have hCE_inv : CE.symm (Lmap.coprod Lti) = (Lmap, Lti) := by
      rw [← hCE_apply]
      exact CE.symm_apply_apply (Lmap, Lti)
    have hY_eq : Y (x, t) = Lmap := by
      change (CE.symm (fderiv ℝ Φ (x, t))).1 = Lmap
      rw [hfd_eq', hCE_inv]
    rw [hfd_eq', hY_eq, ← h_timePiece_eq]
  exact ⟨T_final, ρ_innerN, hT_final_pos, hρ_inner_pos, Y,
    { contDiffOn := hY_C0, fderiv_eq := h_fderiv_eq }⟩

end LevelZeroWitness

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/ZerothOrderExistence.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/LinearMapSmoothness.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section ParameterizedCkWitness

theorem exists_isVariationalFlowProjection_of_C
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
    {Φ : E × ℝ → E}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (ht₀_Ioo : t₀ ∈ Set.Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    (k : ℕ)
    (hf_C : ContDiffOn ℝ ((k : ℕ∞) + 1) (Function.uncurry f)
      (Set.univ : Set (ℝ × E))) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (Y : E × ℝ → (E →L[ℝ] E)),
      IsVariationalFlowProjection hΦ T ρ Y (k : ℕ∞) := by
  classical
  suffices haux : ∀ (k : ℕ) (E : Type _) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [FiniteDimensional ℝ E]
      {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
      {Φ : E × ℝ → E}
      (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
      (_ht₀_Ioo : t₀ ∈ Set.Ioo tmin tmax)
      (_hr_pos : (0 : ℝ) < (r : ℝ))
      (_hf_C : ContDiffOn ℝ ((k : ℕ∞) + 1) (Function.uncurry f)
        (Set.univ : Set (ℝ × E))),
      ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
        (Y : E × ℝ → (E →L[ℝ] E)),
        IsVariationalFlowProjection hΦ T ρ Y (k : ℕ∞) by
    exact haux k E hΦ ht₀_Ioo hr_pos hf_C
  clear hΦ ht₀_Ioo hr_pos hf_C
  intro k
  induction k with
  | zero =>
      intro E _ _ _ _ f t₀ x₀ r tmin tmax Φ hΦ ht₀_Ioo hr_pos hf_C
      have hf_C1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ : Set (ℝ × E)) := by
        simpa using hf_C
      have h_witness := exists_isVariationalFlowProjection_zero_of_C1
        hΦ ht₀_Ioo hr_pos hf_C1
      obtain ⟨T, ρ, hT, hρ, Y, hY⟩ := h_witness
      refine ⟨T, ρ, hT, hρ, Y, ?_⟩
      have h_zero : ((0 : ℕ) : ℕ∞) = (0 : ℕ∞) := by norm_cast
      rw [h_zero]
      exact hY
  | succ n IH =>
      intro E _ _ _ _ f t₀ x₀ r tmin tmax Φ hΦ ht₀_Ioo hr_pos hf_C
      have h_eq_succ_plus_one : (((n + 1 : ℕ) : ℕ∞) + 1 : WithTop ℕ∞) =
          ((n : ℕ∞) + 2 : WithTop ℕ∞) := by push_cast; ring
      have hf_Cn_plus_2 : ContDiffOn ℝ ((n : ℕ∞) + 2)
          (Function.uncurry f) (Set.univ : Set (ℝ × E)) := by
        have := hf_C
        rw [h_eq_succ_plus_one] at this
        exact this
      have hf_C1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ : Set (ℝ × E)) := by
        refine hf_Cn_plus_2.of_le ?_
        have h1 : (1 : WithTop ℕ∞) ≤ 2 := by decide
        have h2 : (2 : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) + 2 := le_add_self
        exact le_trans h1 h2
      have hf_Cn_plus_2_as_succ : ContDiffOn ℝ (((n : ℕ∞) + 1) + 1)
          (Function.uncurry f) (Set.univ : Set (ℝ × E)) := by
        have h_eq_wt :
            ((((n : ℕ∞) : WithTop ℕ∞) + 1) + 1 : WithTop ℕ∞) =
            (((n : ℕ∞) : WithTop ℕ∞) + 2 : WithTop ℕ∞) := by
          have h2 : ((2 : WithTop ℕ∞) = 1 + 1) := by decide
          rw [h2, ← add_assoc]
        rw [h_eq_wt]
        exact hf_Cn_plus_2
      have h_augmentedVectorField_Cn_plus_1 :
          ContDiffOn ℝ ((n : ℕ∞) + 1) (Function.uncurry (augmentedVectorField f))
            (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
        augmentedVectorField_uncurry_contDiff (k := ((n : ℕ∞) + 1)) hf_Cn_plus_2_as_succ
      have h_augmentedVectorField_C1 : ContDiffOn ℝ 1 (Function.uncurry (augmentedVectorField f))
          (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
        refine h_augmentedVectorField_Cn_plus_1.of_le ?_
        have h1 : (1 : ℕ∞) ≤ (n : ℕ∞) + 1 := le_add_self
        exact_mod_cast h1
      obtain ⟨R_aug, ε_aug, hR_aug_pos, hε_aug_pos, aΦ, haΦ⟩ :=
        exists_isLocalFlow_of_contDiffOn_univ (augmentedVectorField f) h_augmentedVectorField_C1 t₀
          (x₀, ContinuousLinearMap.id ℝ E)
      have hR_aug_R : (0 : ℝ) < (R_aug : ℝ) := by exact_mod_cast hR_aug_pos
      have ht₀_a_Ioo : t₀ ∈ Set.Ioo (t₀ - ε_aug) (t₀ + ε_aug) :=
        ⟨by linarith, by linarith⟩
      have hIH := IH (E × (E →L[ℝ] E)) (f := augmentedVectorField f) (t₀ := t₀)
        (x₀ := (x₀, ContinuousLinearMap.id ℝ E)) (r := R_aug)
        (tmin := t₀ - ε_aug) (tmax := t₀ + ε_aug) (Φ := aΦ)
        haΦ ht₀_a_Ioo hR_aug_R h_augmentedVectorField_Cn_plus_1
      obtain ⟨T_ih, ρ_ih, hT_ih_pos, hρ_ih_pos, Y_ih, hY_ih⟩ := hIH
      have h_succ := exists_isVariationalFlowProjection_succ_C_step
        (f := f) (t₀ := t₀) (x₀ := x₀) (r := r) (tmin := tmin) (tmax := tmax)
        (Φ := Φ) hΦ ht₀_Ioo hr_pos n hf_Cn_plus_2
        (R_aug := R_aug) (tmin_a := t₀ - ε_aug) (tmax_a := t₀ + ε_aug)
        (aΦ := aΦ) haΦ ht₀_a_Ioo hR_aug_R
        (T_ih := T_ih) (ρ_ih := ρ_ih) (Y_ih := Y_ih)
        hT_ih_pos hρ_ih_pos hY_ih
      obtain ⟨T, ρ, hT, hρ, Y, hY⟩ := h_succ
      refine ⟨T, ρ, hT, hρ, Y, ?_⟩
      have h_lvl : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; ring
      rw [h_lvl]
      exact hY

end ParameterizedCkWitness


end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/LinearMapSmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Solution.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

section ShortIntervalExistence

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem exists_linearODE_solution_of_short
    {A : ℝ → (G →L[ℝ] G)} {h₀ : ℝ} {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn A (Icc (h₀ - T) (h₀ + T)))
    (hA_bd : ∀ t ∈ Icc (h₀ - T) (h₀ + T), ‖A t‖ ≤ M)
    (Z₀ : G) :
    ∃ Z : ℝ → G, Z h₀ = Z₀ ∧
      ∀ t ∈ Icc (h₀ - T) (h₀ + T), HasDerivWithinAt Z (A t (Z t))
        (Icc (h₀ - T) (h₀ + T)) t := by
  set v : ℝ → G → G := fun t y => A t y with hv_def
  set r₀ : ℝ := ‖Z₀‖ with hr₀_def
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have h1mMT_pos : 0 < 1 - M * T := by linarith
  set a₀ : ℝ := (r₀ + 1) / (1 - M * T) with ha₀_def
  have ha₀_pos : 0 < a₀ := div_pos (by linarith [hr₀_nn]) h1mMT_pos
  have ha₀_nn : 0 ≤ a₀ := le_of_lt ha₀_pos
  have hMaT_le : M * a₀ * T ≤ a₀ - r₀ := by
    have hkey : a₀ * (1 - M * T) = r₀ + 1 := by
      rw [ha₀_def]; field_simp
    have h1 : a₀ - M * a₀ * T = r₀ + 1 := by
      have : a₀ - M * a₀ * T = a₀ * (1 - M * T) := by ring
      rw [this, hkey]
    linarith
  let tmin : ℝ := h₀ - T
  let tmax : ℝ := h₀ + T
  have htmin_le_t₀ : tmin ≤ h₀ := by change h₀ - T ≤ h₀; linarith
  have ht₀_le_tmax : h₀ ≤ tmax := by change h₀ ≤ h₀ + T; linarith
  let t₀Icc : Icc tmin tmax := ⟨h₀, ⟨htmin_le_t₀, ht₀_le_tmax⟩⟩
  let aN : ℝ≥0 := NNReal.mk a₀ ha₀_nn
  let rN : ℝ≥0 := NNReal.mk r₀ hr₀_nn
  let LN : ℝ≥0 := NNReal.mk (M * a₀) (mul_nonneg hM ha₀_nn)
  let KN : ℝ≥0 := NNReal.mk M hM
  have hpl : IsPicardLindelof v t₀Icc (0 : G) aN rN LN KN := by
    refine
    { lipschitzOnWith := ?_,
      continuousOn := ?_,
      norm_le := ?_,
      mul_max_le := ?_ }
    · intro t ht
      have hAτ_bd : ‖A t‖ ≤ M := hA_bd t ht
      have hlip : LipschitzWith KN (A t) := (A t).lipschitzWith_of_opNorm_le hAτ_bd
      exact hlip.lipschitzOnWith (s := closedBall (0 : G) aN)
    · intro y _
      have happly : Continuous (fun B : G →L[ℝ] G => B y) :=
        (ContinuousLinearMap.apply ℝ G y).continuous
      exact happly.comp_continuousOn hA_cont
    · intro t ht y hy
      have hAt_bd : ‖A t‖ ≤ M := hA_bd t ht
      have hy_norm : ‖y‖ ≤ a₀ := by
        have hy' : ‖y‖ ≤ (aN : ℝ) := by
          simpa only [mem_closedBall_zero_iff] using hy
        simpa only [aN, NNReal.coe_mk] using hy'
      change ‖v t y‖ ≤ (LN : ℝ)
      calc ‖v t y‖ = ‖A t y‖ := rfl
        _ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ M * a₀ := mul_le_mul hAt_bd hy_norm (norm_nonneg _) hM
    · change (LN : ℝ) * max (tmax - h₀) (h₀ - tmin) ≤ (aN : ℝ) - (rN : ℝ)
      have hmax_eq : max (tmax - h₀) (h₀ - tmin) = T := by
        have h1 : tmax - h₀ = T := by change (h₀ + T) - h₀ = T; ring
        have h2 : h₀ - tmin = T := by change h₀ - (h₀ - T) = T; ring
        rw [h1, h2]; exact max_self _
      rw [hmax_eq]
      change M * a₀ * T ≤ a₀ - r₀
      exact hMaT_le
  have hZ₀_mem : Z₀ ∈ closedBall (0 : G) rN := by
    rw [mem_closedBall_zero_iff]; change ‖Z₀‖ ≤ r₀; rfl
  obtain ⟨Z, hZ_initial, hZ_deriv⟩ :=
    hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hZ₀_mem
  exact ⟨Z, hZ_initial, hZ_deriv⟩

end ShortIntervalExistence

section Uniqueness

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem linearODE_unique_on_Ioo
    {A : ℝ → (G →L[ℝ] G)} {a b h₀ : ℝ}
    (ht₀ : h₀ ∈ Ioo a b)
    (hA_cont : ContinuousOn A (Ioo a b))
    {Z₁ Z₂ : ℝ → G}
    (hZ₁ : ∀ t ∈ Ioo a b, HasDerivAt Z₁ (A t (Z₁ t)) t)
    (hZ₂ : ∀ t ∈ Ioo a b, HasDerivAt Z₂ (A t (Z₂ t)) t)
    (heq : Z₁ h₀ = Z₂ h₀) :
    EqOn Z₁ Z₂ (Ioo a b) := by
  intro t ht
  let v : ℝ → G → G := fun t y => A t y
  set a' := (a + min t h₀) / 2 with ha'
  set b' := (b + max t h₀) / 2 with hb'
  have hmin_lt : a < min t h₀ := lt_min ht.1 ht₀.1
  have hmax_lt : max t h₀ < b := max_lt ht.2 ht₀.2
  have hmin_le_t : min t h₀ ≤ t := min_le_left _ _
  have hmin_le_t₀ : min t h₀ ≤ h₀ := min_le_right _ _
  have ht_le_max : t ≤ max t h₀ := le_max_left _ _
  have ht₀_le_max : h₀ ≤ max t h₀ := le_max_right _ _
  have ha'_lt_min : a' < min t h₀ := by rw [ha']; linarith
  have ha_lt_a' : a < a' := by rw [ha']; linarith
  have hmax_lt_b' : max t h₀ < b' := by rw [hb']; linarith
  have hb'_lt_b : b' < b := by rw [hb']; linarith
  have hsub : Ioo a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_trans ha_lt_a' hs.1, lt_trans hs.2 hb'_lt_b⟩
  have ht_mem' : t ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_min hmin_le_t, lt_of_le_of_lt ht_le_max hmax_lt_b'⟩
  have ht₀_mem' : h₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_min hmin_le_t₀, lt_of_le_of_lt ht₀_le_max hmax_lt_b'⟩
  have hab_le : a' ≤ b' := le_of_lt (lt_trans ha'_lt_min (lt_of_le_of_lt hmin_le_t
    (lt_of_lt_of_le ht_mem'.2 (le_refl _))))
  have hIcc_sub : Icc a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le ha_lt_a' hs.1, lt_of_le_of_lt hs.2 hb'_lt_b⟩
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc a' b', ‖A τ‖ ≤ M := by
    have hcont' : ContinuousOn A (Icc a' b') := hA_cont.mono hIcc_sub
    have hcont_norm : ContinuousOn (fun τ => ‖A τ‖) (Icc a' b') :=
      continuous_norm.comp_continuousOn hcont'
    have hcpt : IsCompact (Icc a' b') := isCompact_Icc
    have hne : (Icc a' b').Nonempty := ⟨a', left_mem_Icc.mpr hab_le⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨τ₁, _, hτ₁_max⟩
    exact ⟨‖A τ₁‖, norm_nonneg _, fun τ hτ => hτ₁_max hτ⟩
  obtain ⟨M, hM_nn, hMbd⟩ := hbd
  let K : ℝ≥0 := ⟨M, hM_nn⟩
  have hv_lip : ∀ τ ∈ Ioo a' b', LipschitzOnWith K (v τ) univ := by
    intro τ hτ
    have hlip : LipschitzWith K (A τ) :=
      (A τ).lipschitzWith_of_opNorm_le (hMbd τ (Ioo_subset_Icc_self hτ))
    exact (LipschitzWith.lipschitzOnWith (s := (univ : Set G)) hlip)
  exact (ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => univ) (K := K)
    hv_lip ht₀_mem'
    (fun τ hτ => ⟨hZ₁ τ (hsub hτ), mem_univ _⟩)
    (fun τ hτ => ⟨hZ₂ τ (hsub hτ), mem_univ _⟩)
    heq) ht_mem'

end Uniqueness

section InvariantRange

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem _root_.ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_eq_comp
    {W : ℝ → F →L[ℝ] G} {C : ℝ → F →L[ℝ] F} {a b : ℝ}
    (hC : ContinuousOn C (Ioo a b))
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W ((W t).comp (C t)) t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (W s).range = (W t).range := by
  have hle : ∀ {u v : ℝ}, u ∈ Ioo a b → v ∈ Ioo a b →
      (W v).range ≤ (W u).range := by
    intro u v hu hv y hy
    let S : Submodule ℝ G := (W u).range
    let _ : FiniteDimensional ℝ S := by
      dsimp [S]
      infer_instance
    let _ : IsClosed (S : Set G) := Submodule.closed_of_finiteDimensional S
    let Q : G →L[ℝ] G ⧸ S := S.mkQL
    let Z : ℝ → F →L[ℝ] G ⧸ S := fun τ => Q.comp (W τ)
    let R : ℝ → (F →L[ℝ] G ⧸ S) →L[ℝ] F →L[ℝ] G ⧸ S :=
      fun τ => (ContinuousLinearMap.compL ℝ F F (G ⧸ S)).flip (C τ)
    have hR : ContinuousOn R (Ioo a b) :=
      (ContinuousLinearMap.compL ℝ F F (G ⧸ S)).flip.continuous.comp_continuousOn hC
    have hZ : ∀ τ ∈ Ioo a b, HasDerivAt Z (R τ (Z τ)) τ := by
      intro τ hτ
      have h := (hasDerivAt_const (τ) Q).clm_comp (hW τ hτ)
      simpa [Z, R, ContinuousLinearMap.comp_assoc] using h
    have hzero : ∀ τ ∈ Ioo a b,
        HasDerivAt (fun _ : ℝ => (0 : F →L[ℝ] G ⧸ S))
          (R τ ((fun _ : ℝ => (0 : F →L[ℝ] G ⧸ S)) τ)) τ := by
      intro τ hτ
      simpa using (hasDerivAt_const (τ) (0 : F →L[ℝ] G ⧸ S))
    have hinit : Z u = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
    have huniq := linearODE_unique_on_Ioo hu hR hZ hzero hinit
    rcases hy with ⟨x, rfl⟩
    have hz := congrArg (fun L : F →L[ℝ] G ⧸ S => L x) (huniq hv)
    exact (Submodule.Quotient.mk_eq_zero S).mp (by simpa [Z, Q] using hz)
  exact le_antisymm (hle ht hs) (hle hs ht)

theorem _root_.ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_of_injective_of_deriv_range_le
    [FiniteDimensional ℝ G]
    {W D : ℝ → F →L[ℝ] G} {a b : ℝ}
    (hD : ContinuousOn D (Ioo a b))
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W (D t) t)
    (hinj : ∀ t ∈ Ioo a b, Injective (W t))
    (hrange : ∀ t ∈ Ioo a b, (D t).range ≤ (W t).range)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (W s).range = (W t).range := by
  have hlocal : IsLocallyConstant (fun u : Ioo a b => (W u).range) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    let hleft :=
      ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hinj u u.property)
    let L : G →L[ℝ] F := hleft.leftInverse
    let B : ℝ → F →L[ℝ] F := fun τ => L.comp (W τ)
    have hBu : B u = 1 := by
      ext x
      exact hleft.leftInverse_leftInverse x
    have hB_cont : ContinuousAt B u := by
      have hcomp : ContinuousAt (fun T : F →L[ℝ] G => L.comp T) (W u) :=
        ((ContinuousLinearMap.compL ℝ F G F) L).continuous.continuousAt
      change ContinuousAt ((fun T : F →L[ℝ] G => L.comp T) ∘ W) (u : ℝ)
      exact hcomp.comp (hW u u.property).continuousAt
    have hunit_nhds : {τ : ℝ | IsUnit (B τ)} ∈ 𝓝 (u : ℝ) := by
      change B ⁻¹' {T : F →L[ℝ] F | IsUnit T} ∈ 𝓝 (u : ℝ)
      apply hB_cont.preimage_mem_nhds
      rw [hBu]
      exact Units.isOpen.mem_nhds isUnit_one
    have hgood : {τ : ℝ | IsUnit (B τ)} ∩ Ioo a b ∈ 𝓝 (u : ℝ) :=
      inter_mem hunit_nhds (isOpen_Ioo.mem_nhds u.property)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood
    have hinterval : Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) ⊆
        {τ : ℝ | IsUnit (B τ)} ∩ Ioo a b := by
      simpa only [← Real.ball_eq_Ioo] using hball
    let C : ℝ → F →L[ℝ] F := fun τ =>
      Ring.inverse (B τ) * L.comp (D τ)
    have hC : ContinuousOn C (Ioo ((u : ℝ) - ε) ((u : ℝ) + ε)) := by
      intro τ hτ
      have hτgood := hinterval hτ
      have hBτ_cont : ContinuousAt B τ := by
        have hcomp : ContinuousAt (fun T : F →L[ℝ] G => L.comp T) (W τ) :=
          ((ContinuousLinearMap.compL ℝ F G F) L).continuous.continuousAt
        change ContinuousAt ((fun T : F →L[ℝ] G => L.comp T) ∘ W) τ
        exact hcomp.comp (hW τ hτgood.2).continuousAt
      have hinv_cont : ContinuousAt Ring.inverse (B τ) := by
        simpa only [hτgood.1.unit_spec] using
          (NormedRing.inverse_continuousAt hτgood.1.unit)
      have hLD_cont : ContinuousAt (fun q => L.comp (D q)) τ := by
        have hcomp : ContinuousAt (fun T : F →L[ℝ] G => L.comp T) (D τ) :=
          ((ContinuousLinearMap.compL ℝ F G F) L).continuous.continuousAt
        exact hcomp.comp (hD.continuousAt (isOpen_Ioo.mem_nhds hτgood.2))
      exact ((hinv_cont.comp hBτ_cont).mul hLD_cont).continuousWithinAt
    have hfactor : ∀ τ ∈ Ioo ((u : ℝ) - ε) ((u : ℝ) + ε),
        (W τ).comp (C τ) = D τ := by
      intro τ hτ
      have hτgood := hinterval hτ
      ext y
      obtain ⟨x, hx⟩ := hrange τ hτgood.2 ⟨y, rfl⟩
      have hcancel : Ring.inverse (B τ) (B τ x) = x := by
        have h := congrArg (fun T : F →L[ℝ] F => T x)
          (Ring.inverse_mul_cancel (B τ) hτgood.1)
        simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
      have hLD : L (D τ y) = B τ x := by
        calc
          L (D τ y) = L (W τ x) := congrArg L hx.symm
          _ = B τ x := rfl
      calc
        (W τ).comp (C τ) y = W τ (Ring.inverse (B τ) (L (D τ y))) := by
          rfl
        _ = W τ (Ring.inverse (B τ) (B τ x)) := by rw [hLD]
        _ = W τ x := by rw [hcancel]
        _ = D τ y := hx
    have hW_local : ∀ τ ∈ Ioo ((u : ℝ) - ε) ((u : ℝ) + ε),
        HasDerivAt W ((W τ).comp (C τ)) τ := by
      intro τ hτ
      rw [hfactor τ hτ]
      exact hW τ (hinterval hτ).2
    have hu_local : (u : ℝ) ∈ Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) := by
      constructor <;> linarith
    have hlocal_nhds : Subtype.val ⁻¹'
        Ioo ((u : ℝ) - ε) ((u : ℝ) + ε) ∈ 𝓝 u :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hu_local)
    filter_upwards [hlocal_nhds] with v hv
    exact ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_eq_comp hC hW_local hv hu_local
  let hpre : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact hlocal.apply_eq_of_isPreconnected (@isPreconnected_univ _ _ hpre)
    (x := ⟨s, hs⟩) (y := ⟨t, ht⟩) trivial trivial

theorem _root_.Submodule.span_range_eq_on_Ioo_of_hasDerivAt_of_linearIndependent_of_deriv_mem
    {ι : Type*} [Finite ι] [FiniteDimensional ℝ G]
    {w w' : ι → ℝ → G} {a b : ℝ}
    (hw' : ∀ i, ContinuousOn (w' i) (Ioo a b))
    (hw : ∀ i t, t ∈ Ioo a b → HasDerivAt (w i) (w' i t) t)
    (hli : ∀ t ∈ Ioo a b, LinearIndependent ℝ (fun i => w i t))
    (hmem : ∀ i t, t ∈ Ioo a b →
      w' i t ∈ Submodule.span ℝ (Set.range fun j => w j t))
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    Submodule.span ℝ (Set.range fun i => w i s) =
      Submodule.span ℝ (Set.range fun i => w i t) := by
  let _ := Fintype.ofFinite ι
  let term : ι → G →L[ℝ] ((ι → ℝ) →L[ℝ] G) := fun i =>
    (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) G) (ContinuousLinearMap.proj i)
  let W : ℝ → (ι → ℝ) →L[ℝ] G := fun τ => ∑ i, term i (w i τ)
  let D : ℝ → (ι → ℝ) →L[ℝ] G := fun τ => ∑ i, term i (w' i τ)
  have hD : ContinuousOn D (Ioo a b) := by
    apply continuousOn_finsetSum
    intro i hi
    exact (term i).continuous.comp_continuousOn (hw' i)
  have hW : ∀ τ ∈ Ioo a b, HasDerivAt W (D τ) τ := by
    intro τ hτ
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => by
      have hi := (term i).hasFDerivAt.comp_hasDerivAt τ (hw i τ hτ)
      simpa only [Function.comp_apply] using hi)
    change HasDerivAt (fun q => ∑ i, term i (w i q)) (∑ i, term i (w' i τ)) τ
    have hfun : (∑ i, (term i : G → ((ι → ℝ) →L[ℝ] G)) ∘ w i) =
        fun q => ∑ i, term i (w i q) := by
      funext q
      simp only [Finset.sum_apply, Function.comp_apply]
    rw [← hfun]
    exact hsum
  have hW_apply (τ : ℝ) (c : ι → ℝ) :
      W τ c = ∑ i, c i • w i τ := by
    simp [W, term]
  have hD_apply (τ : ℝ) (c : ι → ℝ) :
      D τ c = ∑ i, c i • w' i τ := by
    simp [D, term]
  have hinj : ∀ τ ∈ Ioo a b, Injective (W τ) := by
    intro τ hτ c d hcd
    apply sub_eq_zero.mp
    apply funext
    intro i
    have hsum : ∑ j, (c - d) j • w j τ = 0 := by
      calc
        ∑ j, (c - d) j • w j τ = W τ (c - d) := (hW_apply τ (c - d)).symm
        _ = W τ c - W τ d := map_sub (W τ) c d
        _ = 0 := sub_eq_zero.mpr hcd
    exact (Fintype.linearIndependent_iff.mp (hli τ hτ)) (c - d) hsum i
  have hW_range (τ : ℝ) :
      (W τ).range = Submodule.span ℝ (Set.range fun i => w i τ) := by
    rw [← Fintype.range_linearCombination]
    congr 1
    ext c
    exact hW_apply τ c
  have hD_range (τ : ℝ) :
      (D τ).range = Submodule.span ℝ (Set.range fun i => w' i τ) := by
    rw [← Fintype.range_linearCombination]
    congr 1
    ext c
    exact hD_apply τ c
  have hrange : ∀ τ ∈ Ioo a b, (D τ).range ≤ (W τ).range := by
    intro τ hτ
    rw [hD_range, hW_range, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i τ hτ
  rw [← hW_range s, ← hW_range t]
  exact ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_of_injective_of_deriv_range_le
    hD hW hinj hrange hs ht

theorem _root_.ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_frame_ode
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    {A : ℝ → H →L[ℝ] H} {W : ℝ → F →L[ℝ] H}
    {C : ℝ → F →L[ℝ] F} {a b : ℝ}
    (hC : ContinuousOn C (Ioo a b))
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W ((W t).comp (C t)) t)
    (hker : ∀ t ∈ Ioo a b, (W t).range = (A t).ker)
    (hsymm : ∀ t ∈ Ioo a b, (A t).toLinearMap.IsSymmetric)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s).ker = (A t).ker ∧ (A s).range = (A t).range := by
  have hframe : (W s).range = (W t).range :=
    ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_eq_comp hC hW hs ht
  have hkernel : (A s).ker = (A t).ker := by
    rw [← hker s hs, ← hker t ht]
    exact hframe
  refine ⟨hkernel, ?_⟩
  have horth : (A s).rangeᗮ = (A t).rangeᗮ := by
    rw [(hsymm s hs).orthogonal_range, (hsymm t ht).orthogonal_range]
    exact hkernel
  have horthorth := congrArg (fun K : Submodule ℝ H => Kᗮ) horth
  simpa using horthorth

theorem _root_.ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_frame_deriv_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    {A : ℝ → H →L[ℝ] H} {W D : ℝ → F →L[ℝ] H} {a b : ℝ}
    (hD : ContinuousOn D (Ioo a b))
    (hW : ∀ t ∈ Ioo a b, HasDerivAt W (D t) t)
    (hinj : ∀ t ∈ Ioo a b, Injective (W t))
    (hderiv : ∀ t ∈ Ioo a b, (D t).range ≤ (W t).range)
    (hker : ∀ t ∈ Ioo a b, (W t).range = (A t).ker)
    (hsymm : ∀ t ∈ Ioo a b, (A t).toLinearMap.IsSymmetric)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s).ker = (A t).ker ∧ (A s).range = (A t).range := by
  have hframe : (W s).range = (W t).range :=
    ContinuousLinearMap.range_eq_on_Ioo_of_hasDerivAt_of_injective_of_deriv_range_le
      hD hW hinj hderiv hs ht
  have hkernel : (A s).ker = (A t).ker := by
    rw [← hker s hs, ← hker t ht]
    exact hframe
  refine ⟨hkernel, ?_⟩
  have horth : (A s).rangeᗮ = (A t).rangeᗮ := by
    rw [(hsymm s hs).orthogonal_range, (hsymm t ht).orthogonal_range]
    exact hkernel
  have horthorth := congrArg (fun K : Submodule ℝ H => Kᗮ) horth
  simpa using horthorth

theorem _root_.ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_kernel_frame_deriv_annihilation
    {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {A A' : ℝ → H →L[ℝ] H} {w w' : ι → ℝ → H} {a b : ℝ}
    (hw' : ∀ i, ContinuousOn (w' i) (Ioo a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hw : ∀ i t, t ∈ Ioo a b → HasDerivAt (w i) (w' i t) t)
    (hli : ∀ t ∈ Ioo a b, LinearIndependent ℝ (fun i => w i t))
    (hker : ∀ t ∈ Ioo a b,
      Submodule.span ℝ (Set.range fun i => w i t) = (A t).ker)
    (hann : ∀ t ∈ Ioo a b, ∀ v, v ∈ (A t).ker → A' t v = 0)
    (hsymm : ∀ t ∈ Ioo a b, (A t).toLinearMap.IsSymmetric)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s).ker = (A t).ker ∧ (A s).range = (A t).range := by
  have hderiv_mem : ∀ i τ, τ ∈ Ioo a b →
      w' i τ ∈ Submodule.span ℝ (Set.range fun j => w j τ) := by
    intro i τ hτ
    have hwi : w i τ ∈ (A τ).ker := by
      rw [← hker τ hτ]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hprod := (hA τ hτ).clm_apply (hw i τ hτ)
    have hevent : (fun q => A q (w i q)) =ᶠ[𝓝 τ]
        (fun _ => (0 : H)) := by
      filter_upwards [isOpen_Ioo.eventually_mem hτ] with q hq
      apply LinearMap.mem_ker.mp
      rw [← hker q hq]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hzero : HasDerivAt (fun q => A q (w i q)) 0 τ :=
      (hasDerivAt_const τ (0 : H)).congr_of_eventuallyEq hevent
    have hsum : A' τ (w i τ) + A τ (w' i τ) = 0 := hprod.unique hzero
    rw [hann τ hτ (w i τ) hwi, zero_add] at hsum
    rw [hker τ hτ]
    exact LinearMap.mem_ker.mpr hsum
  have hkernel : (A s).ker = (A t).ker := by
    rw [← hker s hs, ← hker t ht]
    exact Submodule.span_range_eq_on_Ioo_of_hasDerivAt_of_linearIndependent_of_deriv_mem
      hw' hw hli hderiv_mem hs ht
  refine ⟨hkernel, ?_⟩
  have horth : (A s).rangeᗮ = (A t).rangeᗮ := by
    rw [(hsymm s hs).orthogonal_range, (hsymm t ht).orthogonal_range]
    exact hkernel
  have horthorth := congrArg (fun K : Submodule ℝ H => Kᗮ) horth
  simpa using horthorth

theorem _root_.ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_contDiffOn_kernel_frame_deriv_annihilation
    {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {A : ℝ → H →L[ℝ] H} {w : ι → ℝ → H} {a b : ℝ}
    (hA : ContDiffOn ℝ 1 A (Ioo a b))
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) (Ioo a b))
    (hli : ∀ t ∈ Ioo a b, LinearIndependent ℝ (fun i => w i t))
    (hker : ∀ t ∈ Ioo a b,
      Submodule.span ℝ (Set.range fun i => w i t) = (A t).ker)
    (hann : ∀ t ∈ Ioo a b, ∀ v, v ∈ (A t).ker → deriv A t v = 0)
    (hsymm : ∀ t ∈ Ioo a b, (A t).toLinearMap.IsSymmetric)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (A s).ker = (A t).ker ∧ (A s).range = (A t).range := by
  apply ContinuousLinearMap.ker_and_range_eq_on_Ioo_of_kernel_frame_deriv_annihilation
    (A' := deriv A) (w' := fun i => deriv (w i))
  · intro i
    exact (hw i).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  · intro τ hτ
    exact ((hA τ hτ).contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt
      (by norm_num) |>.hasDerivAt
  · intro i τ hτ
    exact (((hw i) τ hτ).contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt
      (by norm_num) |>.hasDerivAt
  · exact hli
  · exact hker
  · exact hann
  · exact hsymm
  · exact hs
  · exact ht

end InvariantRange

section SolutionOperator

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

def HasLinearODESolution
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) (x : F) : Prop :=
  ∃ Z : ℝ → G, Z h₀ = Z₀ x ∧ ∀ t ∈ Ioo a b, HasDerivAt Z (A x t (Z t)) t

noncomputable def linearODESolution
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) :
    F → ℝ → G := by
  classical
  exact fun x =>
    if h : HasLinearODESolution A a b h₀ Z₀ x then
      Classical.choose h
    else
      fun _ => Z₀ x

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace G] in
@[simp]
theorem linearODESolution_initial
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G) (x : F) :
    linearODESolution A a b h₀ Z₀ x h₀ = Z₀ x := by
  unfold linearODESolution
  by_cases h : HasLinearODESolution A a b h₀ Z₀ x
  · simp only [dite_eq_left h]
    exact (Classical.choose_spec h).1
  · simp only [dite_eq_right h]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace G] in
theorem linearODESolution_hasDerivAt_of_hasSolution
    (A : F → ℝ → (G →L[ℝ] G)) (a b h₀ : ℝ) (Z₀ : F → G)
    {x : F} (hx : HasLinearODESolution A a b h₀ Z₀ x) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (linearODESolution A a b h₀ Z₀ x ·)
      (A x t (linearODESolution A a b h₀ Z₀ x t)) t := by
  have hZ_eq : linearODESolution A a b h₀ Z₀ x = Classical.choose hx := by
    unfold linearODESolution
    simp only [dite_eq_left hx]
  rw [hZ_eq]
  exact (Classical.choose_spec hx).2 t ht

end SolutionOperator

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Solution.lean ======
