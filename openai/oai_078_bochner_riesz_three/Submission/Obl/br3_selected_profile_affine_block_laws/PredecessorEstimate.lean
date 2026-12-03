/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PredecessorEstimate.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseStatistics
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteLocalization
import Submission.Obl.br3_selected_profile_affine_block_laws.SupportedEstimates

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem positiveConditionalAperture_signature {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ) (q : PositiveCoarseCell F N) :
    let G := positiveConditionalAperture F hρ hρ1 hba N q
    (fun i => ∑ j, G.p i j) = coarseParticleLaw F N q.val ∧
      G.V = coarseLocalVelocity F N q.val ∧ G.A₀ = coarseLocalPosition F N q.val := by
  classical
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · funext i
    unfold coarseParticleLaw
    rw [ite_eq_left (positiveCoarseCell_pos F N q)]
    rfl
  · funext i
    change rescale (ρ ^ b * dyadicTimeWidth N)
      (coarsePositionCenter F N q.val)
      (F.A₀ i + coarseTimeCenter F N q.val • F.V i) = _
    unfold coarseLocalPosition
    rw [Real.rpow_add hρ, dyadicTimeDepth_width hρ hρ1]
    rfl

/-- The universal rate supplies the root comparison for every actual
positive coarse-cell system, uniformly in all finite alphabets. -/
theorem uniform_conditional_local_root {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a : ℝ) (hb : 0 ≤ b) (hba : b ≤ a), a + t ≤ L → L ≤ K →
      ∀ F : ApertureTable γ ρ t L b a, ∀ N : ℕ,
      τ ≤ t - dyadicTimeDepth ρ N → ∀ q : PositiveCoarseCell F N,
      let G := positiveConditionalAperture F hρ
        (lt_of_lt_of_le hsmall (min_le_right _ _)) hba N q
      apertureTableScore γ ρ G.b G.a G.c G.p ≤
        rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
          (coarseParticleLaw F N q.val) (coarseLocalVelocity F N q.val)
          (coarseLocalPosition F N q.val) + β * (t - dyadicTimeDepth ρ N) + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_supported_supremum hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a hb hba hatL hLK F N htime q
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hr : 0 ≤ dyadicTimeDepth ρ N := by
    unfold dyadicTimeDepth
    positivity
  let G := positiveConditionalAperture F hρ hρ1 hba N q
  have hhor : (a - b) + (t - dyadicTimeDepth ρ N) ≤ L - b - dyadicTimeDepth ρ N := by
    linarith
  have hh := Hρ ρ hρ hsmall (t - dyadicTimeDepth ρ N) (L - b - dyadicTimeDepth ρ N)
    htime (by linarith) (by linarith) (G.extendHorizon hhor)
  change apertureTableScore γ ρ G.b G.a G.c G.p -
    rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
      (fun i => ∑ j, G.p i j) G.V G.A₀ ≤ β * (t - dyadicTimeDepth ρ N) + κ at hh
  obtain ⟨hμ, hV, hA⟩ := positiveConditionalAperture_signature F hρ hρ1 hba N q
  rw [hμ, hV, hA] at hh
  have hbound : apertureTableScore γ ρ G.b G.a G.c G.p ≤
      rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
        (coarseParticleLaw F N q.val) (coarseLocalVelocity F N q.val)
        (coarseLocalPosition F N q.val) + β * (t - dyadicTimeDepth ρ N) + κ := by
    calc
      _ ≤ (β * (t - dyadicTimeDepth ρ N) + κ) +
          rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
            (coarseParticleLaw F N q.val) (coarseLocalVelocity F N q.val)
            (coarseLocalPosition F N q.val) := sub_le_iff_le_add.mp hh
      _ = _ := by ring
  exact hbound

/-- The actual predecessor loses only the local rate and the displayed
finite errors. No independence or predecessor score is assumed. -/
theorem coarseRootPredecessor_lower {γ β ρ t L b a κ η : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (N : ℕ) (hwidth : ρ ^ t ≤ dyadicTimeWidth N)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) (O : CoarseRootFamily F N)
    (hnear : ∀ q, rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
      (coarseParticleLaw F N q) (coarseLocalVelocity F N q) (coarseLocalPosition F N q) - η <
        (O q).score)
    (Hlocal : ∀ q : PositiveCoarseCell F N,
      let G := positiveConditionalAperture F hρ hρ1 hba N q
      apertureTableScore γ ρ G.b G.a G.c G.p ≤
        rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
          (coarseParticleLaw F N q.val) (coarseLocalVelocity F N q.val)
          (coarseLocalPosition F N q.val) + β * (t - dyadicTimeDepth ρ N) + κ) :
    F.score ≤ (coarseRootPredecessor F hρ hρ1 hb N hnorm O).score γ +
      β * (t - dyadicTimeDepth ρ N) + κ + η + Real.log 14641 / Real.log (1 / ρ) := by
  classical
  let err := β * (t - dyadicTimeDepth ρ N) + κ + η
  have hpoint (q : PositiveCoarseCell F N) :
      let G := positiveConditionalAperture F hρ hρ1 hba N q
      apertureTableScore γ ρ G.b G.a G.c G.p ≤ (O q.val).score + err := by
    have hl := Hlocal q
    have hn := hnear q.val
    dsimp only at hl ⊢
    dsimp only [err]
    linarith
  have havg := sum_le_sum (s := univ) (fun q _ =>
    mul_le_mul_of_nonneg_left (hpoint q) (positiveCoarseCell_pos F N q).le)
  simp only [mul_add, sum_add_distrib, ← sum_mul, positiveCoarseCells_sum, one_mul] at havg
  have hroots : (∑ q : PositiveCoarseCell F N, coarseMass F N q.val * (O q.val).score) =
      ∑ q, coarseMass F N q * (O q).score := by
    rw [Finset.sum_coe_sort (positiveCoarseCells F N) (fun q => coarseMass F N q * (O q).score)]
    apply sum_subset (subset_univ _)
    intro q _ hq
    have hnot : ¬0 < coarseMass F N q := by simpa only [positiveCoarseCells, mem_filter, mem_univ, true_and] using hq
    rw [coarseMass_eq_zero F N q hnot, zero_mul]
  rw [hroots, positiveConditionalAperture_score_average F hρ hρ1 hba N] at havg
  have hsplit := finite_localization_score F hρ hρ1 hba N hwidth
  have hpred := coarseRootPredecessor_score_obs F hρ hρ1 hb N hnorm O
  simp only [] at hsplit
  dsimp only [err] at havg
  linarith

/-- A uniform finite backward step with an explicitly constructed root
family and predecessor. The precision is chosen before all finite systems. -/
theorem uniform_exists_root_predecessor {γ β K τ κ η : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (hκ : 0 < κ) (hη : 0 < η)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a : ℝ) (hb : 0 ≤ b) (hba : b ≤ a), a + t ≤ L → L ≤ K →
      ∀ (F : ApertureTable γ ρ t L b a) (N : ℕ),
      τ ≤ t - dyadicTimeDepth ρ N →
      ∀ hnorm : (∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2),
      ∃ O : CoarseRootFamily F N,
        F.score ≤ (coarseRootPredecessor F hρ
          (hsmall.trans_le (min_le_right _ _)) hb N hnorm O).score γ +
          β * (t - dyadicTimeDepth ρ N) + κ + η + Real.log 14641 / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_conditional_local_root hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a hb hba hatL hLK F N htime hnorm
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hH : 0 ≤ L - b - dyadicTimeDepth ρ N := by linarith
  obtain ⟨O, hO⟩ := exists_coarse_root_family F hρ hρ1 hγ.le hγ1.le N hH hη
  have hwidth : ρ ^ t ≤ dyadicTimeWidth N := by
    rw [← dyadicTimeDepth_width hρ hρ1]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  exact ⟨O, coarseRootPredecessor_lower F hρ hρ1 hb hba N hwidth hnorm O hO
    (Hρ ρ hρ hsmall t L b a hb hba hatL hLK F N htime)⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
