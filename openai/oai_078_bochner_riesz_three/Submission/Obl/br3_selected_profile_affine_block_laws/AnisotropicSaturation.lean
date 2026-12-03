/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicSaturation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicComposition

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_isotropic_uniform_rate_gap

attribute [local instance] anisotropicObservationDecidableEq

variable {γ ρ t L b a d : ℝ}

noncomputable def anisoRootMean (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) : ℝ :=
  ∑ q, anisoMass F N d q * rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
    (anisoParticleLaw F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q)

noncomputable def anisoCoarseScore (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) : ℝ :=
  apertureWeight γ b (b + d) +
    (2 * Obs.condEnt (Function.uncurry F.p) (fun ω => dyadicTimeCell N (F.c ω.2)) Prod.fst -
      Obs.mutInf (Function.uncurry F.p) Prod.fst (anisoObservation F N d)) / Real.log (1 / ρ)

noncomputable def anisoAngularEntropy (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) : ℝ :=
  Obs.condEnt (Function.uncurry F.p) (fun ω => gridIndex (16 * ρ ^ d) (F.r ω.2))
    (fun ω => (ω.1, dyadicTimeCell N (F.c ω.2)))

lemma capMassBound_eq_of_heq {n m : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {μ' : Fin m → ℝ} {V A : Fin n → ℂ} {V' A' : Fin m → ℂ}
    (hn : n = m) (hμ : HEq μ μ') (hV : HEq V V') (hA : HEq A A') :
    CapMassBound ρ γ L μ V A h ↔ CapMassBound ρ γ L μ' V' A' h := by
  subst m
  rw [eq_of_heq hμ, eq_of_heq hV, eq_of_heq hA]

/-- The earlier aperture bound controls the mean of the ACTUAL local
root suprema, with only the single finite pullback-cover cost. -/
theorem uniform_anisoRootMean_upper {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a d : ℝ) (F : ApertureTable γ ρ t L b a) (N : ℕ),
      0 ≤ b → 0 ≤ d → d ≤ a - b → a + t ≤ L → L ≤ K →
      τ ≤ dyadicTimeDepth ρ N → dyadicTimeDepth ρ N ≤ t →
      (∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) →
      anisoCoarseScore F N d + anisoRootMean F N d ≤
        F.level + β * dyadicTimeDepth ρ N + κ + Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a d F N hb hd hde hhat hLK htime hrt hnorm
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨O, hnear⟩ := exists_anisoRootFamily F N d hρ hρ1 hγ.le hγ1.le (by linarith) hη
  obtain ⟨G, hn, hμ, hV, hA, _, hs⟩ := exists_anisoRootComposition F N d hρ hρ1 hγ.le hb hd hnorm O
  have Hcap : CapMassBound ρ γ (a + t) F.μ F.V F.A₀ F.level := by
    intro B A R Z W hB hBA hA hR
    exact F.cap B A R Z W hB hBA (hA.trans hhat) hR
  have HcapG : CapMassBound ρ γ (a + t) G.μ G.V G.A₀ F.level :=
    (capMassBound_eq_of_heq hn hμ hV hA).mpr Hcap
  have hg := Hρ ρ hρ hsmall _ _ htime (by linarith) (by linarith) G F.level HcapG
  have hm := sum_le_sum (s := univ) (fun q _ => mul_le_mul_of_nonneg_left
    (show rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
      (anisoParticleLaw F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) ≤
        (O q).score + η by linarith [hnear q]) (anisoMass_nonneg F N d q))
  simp only [mul_add, sum_add_distrib, ← sum_mul, anisoMass_sum F N d, one_mul] at hm
  change anisoRootMean F N d ≤ _ at hm
  change anisoCoarseScore F N d + _ ≤ _ at hs
  linarith only [hm, hs, hg]

/-- Apply a compact-aspect improvement to each actual conditional
residual aperture, then average without a cell-mass loss. -/
theorem uniform_anisoLocalization_root {γ β E K τ κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (H : FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a d : ℝ) (F : ApertureTable γ ρ t L b a) (N : ℕ),
      0 ≤ d → d ≤ a - b → τ ≤ t - dyadicTimeDepth ρ N →
      a - b - d + (t - dyadicTimeDepth ρ N) ≤ K →
      (a - b - d) / (t - dyadicTimeDepth ρ N) ≤ E →
      F.score ≤ anisoCoarseScore F N d + anisoRootMean F N d + β * (t - dyadicTimeDepth ρ N) + κ +
        (2 * anisoAngularEntropy F N d + Real.log (515 ^ 4 : ℕ) + 7 * Real.log 16) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_anisoConditional_root_on_aspect hγ hγ1 hτ hτK hκ H
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a d F N hd hde htime hhor haspect
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hp (q : AnisoCell F N d) : anisoMass F N d q *
      apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c (anisoConditionalTable F N d q) ≤
      anisoMass F N d q * (apertureWeight γ b (b + d) +
        rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
          (anisoParticleLaw F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) +
        β * (t - dyadicTimeDepth ρ N) + κ + 7 * Real.log 16 / Real.log (1 / ρ)) := by
    by_cases hq : 0 < anisoMass F N d q
    · have hh := Hρ ρ hρ hsmall t L b a d F N q hq hd hde htime hhor haspect
      rw [← anisoParticleLaw_eq F N d q hq] at hh
      exact mul_le_mul_of_nonneg_left hh hq.le
    · rw [anisoMass_eq_zero F N d q hq, zero_mul, zero_mul]
  have havg := sum_le_sum (s := univ) (fun q _ => hp q)
  simp only [mul_add, sum_add_distrib, ← sum_mul, anisoMass_sum F N d, one_mul] at havg
  have hwidth : ρ ^ t ≤ dyadicTimeWidth N := by
    rw [← dyadicTimeDepth_width hρ hρ1]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hs := anisoLocalization_score F N hρ hρ1 hd hde hwidth
  change F.score ≤ _ + _ + (2 * anisoAngularEntropy F N d + _) / _ at hs
  unfold anisoCoarseScore anisoRootMean
  linear_combination (norm := ring_nf) hs + havg
  norm_num

/-- A strict compact-aspect improvement forces a positive defect unless
there is genuine angular uncertainty at the earlier time. All local root
and aperture tests are constructed internally. -/
theorem uniform_anisotropic_aspect_obstruction {γ β ε E K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbetter : FiniteBound γ (β - ε) E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a d : ℝ) (F : ApertureTable γ ρ t L b a) (N : ℕ),
      0 ≤ b → 0 ≤ d → d ≤ a - b → a + t ≤ L → L ≤ K →
      τ ≤ dyadicTimeDepth ρ N → τ ≤ t - dyadicTimeDepth ρ N →
      (a - b - d) / (t - dyadicTimeDepth ρ N) ≤ E →
      (∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) →
      ε * (t - dyadicTimeDepth ρ N) ≤ F.level + β * t - F.score + 2 * κ +
        (2 * anisoAngularEntropy F N d + Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ₀⟩ := uniform_anisoRootMean_upper hγ hγ1 hτ hτK hκ Hbase
  obtain ⟨ρ₁, hρ₁, Hρ₁⟩ := uniform_anisoLocalization_root hγ.le hγ1.le hτ hτK hκ Hbetter
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, ?_⟩
  intro ρ hρ hsmall t L b a d F N hb hd hde hhat hLK hr htime haspect hnorm
  have hs₀ : ρ < min ρ₀ 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hsmall.trans_le (min_le_right _ _))
  have hs₁ : ρ < min ρ₁ 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hsmall.trans_le (min_le_right _ _))
  have hupper := Hρ₀ ρ hρ hs₀ t L b a d F N hb hd hde hhat hLK hr (by linarith) hnorm
  have hlower := Hρ₁ ρ hρ hs₁ t L b a d F N hd hde htime (by linarith) haspect
  linear_combination (norm := ring_nf) hupper + hlower
  norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws
