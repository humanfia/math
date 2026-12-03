/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/VariableStandardization.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/VariableStandardization.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

-- Adapted from this LOT tree: o063, branch x0237, commit a9d671e.
-- Submission/Obl/br3_compact_positive_aspect_rate_improvement/VariableStandardization.lean, written by session x0237.
-- Relocated into this obligation; accepted libraries are imported directly.

import Submission.Obl.br3_selected_profile_affine_block_laws.FixedStandardization
import Submission.Obl.br3_variable_shape_cap_standardization.VariableShape
import Submission.Obl.br3_particle_predictable_angle_localization.CapPullback

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (FiniteBound)
open Submission.Obl.br3_fixed_shape_cap_standardization (CapMassBound logTransport)
open Submission.Obl.br3_transport_score_row_conditioning (tscore)
open Submission.Obl.br3_variable_shape_cap_standardization

/-- Standardization at an arbitrary additive rate for varying column shapes.
The cap weight is still `γ`, and the duration cost is `β * t`. -/
theorem finiteBound_uniform_variable {γ β κ K τ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
        (V A₀ : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
        c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (b j + t)) (e ^ (a j + t))) →
      CapMassBound e γ L μ V A₀ h →
      (∑ j, ν j * apertureWeight γ (b j) (a j)) -
        logTransport p μ ν c / Real.log (1 / e) ≤ h + β * t + κ := by
  classical
  let ξ : ℝ := κ / 6
  have hξ : 0 < ξ := div_pos hκ (by norm_num)
  let N : ℕ := shapeBinCount ξ K
  let Λ : ℝ := Real.log ((N * N : ℕ) : ℝ)
  obtain ⟨e₁, he₁, H₁⟩ := finiteBound_uniform_fixed (κ := κ / 3)
    (by positivity) hτ hτK Hbase
  obtain ⟨e₂, he₂, H₂⟩ := exists_precision_threshold
    (C := 4 * Λ + Real.log 16) (κ := κ / 3) (by positivity)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro e he heSmall t L hτt htL hLK n m p μ ν V A₀ b a c r z w h
    hp hprob hrow hcol hshape hsep hcompat hcap
  have he1 : e < 1 := heSmall.trans_le (min_le_right _ _)
  have hee₁ : e < min e₁ 1 := heSmall.trans_le (min_le_min_right 1 (min_le_left _ _))
  have hee₂ : e < min e₂ 1 := heSmall.trans_le (min_le_min_right 1 (min_le_right _ _))
  let ℓ : ℝ := Real.log (1 / e)
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div he).mpr he1)
  have ht : 0 < t := hτ.trans_le hτt
  have haK (j : Fin m) : a j ≤ K := by linarith [(hshape j).2.2.1]
  let tag (j : Fin m) := shapeBinTag ξ K (b j) (a j) hξ (hshape j).2.1 (haK j)
  let ζ : Fin m → Fin (N * N) := fun j => finProdFinEquiv (tag j)
  let B : Fin (N * N) → ℝ := fun y => ξ * ((finProdFinEquiv.symm y).1 : ℕ)
  let A : Fin (N * N) → ℝ := fun y => ξ * ((finProdFinEquiv.symm y).2 : ℕ)
  have hBtag (j : Fin m) : B (ζ j) = roundedDepth ξ (b j) := by
    simp only [B, ζ, Equiv.symm_apply_apply, tag, shapeBinTag, roundedDepth]
  have hAtag (j : Fin m) : A (ζ j) = roundedDepth ξ (a j) := by
    simp only [A, ζ, Equiv.symm_apply_apply, tag, shapeBinTag, roundedDepth]
  let π : Fin (N * N) → ℝ := tagMass p ζ
  let ω : Fin m → ℝ := fun j => apertureWeight γ (b j) (a j)
  have hμ (i : Fin n) : 0 ≤ μ i := by rw [hrow]; exact sum_nonneg (fun j _ => hp i j)
  have hscore : (∑ j, ν j * apertureWeight γ (b j) (a j)) - logTransport p μ ν c / ℓ =
      tscore ω c ℓ p := frozen_score_eq_tscore p μ ν ω c ℓ hrow hcol
  change (∑ j, ν j * apertureWeight γ (b j) (a j)) - logTransport p μ ν c / ℓ ≤ _
  rw [hscore]
  have hsplit := tscore_le_tag_mixture ζ ω c hℓ hp hprob
  have hcomponent (y : Fin (N * N)) :
      π y * tscore ω c ℓ (tagRestr p ζ y) ≤
        π y * (h + Real.log (16 / π y) / ℓ + β * t + κ / 3 + 2 * ξ) := by
    rcases (tagMass_nonneg ζ hp y).eq_or_lt with hzero | hpos
    · change tagMass p ζ y * _ ≤ tagMass p ζ y * _
      rw [← hzero]
      simp
    apply mul_le_mul_of_nonneg_left _ hpos.le
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, ζ j₀ = y := by
      by_contra hnone
      push Not at hnone
      have hz : tagMass p ζ y = 0 := by simp [tagMass, tagRow, hnone]
      linarith
    let q := tagRestr p ζ y
    have hq : ∀ i j, 0 ≤ q i j := tagRestr_nonneg ζ hp y
    have hqsum : (∑ i, ∑ j, q i j) = 1 := sum_tagRestr ζ y hpos
    have hsupport (i : Fin n) (j : Fin m) (hij : 0 < q i j) : ζ j = y ∧ 0 < p i j := by
      by_cases hj : ζ j = y
      · exact ⟨hj, (div_pos_iff_of_pos_right hpos).mp (by simpa [q, tagRestr, hj] using hij)⟩
      · simp [q, tagRestr, hj] at hij
    have hB0 : 0 ≤ B y := mul_nonneg hξ.le (Nat.cast_nonneg _)
    have hBA : B y ≤ A y := by
      rw [← hj₀, hBtag, hAtag]
      exact roundedDepth_mono hξ (hshape j₀).2.1
    have hAL : A y + t ≤ L := by
      rw [← hj₀, hAtag]
      have hb := roundedDepth_bounds hξ ((hshape j₀).1.trans (hshape j₀).2.1)
      linarith [hb.2.1, (hshape j₀).2.2.1]
    have hqcomp (i : Fin n) (j : Fin m) (hij : 0 < q i j) :
        InRectangle (V i) (z j) (r j) (e ^ B y) (e ^ A y) ∧
        InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B y + t)) (e ^ (A y + t)) := by
      obtain ⟨hj, hpij⟩ := hsupport i j hij
      have hc := hcompat i j hpij
      have hh := rounded_shape_compatible hξ he he1.le (hshape j).1
        ((hshape j).1.trans (hshape j).2.1) (V i) (A₀ i) (z j) (w j) (r j) (c j) hc.1 hc.2
      rwa [← hBtag j, ← hAtag j, hj] at hh
    have hdom (i : Fin n) : (∑ j, q i j) ≤ μ i / π y := by
      rw [hrow i]
      exact tagRestr_row_le ζ hp y i
    have hstretch (v : ℂ) :
        Submission.Obl.br3_particle_predictable_angle_localization.stretch 1 1 0 v = v := by
      apply Complex.ext <;>
        simp [Submission.Obl.br3_particle_predictable_angle_localization.stretch,
          Submission.Obl.br3_particle_predictable_angle_localization.compress]
    have hc := Submission.Obl.br3_particle_predictable_angle_localization.capMassBound_stretch
      (d := 0) (lam := π y) (Q := 1) he he1 hγ.le le_rfl hpos (by simp) 0 0 hμ hdom hcap
    have hqcap : CapMassBound e γ L (fun i => ∑ j, q i j) V A₀
        (h + Real.log (16 / π y) / ℓ) := by
      simpa only [Submission.Lib.BR3RateModel.CapMassBound, CapMassBound, ℓ,
        Real.rpow_zero, hstretch, mul_zero, sub_zero] using hc
    have hbound := H₁ e he hee₁ t L hτt htL hLK (B y) (A y) hB0 hBA hAL n m q
      (fun i => ∑ j, q i j) (fun j => ∑ i, q i j) V A₀ c r z w
      (h + Real.log (16 / π y) / ℓ) hq hqsum (fun _ => rfl) (fun _ => rfl)
      (fun j => ⟨(hshape j).2.2.2.1, (hshape j).2.2.2.2⟩) hsep hqcomp hqcap
    have hweight : (∑ j, (∑ i, q i j) * ω j) ≤ apertureWeight γ (B y) (A y) + 2 * ξ := by
      have hpoint (i : Fin n) (j : Fin m) : q i j * ω j ≤
          q i j * (apertureWeight γ (B y) (A y) + 2 * ξ) := by
        rcases (hq i j).eq_or_lt with hz | hqpos
        · rw [← hz]; simp
        · have hj := (hsupport i j hqpos).1
          apply mul_le_mul_of_nonneg_left _ hqpos.le
          have hh := apertureWeight_rounding_loss hξ hγ.le hγ1.le (hshape j).1
            ((hshape j).1.trans (hshape j).2.1)
          change apertureWeight γ (b j) (a j) ≤ _
          rwa [← hBtag j, ← hAtag j, hj] at hh
      have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hpoint i j))
      rw [sum_comm] at hh
      simp only [← sum_mul] at hh
      rw [hqsum, one_mul] at hh
      exact hh
    have heq := frozen_score_eq_tscore q (fun i => ∑ j, q i j) (fun j => ∑ i, q i j)
      ω c ℓ (fun _ => rfl) (fun _ => rfl)
    change (∑ j, (∑ i, q i j) * ω j) - logTransport q (fun i => ∑ j, q i j)
      (fun j => ∑ i, q i j) c / ℓ = tscore ω c ℓ q at heq
    change apertureWeight γ (B y) (A y) - logTransport q (fun i => ∑ j, q i j)
      (fun j => ∑ i, q i j) c / ℓ ≤ _ at hbound
    linarith only [heq, hweight, hbound]
  have hπsum : (∑ y, π y) = 1 := by dsimp [π]; rw [sum_tagMass, hprob]
  have hent : -(∑ y, π y * Real.log (π y)) ≤ Λ := by
    have hh := sum_mul_log_mass_le π (fun y => tagMass_nonneg ζ hp y)
    simpa only [hπsum, Real.log_one, zero_sub, mul_neg, sum_neg_distrib,
      Fintype.card_fin, one_mul] using hh
  have hlogs : (∑ y, π y * Real.log (16 / π y)) = Real.log 16 - ∑ y, π y * Real.log (π y) := by
    have hpnt (y : Fin (N * N)) : π y * Real.log (16 / π y) =
        π y * Real.log 16 - π y * Real.log (π y) := by
      by_cases hy : π y = 0
      · simp [hy]
      · rw [Real.log_div (by norm_num) hy]; ring
    simp_rw [hpnt]
    rw [sum_sub_distrib, ← sum_mul, hπsum, one_mul]
  have havg : (∑ y, π y * (h + Real.log (16 / π y) / ℓ + β * t + κ / 3 + 2 * ξ)) =
      h + β * t + κ / 3 + 2 * ξ + (∑ y, π y * Real.log (16 / π y)) / ℓ := by
    have heq (y : Fin (N * N)) : π y * (h + Real.log (16 / π y) / ℓ + β * t + κ / 3 + 2 * ξ) =
        π y * (h + β * t + κ / 3 + 2 * ξ) + π y * Real.log (16 / π y) / ℓ := by ring
    simp_rw [heq]
    rw [sum_add_distrib, ← sum_mul, hπsum, one_mul, sum_div]
  have havg_bound := sum_le_sum (s := univ) (fun y _ => hcomponent y)
  rw [havg, hlogs] at havg_bound
  have hent_div := div_le_div_of_nonneg_right hent hℓ.le
  have herr := H₂ e he hee₂
  have hξκ : 2 * ξ = κ / 3 := by dsimp [ξ]; ring
  change tscore ω c ℓ p ≤ ∑ y, π y * tscore ω c ℓ (tagRestr p ζ y) + 3 * Λ / ℓ at hsplit
  change (4 * Λ + Real.log 16) / ℓ < κ / 3 at herr
  rw [hξκ] at havg_bound
  simp only [sub_div, add_div, neg_div, mul_div_assoc] at havg_bound hent_div herr hsplit
  linarith only [hsplit, havg_bound, hent_div, herr]

end Submission.Obl.br3_selected_profile_affine_block_laws
