import Submission.Obl.br3_affine_block_law_closure_rules.PairDirectionCaps
import Submission.Obl.br3_affine_block_law_closure_rules.SelectedPairBase

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)
    (T : DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin)

/-- At full precision, the selected actual pair law supplies a separated
common chart and all-radius direction caps with arbitrarily small loss. -/
theorem pair_direction_data_of_profiles (hs : 0 < s)
    (hFull : ∀ i d, 0 ≤ d → d ≤ 1 → s * d ≤ T.profile i d) :
    ∀ ε : ℝ, 0 < ε → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧
      ∃ D : GroupedBlockLaw r A s σ ρ ε, Nonempty (PairDirectionData D ε) := by
  intro ε hε ρ₀ hρ₀
  let ρ := fun k => S.ρ (T.index k)
  let κ := fun k => S.κ (T.index k)
  have hρ (k : ℕ) : 0 < ρ k := S.precision_pos _
  have hρhalf (k : ℕ) : ρ k ≤ 1 / 2 := S.precision_half _
  have hρ1 (k : ℕ) : ρ k ≤ 1 := (hρhalf k).trans (by norm_num)
  have hρlim : Tendsto ρ atTop (𝓝 0) := S.precision_limit.comp T.index_strict.tendsto_atTop
  have hκlim : Tendsto κ atTop (𝓝 0) := S.loss_limit.comp T.index_strict.tendsto_atTop
  have hCP : PowerBound ρ T.density 0 := powerBound_of_log_cost hρ
    (fun k => (hρhalf k).trans_lt (by norm_num)) T.density_pos T.density_cost
  let η := ε / 16
  let t := min (ε / 2) (1 / 2)
  have hη : 0 < η := by dsimp [η]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htε : t ≤ ε := (min_le_left _ _).trans (by linarith)
  let J := ⌈4 * s / ε⌉₊ + 1
  have hJ : 0 < J := by dsimp [J]; omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsJ : s / J ≤ ε / 4 := by
    have hceil := Nat.le_ceil (4 * s / ε)
    have hJgt : 4 * s / ε < J := by dsimp [J]; push_cast; linarith
    have h := (div_lt_iff₀ hε).mp hJgt
    apply (div_le_iff₀ hJr).mpr
    nlinarith
  have hDensity := (hCP.const_mul hρ hρlim (fun k => (T.density_pos k).le)
    (by norm_num : (0 : ℝ) ≤ 4)).eventually_le hρ hρ1 hε
  have hLoss₀P := (hCP.const_mul hρ hρlim (fun k => (T.density_pos k).le)
    (by norm_num : (0 : ℝ) ≤ 4)).mul_rpow hρ hρ1
      (fun k => mul_nonneg (by norm_num) (T.density_pos k).le) (s / J)
  have hLoss₀ := hLoss₀P.eventually_le hρ hρ1 (show 0 + s / J < ε by linarith)
  have hLoss₁P := (hCP.const_mul hρ hρlim (fun k => (T.density_pos k).le)
    (by norm_num : (0 : ℝ) ≤ 48)).mul_rpow hρ hρ1
      (fun k => mul_nonneg (by norm_num) (T.density_pos k).le) (η + s / J)
  have hLoss₁ := hLoss₁P.eventually_le hρ hρ1 (show 0 + (η + s / J) < ε by dsimp [η]; linarith)
  have hPκ := powerBound_vanishing_loss hρ hρ1 hκlim
  have hCPκ : PowerBound ρ (fun k => T.density k * (ρ k) ^ (-κ k)) 0 := by
    simpa only [zero_add] using hCP.mul hρ (fun k => (T.density_pos k).le)
      (fun k => Real.rpow_nonneg (hρ k).le _) hPκ
  have hCPκκ : PowerBound ρ (fun k => (T.density k * (ρ k) ^ (-κ k)) * (ρ k) ^ (-κ k)) 0 := by
    simpa only [zero_add] using hCPκ.mul hρ
      (fun k => mul_nonneg (T.density_pos k).le (Real.rpow_nonneg (hρ k).le _))
      (fun k => Real.rpow_nonneg (hρ k).le _) hPκ
  have hmassLim := hCPκκ.mul_rpow_tendsto_zero hρ hρlim
    (fun k => mul_nonneg (mul_nonneg (T.density_pos k).le (Real.rpow_nonneg (hρ k).le _))
      (Real.rpow_nonneg (hρ k).le _)) (mul_pos ht hs)
  have hbins : ∀ᶠ k in atTop, ∀ j ∈ Icc 1 J, ∀ a b : Fin (S.law (T.index k)).M,
      0 < S.selectedPair T 1 k a b →
        (S.law (T.index k)).directionMass
          (directionDepth (directionPrecision (ρ k)) ((j : ℝ) / J)) a b ≤
            (ρ k) ^ (s * ((j : ℝ) / J) - η) * (S.law (T.index k)).ν a := by
    rw [eventually_all_finset]
    intro j hj
    have hd0 : 0 ≤ (j : ℝ) / J := by positivity
    have hd1 : (j : ℝ) / J ≤ 1 := (div_le_one hJr).mpr (by exact_mod_cast (mem_Icc.mp hj).2)
    filter_upwards [S.selectedPair_bins T 0 ((j : ℝ) / J) η hη] with k hk
    intro a b hab
    have hab' : 0 < S.selectedPair T 0 k b a := by simpa [selectedPair] using hab
    apply (hk b a hab').2.trans
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (hρ k) (hρ1 k)
      (sub_le_sub_right (hFull 0 _ hd0 hd1) η)) ((S.law (T.index k)).label_nonneg a)
  obtain ⟨k, hDensity, hLoss₀, hLoss₁, hmass, hbins, hκ, hsmall⟩ :=
    (hDensity.and (hLoss₀.and (hLoss₁.and ((hmassLim.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (hbins.and
        ((hκlim.eventually (gt_mem_nhds hε)).and (hρlim.eventually (gt_mem_nhds hρ₀)))))))).exists
  let D := S.law (T.index k)
  let q := S.selectedPair T 1 k
  have hρsep : ρ k ≤ (ρ k) ^ t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (hρ k) (hρ1 k) ht1
  have hmass' : (T.density k * (ρ k) ^ (-κ k)) *
      ((ρ k) ^ (-κ k) * ((ρ k) ^ t) ^ s) ≤ 1 / 2 := by
    convert hmass.le using 1 <;> rw [← Real.rpow_mul (hρ k).le] <;> ring
  obtain ⟨L⟩ := D.exists_pairChart (hρ k) q (S.selectedPair_nonneg T 1 k)
    (S.selectedPair_total T 1 k) (T.density_pos k).le (S.selectedPair_domination T 1 k) hρsep hmass'
  have hLoss₁' : (48 * T.density k * (ρ k) ^ (-η)) * (ρ k) ^ (-(s / J)) ≤ (ρ k) ^ (-ε) := by
    calc
      _ = (48 * T.density k) * (ρ k) ^ (-(η + s / J)) := by
        rw [mul_assoc, ← Real.rpow_add (hρ k)]
        congr 1
        ring
      _ ≤ _ := hLoss₁
  let P := L.toDirectionData (hρ k) (hρhalf k) hs.le (S.selectedPair_nonneg T 1 k)
    (Real.rpow_pos_of_pos (hρ k) t) (T.density_pos k) (S.selectedPair_domination T 1 k) J hJ
    (fun j hj hjJ => hbins j (mem_Icc.mpr ⟨hj, hjJ⟩)) hLoss₀ hLoss₁' hDensity
    (Real.rpow_le_rpow_of_exponent_ge (hρ k) (hρ1 k) htε)
  exact ⟨ρ k, hρ k, hsmall, D.weakenLoss (hρ k) (hρ1 k) hκ.le,
    ⟨P.weakenLoss (hρ k) (hρ1 k) hκ.le⟩⟩

theorem no_strip_pair_direction_data (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (htied : r 1 = r 2) (hs : 0 < s) (hs1 : s ≤ 1) (hNo : NoStripSequence S) :
    ∀ ε : ℝ, 0 < ε → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧
      ∃ D : GroupedBlockLaw r A s σ ρ ε, Nonempty (PairDirectionData D ε) := by
  obtain ⟨T⟩ := S.selectPairDirections
  exact S.pair_direction_data_of_profiles T hs (S.no_strip_direction_profiles T H htied hs hs1 hNo)

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
