import Submission.Obl.br3_affine_block_law_closure_rules.ReciprocalTest
import Submission.Obl.br3_affine_block_law_closure_rules.LocalScales
import Submission.Obl.br3_affine_block_law_closure_rules.LocalLosses

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)
    (T : DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin)

/-- Local reciprocal projection configurations are produced from the
single fixed pair selection, at arbitrary loss and arbitrarily small precision. -/
theorem local_reference_tests (ht : r 1 = r 2) (hs : 0 < s) (i : Fin 2)
    {u j a : ℝ} (hu : 0 ≤ u) (hj : 0 < j) (ha : 0 < a) (hja : j + a < 1)
    (haj : 2 * a < j)
    (hLower : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → u * d ≤ T.profile (otherPin i) d) :
    ∀ ξ : ℝ, 0 < ξ → ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧
      Nonempty (ReferenceTest δ ξ s u ((T.profile i (j + a) - T.profile i j) / a)) := by
  intro ξ hξ δ₁ hδ₁
  let ρ := fun k => S.ρ (T.index k)
  let κ := fun k => S.κ (T.index k)
  have hρ (k : ℕ) : 0 < ρ k := S.precision_pos _
  have hρhalf (k : ℕ) : ρ k ≤ 1 / 2 := S.precision_half _
  have hρ1 (k : ℕ) : ρ k < 1 := (hρhalf k).trans_lt (by norm_num)
  have hρlim : Tendsto ρ atTop (𝓝 0) := S.precision_limit.comp T.index_strict.tendsto_atTop
  have hκlim : Tendsto κ atTop (𝓝 0) := S.loss_limit.comp T.index_strict.tendsto_atTop
  have hCP : PowerBound ρ T.density 0 :=
    powerBound_of_log_cost hρ hρ1 T.density_pos T.density_cost
  let η := a * ξ / 16
  have hη : 0 < η := by dsimp [η]; positivity
  let τ := min (ξ / 8) (1 / 2)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτξ : τ ≤ ξ / 8 := min_le_left _ _
  have hτhalf : τ ≤ 1 / 2 := min_le_right _ _
  let t := a * τ
  have ht0 : 0 < t := mul_pos ha hτ
  have ha1 : a < 1 := by linarith
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
  have hgap : a + t < j := by dsimp [t]; nlinarith
  let J := ⌈4 * u / ξ⌉₊ + 1
  have hJ : 0 < J := by dsimp [J]; omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have huJ : u / J ≤ ξ / 4 := by
    have hceil := Nat.le_ceil (4 * u / ξ)
    have hJgt : 4 * u / ξ < J := by dsimp [J]; push_cast; linarith
    have h := (div_lt_iff₀ hξ).mp hJgt
    apply (div_le_iff₀ hJr).mpr
    nlinarith
  have hslackSlope : η + a * (u / J) < a * ξ := by dsimp [η]; nlinarith
  have hslackCount : t + 2 * η < a * ξ := by dsimp [t, η]; nlinarith
  have hscales := eventually_local_scales hρ hρhalf hρlim hj ha hja ht0 ht1 hgap
  have hlosses := eventually_local_losses hρ (fun k => (hρ1 k).le) hρlim
    (fun k => (T.density_pos k).le) hCP hκlim ha ht0 hs hξ
    (huJ.trans (by linarith)) hslackSlope hslackCount
  have hrecip : ∀ᶠ k in atTop, ∀ ℓ ∈ Icc 1 J,
      ∀ P v : Fin (S.law (T.index k)).M, 0 < S.selectedPair T i k P v →
        (S.law (T.index k)).directionMass
          (directionDepth (directionPrecision (ρ k)) (a * ((ℓ : ℝ) / J))) P v ≤
            (ρ k) ^ (u * (a * ((ℓ : ℝ) / J)) - η) * (S.law (T.index k)).ν P := by
    rw [eventually_all_finset]
    intro ℓ hℓ
    have hℓJ := (mem_Icc.mp hℓ).2
    let d := a * ((ℓ : ℝ) / J)
    have hd0 : 0 ≤ d := mul_nonneg ha.le (by positivity)
    have hd1 : d ≤ 1 := by
      have hr : (ℓ : ℝ) / J ≤ 1 := (div_le_one hJr).mpr (by exact_mod_cast hℓJ)
      have hd : d ≤ a := by dsimp [d]; nlinarith
      exact hd.trans ha1.le
    filter_upwards [S.selectedPair_bins T (otherPin i) d η hη] with k hk
    intro P v hPv
    have hother : 0 < S.selectedPair T (otherPin i) k v P := by
      rwa [S.selectedPair_other T i k P v]
    have hc := (hk v P hother).2
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ ((S.law (T.index k)).label_nonneg P)
    exact Real.rpow_le_rpow_of_exponent_ge (hρ k) (hρ1 k).le
      (sub_le_sub_right (hLower d hd0 hd1) η)
  have htests : ∀ᶠ k in atTop,
      Nonempty (ReferenceTest ((ρ k) ^ a) ξ s u
        ((T.profile i (j + a) - T.profile i j) / a)) := by
    filter_upwards [hscales, hlosses, hrecip, S.selectedPair_bins T i j η hη,
      S.selectedPair_bins T i (j + a) η hη] with k hscale hloss hrec hbin₀ hbin₁
    let D := S.law (T.index k)
    let q := S.selectedPair T i k
    let b := directionDepth (directionPrecision (ρ k)) j
    let c := directionDepth (directionPrecision (ρ k)) (j + a)
    let N := c - b + 1
    obtain ⟨hρsep, hbc, hworking, hcutoff, hfine, herror, hsmall, hmesh⟩ := hscale
    obtain ⟨hmassLoss, hpointLoss, hpairLoss, hslopeLoss₀, hslopeLoss₁, hcountLoss⟩ := hloss
    obtain ⟨L⟩ := D.exists_localPairChart (hρ k) q (S.selectedPair_nonneg T i k)
      (S.selectedPair_total T i k) (T.density_pos k).le (S.selectedPair_domination T i k)
      b hρsep hmassLoss
    exact L.reciprocal_test ht (hρ k) (hρhalf k) hs.le (S.selectedPair_nonneg T i k)
      (T.density_pos k) (S.selectedPair_domination T i k) (Real.rpow_pos_of_pos (hρ k) _)
      (Real.rpow_le_one (hρ k).le (hρ1 k).le ht0.le) ha hu hsmall herror hmesh c N J hbc hJ
      hworking hcutoff hfine (fun P v hPv => (hbin₀ P v hPv).2)
      (fun P v hPv => (hbin₁ P v hPv).1)
      (fun ℓ hℓ hℓJ => hrec ℓ (mem_Icc.mpr ⟨hℓ, hℓJ⟩))
      hpointLoss hpairLoss hslopeLoss₀ hslopeLoss₁ hcountLoss
  obtain ⟨k, htest, hsmall⟩ := (htests.and
    ((hρlim.rpow_const_nhds_zero ha).eventually (gt_mem_nhds hδ₁))).exists
  exact ⟨(ρ k) ^ a, Real.rpow_pos_of_pos (hρ k) _, hsmall, htest⟩

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
