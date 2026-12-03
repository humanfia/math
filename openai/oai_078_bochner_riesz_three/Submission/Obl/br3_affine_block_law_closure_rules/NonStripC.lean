import Submission.Obl.br3_affine_block_law_closure_rules.NonStripCTest
import Submission.Obl.br3_affine_block_law_closure_rules.SelectedPairDirectionData

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

theorem middle_tests_of_direction_data {x q z s σ : ℝ} (hq2 : q ≤ 2) (hz1 : z ≤ 1)
    (hfam : ∀ ε : ℝ, 0 < ε → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧
      ∃ D : TiedBlockLaw x q z s σ ρ ε, Nonempty (PairDirectionData D ε)) :
    ∀ ξ : ℝ, 0 < ξ → ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      Nonempty (ReferenceTest δ ξ q s z) := by
  intro ξ hξ δ₀ hδ₀
  let ε := min (ξ / 16) (1 / 8)
  let a := 1 - 2 * ε
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε8 : ε ≤ 1 / 8 := min_le_right _ _
  have hεξ : ε ≤ ξ / 16 := min_le_left _ _
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hbudget : 4 * ε ≤ a * ξ := by dsimp [a]; nlinarith
  have hp : Tendsto (fun ρ : ℝ => ρ ^ ε) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero hε
  have hδlim : Tendsto (fun ρ : ℝ => ρ ^ a) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero ha
  have hgood : ∀ᶠ ρ : ℝ in 𝓝 0, 6 * ρ ^ ε < 1 ∧ ρ ^ a < δ₀ := by
    have hlim : Tendsto (fun ρ : ℝ => 6 * ρ ^ ε) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hp
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (hδlim.eventually (gt_mem_nhds hδ₀))
  obtain ⟨r₀, hr₀, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨ρ, hρ, hρlt, D, ⟨P⟩⟩ := hfam ε hε (min r₀ (1 / 2)) (lt_min hr₀ (by norm_num))
  have hρhalf : ρ ≤ 1 / 2 := (hρlt.trans_le (min_le_right _ _)).le
  have hρ1 : ρ ≤ 1 := hρhalf.trans (by norm_num)
  have hρsmall : dist ρ 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    exact hρlt.trans_le (min_le_left _ _)
  obtain ⟨hsmallpow, hδsmall⟩ := hsmall hρsmall
  have hpow : 0 < ρ ^ ε := Real.rpow_pos_of_pos hρ ε
  have hfour : 4 ≤ ρ ^ (-ε) := by
    rw [Real.rpow_neg hρ.le, ← one_div]
    apply (le_div_iff₀ hpow).mpr
    nlinarith
  have hfourpow (c : ℝ) : 4 * ρ ^ (-c) ≤ ρ ^ (-(c + ε)) := by
    calc
      _ ≤ ρ ^ (-ε) * ρ ^ (-c) := mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hρ.le _)
      _ = _ := by rw [← Real.rpow_add hρ]; congr 1; ring
  let δ := ρ ^ a
  have hδ : ρ ≤ δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha1
  have he (c : ℝ) : δ ^ c = ρ ^ (a * c) := (Real.rpow_mul hρ.le _ _).symm
  have herror : 6 * ρ / ρ ^ ε ≤ δ := by
    have hid : 6 * ρ / ρ ^ ε = (6 * ρ ^ ε) * δ := by
      dsimp [δ]
      rw [mul_assoc, ← Real.rpow_add hρ]
      rw [show ε + a = 1 - ε by dsimp [a]; ring, Real.rpow_sub hρ, Real.rpow_one]
      ring
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hsmallpow.le (Real.rpow_nonneg hρ.le a)).trans_eq (one_mul _)
  have hpairLoss : (4 * (P.K * ρ ^ (-ε))) * ρ ^ (-ε) ≤ δ ^ (-ξ) := by
    calc
      _ ≤ (4 * (ρ ^ (-ε) * ρ ^ (-ε))) * ρ ^ (-ε) := by gcongr; exact P.K_le
      _ = 4 * ρ ^ (-(3 * ε)) := by
        simp only [mul_assoc]
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ ρ ^ (-(3 * ε + ε)) := hfourpow _
      _ ≤ δ ^ (-ξ) := by rw [he]; apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1; nlinarith
  have hpointLoss : 4 * ρ ^ (-ε) ≤ δ ^ (-ξ) := by
    apply (hfourpow ε).trans
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    linarith
  have hlabelLoss : 2 * ρ ^ (-ε) ≤ δ ^ (-ξ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (Real.rpow_nonneg hρ.le _)).trans hpointLoss
  have hcountLoss : ρ ^ (-ε) * ρ ^ (-z) ≤ δ ^ (-z - ξ) := by
    rw [← Real.rpow_add hρ, he]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    dsimp [a] at *
    nlinarith
  exact ⟨δ, Real.rpow_pos_of_pos hρ a, hδsmall,
    P.middle_test hρ hρhalf hq2 (Real.rpow_le_one hρ.le hρ1 hε.le) hδ herror
      hpairLoss hpointLoss hlabelLoss hcountLoss⟩

namespace BlockLawSequence

theorem no_strip_zq {x q z s σ : ℝ} (S : BlockLawSequence tiedGroups ![x, q, z] s σ)
    (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (hq2 : q ≤ 2) (hz1 : z < 1) (hs : 0 < s) (hs1 : s ≤ 1) (hNo : NoStripSequence S) :
    q ≤ 2 - s := by
  by_contra! hbad
  have hq : 0 < q := by linarith
  have hχ := ReferenceTest.rate_ge H hq hq2 hs hs1
    (middle_tests_of_direction_data hq2 hz1.le (S.no_strip_pair_direction_data H rfl hs hs1 hNo))
  have hq1 : 1 ≤ q := by linarith
  have hqs : 1 ≤ (q + s) / 2 := by linarith
  have hmin : 1 ≤ min q ((q + s) / 2) := le_min hq1 hqs
  rw [min_eq_left hmin] at hχ
  linarith

end BlockLawSequence
end Submission.Obl.br3_affine_block_law_closure_rules
