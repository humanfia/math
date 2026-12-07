import Submission.Obl.br3_affine_block_law_closure_rules.NonStripBTest
import Submission.Obl.br3_affine_block_law_closure_rules.SelectedPairDirectionData

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter
open scoped Topology

theorem long_z_tests_of_direction_data {x q z s σ : ℝ}
    (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hfam : ∀ ε : ℝ, 0 < ε → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧
      ∃ D : TiedBlockLaw x q z s σ ρ ε, Nonempty (PairDirectionData D ε)) :
    ∀ ξ : ℝ, 0 < ξ → ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      FiniteTest δ ξ (x + z) s z := by
  intro ξ hξ δ₀ hδ₀
  let γ := ξ / 16
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let J := ⌈16 * s / ξ⌉₊ + 1
  have hJ : 0 < J := by dsimp [J]; omega
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsJ : s / J ≤ ξ / 16 := by
    have hh : 16 * s / ξ < J := by
      have hc := Nat.le_ceil (16 * s / ξ)
      dsimp [J]
      push_cast
      linarith
    have hh' := (div_lt_iff₀ hξ).mp hh
    apply (div_le_iff₀ hJr).mpr
    nlinarith
  obtain ⟨η, ρtail, hη, hρtail, htrim⟩ := PairDirectionData.scalar_trim_of_projection
    (x := x) (q := q) (z := z) (σ := σ) H hs hs1 hγ J hJ
  let ε := min (ξ / 100) (min (1 / 8) (η / J))
  let a := 1 - 2 * ε
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (div_pos hη hJr))
  have hεξ : ε ≤ ξ / 100 := min_le_left _ _
  have hε8 : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεtail : ε ≤ η / J := (min_le_right _ _).trans (min_le_right _ _)
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hbudget : 8 * ε ≤ a * ξ := by dsimp [a]; nlinarith
  have hβbudget : γ + s / J + ε ≤ a * ξ := by dsimp [γ, a]; nlinarith
  have hpε : Tendsto (fun ρ : ℝ => ρ ^ ε) (𝓝 0) (𝓝 0) := tendsto_id.rpow_const_nhds_zero hε
  have hpδ : Tendsto (fun ρ : ℝ => ρ ^ a) (𝓝 0) (𝓝 0) := tendsto_id.rpow_const_nhds_zero ha
  have hpJ : Tendsto (fun ρ : ℝ => ρ ^ ((1 : ℝ) / J)) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero (by positivity)
  have hpη : Tendsto (fun ρ : ℝ => ρ ^ (η / J)) (𝓝 0) (𝓝 0) :=
    tendsto_id.rpow_const_nhds_zero (by positivity)
  have hgood : ∀ᶠ ρ : ℝ in 𝓝 0,
      16384 * ρ ^ ε < 1 ∧ ρ ^ a < δ₀ ∧ ρ ^ ((1 : ℝ) / J) < min ρtail 1 ∧
        (J : ℝ) * ρ ^ (η / J) < 1 / 4 := by
    have hp₀ : Tendsto (fun ρ : ℝ => 16384 * ρ ^ ε) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpε
    have hp₁ : Tendsto (fun ρ : ℝ => (J : ℝ) * ρ ^ (η / J)) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpη
    exact (hp₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      ((hpδ.eventually (gt_mem_nhds hδ₀)).and
        ((hpJ.eventually (gt_mem_nhds (lt_min hρtail one_pos))).and
          (hp₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))
  obtain ⟨r₀, hr₀, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨ρ, hρ, hρlt, D, ⟨P⟩⟩ := hfam ε hε (min r₀ (1 / 2)) (lt_min hr₀ (by norm_num))
  have hρhalf : ρ ≤ 1 / 2 := (hρlt.trans_le (min_le_right _ _)).le
  have hρ1 : ρ ≤ 1 := hρhalf.trans (by norm_num)
  have hr₀' : dist ρ 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    exact hρlt.trans_le (min_le_left _ _)
  obtain ⟨hbigpow, hδsmall, hmeshsmall, htailmass⟩ := hsmall hr₀'
  obtain ⟨T⟩ := htrim ρ hρ hρhalf hmeshsmall htailmass.le ε hεtail D P
  let δ := ρ ^ a
  have hPK := P.K_pos
  have hδ : ρ ≤ δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ha1
  have he (c : ℝ) : δ ^ c = ρ ^ (a * c) := (Real.rpow_mul hρ.le _ _).symm
  have hpow : 0 < ρ ^ ε := Real.rpow_pos_of_pos hρ ε
  have hpow1 : ρ ^ ε ≤ 1 := Real.rpow_le_one hρ.le hρ1 hε.le
  have hbig : 16384 ≤ ρ ^ (-ε) := by
    rw [Real.rpow_neg hρ.le, ← one_div]
    apply (le_div_iff₀ hpow).mpr
    exact hbigpow.le
  have hconstant (c t : ℝ) (hc : c ≤ 16384) : c * ρ ^ (-t) ≤ ρ ^ (-(t + ε)) := by
    calc
      _ ≤ ρ ^ (-ε) * ρ ^ (-t) := mul_le_mul_of_nonneg_right (hc.trans hbig) (Real.rpow_nonneg hρ.le _)
      _ = _ := by rw [← Real.rpow_add hρ]; congr 1; ring
  have hseven : (ρ ^ (-ε)) ^ 7 = ρ ^ (-(7 * ε)) := by
    rw [show -(7 * ε) = (-ε) * (7 : ℝ) by ring, Real.rpow_mul hρ.le]
    exact (Real.rpow_natCast (ρ ^ (-ε)) 7).symm
  have hcommon : 16384 * ρ ^ (-(7 * ε)) ≤ δ ^ (-ξ) := by
    apply (hconstant 16384 (7 * ε) le_rfl).trans
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    linarith
  have hpairLoss : (32 * P.K * ρ ^ (-ε) * ρ ^ (-ε)) *
      (512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) ≤ δ ^ (-ξ) := by
    apply le_trans ?_ hcommon
    calc
      _ ≤ (32 * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) *
          (512 * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) := by
        gcongr <;> first | exact P.K_le | positivity
      _ = 16384 * ρ ^ (-(7 * ε)) := by rw [← hseven]; ring
  have hpointLoss : 16 * (512 * P.K * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) *
      ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-(ε * x)) ≤ δ ^ (-ξ) := by
    apply le_trans ?_ hcommon
    have hxpow : ρ ^ (-(ε * x)) ≤ ρ ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by nlinarith)
    calc
      _ ≤ 16 * (512 * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε)) *
          ρ ^ (-ε) * ρ ^ (-ε) * ρ ^ (-ε) := by gcongr; exact P.K_le
      _ = 8192 * ρ ^ (-(7 * ε)) := by rw [← hseven]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hρ.le _)
  have hlabelLoss : 256 * ρ ^ (-(γ + s / J)) ≤ δ ^ (-ξ) := by
    apply (hconstant 256 (γ + s / J) (by norm_num)).trans
    rw [he]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    linarith
  have hcountLoss : ρ ^ (-ε) * ρ ^ (-z) ≤ δ ^ (-(z + ξ)) := by
    rw [← Real.rpow_add hρ, he]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    dsimp [a] at *
    nlinarith
  have herror : 4 * ρ ≤ δ := by
    have hid : 4 * ρ = (4 * (ρ ^ ε) ^ 2) * δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_assoc, ← Real.rpow_add hρ]
      norm_num only [Nat.cast_ofNat]
      rw [show ε * (2 : ℝ) + a = 1 by dsimp [a]; ring, Real.rpow_one]
    rw [hid]
    have hh : 4 * (ρ ^ ε) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hρ.le a)).trans_eq (one_mul _)
  exact ⟨δ, Real.rpow_pos_of_pos hρ a, hδsmall,
    T.long_z_test hρ hρhalf hx hx1 hz hz1 hs.le hs1 hγ.le hδ herror
      hpairLoss hpointLoss hlabelLoss hcountLoss⟩

namespace BlockLawSequence

theorem no_strip_xz {x q z s σ : ℝ} (S : BlockLawSequence tiedGroups ![x, q, z] s σ)
    (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hNo : NoStripSequence S) : x + s ≤ z := by
  have htest := long_z_tests_of_direction_data H hx.le hx1 hz hz1.le hs hs1
    (S.no_strip_pair_direction_data H rfl hs hs1 hNo)
  have hχ := rate_of_finite_tests H (by linarith : 0 < x + z) (by linarith : x + z ≤ 2) hs hs1
    (fun ξ hξ _ δ₀ hδ₀ => htest ξ hξ δ₀ hδ₀)
  by_contra! hbad
  have hh : z < projExp (x + z) s := lt_min hz1 (lt_min (by linarith) (by linarith))
  exact not_lt_of_ge hχ hh

end BlockLawSequence
end Submission.Obl.br3_affine_block_law_closure_rules
