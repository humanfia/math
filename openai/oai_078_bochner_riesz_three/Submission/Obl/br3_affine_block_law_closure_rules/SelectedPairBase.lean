import Submission.Obl.br3_affine_block_law_closure_rules.LocalBaseTest
import Submission.Obl.br3_affine_block_law_closure_rules.BasePower
import Submission.Obl.br3_affine_block_law_closure_rules.SelectedPairDerivative

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Filter MeasureTheory
open scoped Topology

namespace BlockLawSequence

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ : ℝ}
    (S : BlockLawSequence r A s σ)
    (T : DirectionProfileSelection S.ρ S.pairLaw S.pairDirection S.pairPin)

/-- The elementary two-pin estimate gives the half-rate increment on the
actual fixed direction profiles in the no-strip alternative. -/
theorem half_increment (htied : r 1 = r 2) (hs : 0 < s) (hNo : NoStripSequence S)
    (i : Fin 2) {j a : ℝ} (hj : 0 < j) (ha : 0 < a) (hja : j + a < 1) (haj : 2 * a < j) :
    s * a ≤ 2 * (T.profile i (j + a) - T.profile i j) := by
  by_contra! hbad
  let f := T.profile i (j + a) - T.profile i j
  let G := s * a - 2 * f
  have hG : 0 < G := by dsimp [G, f]; linarith
  let η := G / 16
  have hη : 0 < η := by dsimp [η]; positivity
  let t := min (a / 2) (min (1 / 2) (G / (8 * (2 + s))))
  have ht : 0 < t := by dsimp [t]; positivity
  have hta : t ≤ a / 2 := min_le_left _ _
  have ht1 : t ≤ 1 := by
    have := (min_le_right (a / 2) (min (1 / 2) (G / (8 * (2 + s))))).trans (min_le_left _ _)
    change t ≤ 1 / 2 at this
    linarith
  have htG : t ≤ G / (8 * (2 + s)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hgap : a + t < j := by linarith
  have hat : 0 < a - t := by linarith
  have hcost : 2 * f + 4 * η + (2 + s) * t - s * a < 0 := by
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < 8 * (2 + s))).mp htG
    dsimp [G, η] at *
    nlinarith
  let ρ := fun k => S.ρ (T.index k)
  let κ := fun k => S.κ (T.index k)
  have hρ (k : ℕ) : 0 < ρ k := S.precision_pos _
  have hρhalf (k : ℕ) : ρ k ≤ 1 / 2 := S.precision_half _
  have hρ1 (k : ℕ) : ρ k ≤ 1 := (hρhalf k).trans (by norm_num)
  have hρlim : Tendsto ρ atTop (𝓝 0) := S.precision_limit.comp T.index_strict.tendsto_atTop
  have hκlim : Tendsto κ atTop (𝓝 0) := S.loss_limit.comp T.index_strict.tendsto_atTop
  have hCP : PowerBound ρ T.density 0 := powerBound_of_log_cost hρ
    (fun k => (hρhalf k).trans_lt (by norm_num)) T.density_pos T.density_cost
  have hRHS := baseRHS_powerBound hρ hρ1 hρlim (fun k => (T.density_pos k).le) hCP hκlim a t s f η ht.le
  have hRHSLim : Tendsto (fun k => baseRHS (ρ k) (κ k) (T.density k) a t s f η) atTop (𝓝 0) := by
    have h := hRHS.mul_rpow_tendsto_zero hρ hρlim
      (fun k => baseRHS_nonneg (hρ k) (T.density_pos k).le _ _ _ _ _ _) hcost
    simpa only [Real.rpow_zero, mul_one] using h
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
  obtain ⟨c₀, hc₀, hstrip⟩ := hNo t ht
  have hstrip' := T.index_strict.tendsto_atTop.eventually hstrip
  have hnearLim := (hCPκ.const_mul hρ hρlim
    (fun k => mul_nonneg (T.density_pos k).le (Real.rpow_nonneg (hρ k).le _))
    (by norm_num : (0 : ℝ) ≤ 16)).mul_rpow_tendsto_zero hρ hρlim
      (fun k => by have := T.density_pos k; have := hρ k; positivity) hc₀
  have hangleLim := (hρlim.rpow_const_nhds_zero hat).const_mul 4
  simp only [mul_zero] at hangleLim
  have hscales := eventually_local_scales hρ hρhalf hρlim hj ha hja ht ht1 hgap
  have hcount : ∀ᶠ k in atTop, 1 ≤ baseRHS (ρ k) (κ k) (T.density k) a t s f η := by
    filter_upwards [hscales, hmassLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hnearLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hstrip',
      hangleLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      S.selectedPair_bins T i j η hη, S.selectedPair_bins T i (j + a) η hη]
      with k hscale hmass hnear hstrip hangle hbin₀ hbin₁
    let D := S.law (T.index k)
    let q := S.selectedPair T i k
    let b := directionDepth (directionPrecision (ρ k)) j
    let c := directionDepth (directionPrecision (ρ k)) (j + a)
    let N := c - b + 1
    obtain ⟨hρsep, hbc, hworking, hcutoff, hfine, herror, hsmall, hmesh⟩ := hscale
    have hmass' : (T.density k * (ρ k) ^ (-κ k)) *
        ((ρ k) ^ (-κ k) * ((ρ k) ^ t) ^ s) ≤ 1 / 2 := by
      convert hmass.le using 1 <;> rw [← Real.rpow_mul (hρ k).le] <;> ring
    obtain ⟨L⟩ := D.exists_localPairChart (hρ k) q (S.selectedPair_nonneg T i k)
      (S.selectedPair_total T i k) (T.density_pos k).le (S.selectedPair_domination T i k) b hρsep hmass'
    have hδ : 0 < (ρ k) ^ a := Real.rpow_pos_of_pos (hρ k) _
    have hα : 0 < (ρ k) ^ t := Real.rpow_pos_of_pos (hρ k) _
    have hδα : 4 * (ρ k) ^ a ≤ (ρ k) ^ t := by
      calc
        _ = (4 * (ρ k) ^ (a - t)) * (ρ k) ^ t := by
          rw [mul_assoc, ← Real.rpow_add (hρ k), sub_add_cancel]
        _ ≤ 1 * (ρ k) ^ t := mul_le_mul_of_nonneg_right hangle.le hα.le
        _ = _ := one_mul _
    have hn : (16 * T.density k * (ρ k) ^ (-κ k)) * (ρ k) ^ c₀ ≤ 1 / 2 := by
      simpa only [mul_assoc] using hnear.le
    exact L.base_count htied (hρ k) hs.le (S.selectedPair_nonneg T i k) (T.density_pos k)
      (S.selectedPair_domination T i k) hα (Real.rpow_le_one (hρ k).le (hρ1 k) ht.le)
      hδ (Real.rpow_le_one (hρ k).le (hρ1 k) ha.le) hα
      (Real.rpow_le_one (hρ k).le (hρ1 k) ht.le) hδα hsmall herror hmesh c N hbc
      hworking hcutoff hfine (fun P v hPv => (hbin₀ P v hPv).2)
      (fun P v hPv => (hbin₁ P v hPv).1) (Real.rpow_nonneg (hρ k).le _)
      (fun U => (hstrip U).le) hn
  obtain ⟨k, hk, hk'⟩ := (hcount.and (hRHSLim.eventually (gt_mem_nhds one_pos))).exists
  exact not_lt_of_ge hk hk'

/-- The starting half-rate bound follows by integration of the actual
two-pin increment estimate. -/
theorem half_profiles (htied : r 1 = r 2) (hs : 0 < s) (hNo : NoStripSequence S) :
    ∀ i d, 0 ≤ d → d ≤ 1 → s / 2 * d ≤ T.profile i d := by
  intro i d hd hd1
  apply profile_lower_of_deriv (T.lipschitz i) (T.zero i) _ d hd hd1
  filter_upwards [(T.lipschitz i).ae_differentiableAt] with j hj hI
  apply derivative_lower_of_right_quotients hj
  refine ⟨min (j / 3) ((1 - j) / 2), lt_min (by linarith [hI.1]) (by linarith [hI.2]), ?_⟩
  intro a ha ha₀
  have haj : 2 * a < j := by have := ha₀.trans_le (min_le_left _ _); linarith
  have hja : j + a < 1 := by have := ha₀.trans_le (min_le_right _ _); linarith
  have h := S.half_increment T htied hs hNo i hI.1 ha hja haj
  apply (le_div_iff₀ ha).mpr
  linarith

/-- Full directional growth for the actual pair law in the no-strip
alternative. Both profiles and all original bins were fixed before the tests. -/
theorem no_strip_direction_profiles (H : Submission.Lib.BR3RateModel.ProjectionHypothesis)
    (htied : r 1 = r 2) (hs : 0 < s) (hs1 : s ≤ 1) (hNo : NoStripSequence S) :
    ∀ i d, 0 ≤ d → d ≤ 1 → s * d ≤ T.profile i d := by
  have h := S.full_profiles_of_base T H htied hs hs1
    (fun i d hd => S.half_profiles T htied hs hNo i d hd.1.le hd.2)
  exact fun i d hd hd1 => h i d ⟨hd, hd1⟩

end BlockLawSequence

end Submission.Obl.br3_affine_block_law_closure_rules
