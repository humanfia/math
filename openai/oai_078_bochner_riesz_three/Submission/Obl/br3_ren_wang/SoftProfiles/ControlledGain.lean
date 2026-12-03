import Submission.Obl.br3_ren_wang.SoftProfiles.GlobalCore
import Submission.Obl.br3_ren_wang.SoftProfiles.BalancedPrepared
import Submission.Obl.br3_ren_wang.SoftProfiles.FlatGain

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open scoped BigOperators
open Submission.Lib.BR3TwoSided (FixedGain)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh cell)

private theorem output_mono {ρ t e e' c c' : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hcc : c' ≤ c) (he : e' ≤ e) :
    c' * ρ ^ (-(t + e')) * m ≤ c * ρ ^ (-(t + e)) * m := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcc (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
      (Real.rpow_nonneg hρ.le _) hc) (Nat.cast_nonneg m)

private theorem mesh_neg_power (N k : ℕ) (a : ℝ) :
    (mesh N k) ^ (-a) = ((2 : ℝ) ^ (N * k)) ^ a := by
  simp only [mesh, one_div, ← Real.rpow_neg_eq_inv_rpow, neg_neg]

/-- A homogeneous gain and prepared gains for every fixed fibre excess
produce a controlled-point gain. The pruning loss and all source tolerances
are chosen before the block length. -/
theorem controlled_gain_of_prepared (hJoint : JointPruningInput)
    {s d t : ℝ} (hs : 0 < s) (hs1 : s < 1) (hst : s < t)
    (htd : t < d) (hd2 : d < 2) (ht1 : t < 1) (hR : Rate s d t)
    (hA : FixedGain s d t)
    (hPrepared : ∀ θ : ℝ, 0 < θ → PreparedPower s d t θ) :
    ∃ e : ℝ, 0 < e ∧ ControlledPower s d (t + e) := by
  classical
  obtain ⟨eA, ηA, ψA, heA, hηA, hψA, hflat⟩ :=
    FlatCounts.fixedGain_flat_alternative hA hs.le (hs.trans (hst.trans htd)).le
  obtain ⟨ε, eP, ηP, hε, heP, hηP, hprepare⟩ := hPrepared ψA hψA
  obtain ⟨ψJ, ηJ, hψJ, hηJ, hjoint⟩ :=
    hJoint s d t hs hs1 hst htd hd2 ht1 hR ε hε
  let η := min ηA (min ηP ηJ)
  let ψ := min ψA (min ψJ ε)
  let e := min eA eP
  have hη : 0 < η := lt_min hηA (lt_min hηP hηJ)
  have hψ : 0 < ψ := lt_min hψA (lt_min hψJ hε)
  have he : 0 < e := lt_min heA heP
  have hηA' : η ≤ ηA := min_le_left _ _
  have hηP' : η ≤ ηP := (min_le_right _ _).trans (min_le_left _ _)
  have hηJ' : η ≤ ηJ := (min_le_right _ _).trans (min_le_right _ _)
  have hψA' : ψ ≤ ψA := min_le_left _ _
  have hψJ' : ψ ≤ ψJ := (min_le_right _ _).trans (min_le_left _ _)
  have hψε : ψ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, he, ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨DA, hDA, hflatN⟩ := hflat N
  obtain ⟨DP, cP, hDP, hcP, hpreparedN⟩ := hprepare N hN
  obtain ⟨DJ, hDJ, hjointN⟩ := hjoint N hN
  refine ⟨min DA (min DP DJ), min 1 cP, by positivity, lt_min zero_lt_one hcP, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hPcap hmcap hregP hregT hprefix
  obtain ⟨hρDA, hρDP, hρDJ⟩ : ρ < DA ∧ ρ < DP ∧ ρ < DJ := by
    simpa only [lt_min_iff] using hρD
  have hqeq : q = blockGrid N := by
    funext k x i
    exact hq k x i
  subst q
  have hprefix' {v : ℝ} (hv : ψ ≤ v) :
      ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-v) * ((2 : ℝ) ^ (N * k)) ^ d := by
    intro k hk
    exact (hprefix k hk).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  have hcap' {v b z : ℝ} (hz : z ≤ ρ ^ (-b - η)) (hv : η ≤ v) :
      z ≤ ρ ^ (-b - v) := hz.trans
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  have hregP' : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (cell P (blockGrid N k) x).card = (cell P (blockGrid N k) y).card := hregP
  have hregT' : ∀ k, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      (cell (T x) (blockGrid N k) l).card = (cell (T y) (blockGrid N k) l').card := hregT
  have hflatcfg := hcfg.weaken hρ hρ1.le hηA'
  have hflatscale : 2 * mesh N n ≤ ρ := by change 2 * (1 / (2 : ℝ) ^ (N * n)) ≤ ρ; linarith
  have hflatprefix : ∀ k, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-ψA) * (mesh N k) ^ (-d) := by
    intro k hk
    simpa only [mesh_neg_power] using hprefix' hψA' k hk
  rcases hflatN ρ hρ hρDA hρ1 n hflatscale P m T hflatcfg hregP' hregT' hflatprefix with
    hboundA | hwitness
  · exact (output_mono m hρ hρ1.le zero_le_one (min_le_left _ _) (min_le_left _ _)).trans
      (by simpa only [one_mul] using hboundA)
  · have hwitness' : ∃ x ∈ P, ∃ k, k ≤ n ∧
        ρ ^ (-ψA) * ((2 : ℝ) ^ (N * k)) ^ s <
          (((T x).image (blockGrid N k)).card : ℝ) := by
      simpa only [mesh_neg_power] using hwitness
    obtain ⟨G, hG⟩ := hjointN ρ hρ hρDJ hρ1 n hscale hprev (blockGrid N)
      (fun _ _ _ => rfl) P m T (hcfg.weaken hρ hρ1.le hηJ')
      (hcap' hPcap hηJ') (hcap' hmcap hηJ') hregP hregT (hprefix' hψJ')
    have hboundP := hpreparedN ρ hρ hρDP hρ1 n hscale hprev (blockGrid N)
      (fun _ _ _ => rfl) P m T (hcfg.weaken hρ hρ1.le hηP')
      (hcap' hPcap hηP') (hcap' hmcap hηP') hregP hregT (hprefix' hψε) hwitness' G hG
    exact (output_mono m hρ hρ1.le hcP.le (min_le_right _ _) (min_le_right _ _)).trans hboundP

/-- On the global soft parameter range only joint pruning and the strict
prepared dual core remain inputs. Equality gamma=s/2 is handled by the
accepted epsilon theorem on the actual dual graph. -/
theorem global_controlled_gain (hJoint : JointPruningInput) (hCore : CorePreparedInput)
    {γ : ℝ} (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ) :
    GlobalControlledGain γ := by
  intro s d hs hs1 hd hgap hγs
  let t := (d + s) / 2 - γ
  have hst : s < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  apply controlled_gain_of_prepared hJoint hs hs1 hst htd (by linarith) ht1
    (hbase s d hs hs1 (hst.trans htd) hd.le)
    (SharpInputs.homogeneous_gain hγ hbase hs hs1 hd hgap hγs)
  intro θ hθ
  rcases lt_or_eq_of_le hγs with hstrict | heq
  · exact prepared_gain_of_global_soft hCore hγ hbase hs hs1 hd hgap hstrict hθ
  · simpa only [t, heq] using prepared_gain_at_half (θ := θ) hs hs1 hd
      (by rw [← heq]; exact hgap)

end Submission.Obl.br3_ren_wang.SoftProfiles
