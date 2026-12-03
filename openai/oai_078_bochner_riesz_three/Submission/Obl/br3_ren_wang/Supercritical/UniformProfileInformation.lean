import Submission.Obl.br3_ren_wang.Supercritical.OriginalProfileCost
import Submission.Obl.br3_ren_wang.ProfileInformationCost

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

-- Adapted from this LOT tree, o209/x0826, commit a9dc9e4b.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/RegularInformationChain.lean.
theorem prefix_chain_information_ge {N : ℕ} {P : Finset Plane}
    {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ]
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (W : ℕ → ℝ)
    (hW : ∀ i < J, W i ≤ information μ (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) :
    ∑ i ∈ range J, W i ≤ mutualInformation μ (lineLab P T) (pointLab P T) := by
  have hc := mutual_ge_sum_windows' μ (Λ := lineLab P T)
    Measurable.of_discrete (fun i => cLab N (lev i) P T)
    (fun _ => Measurable.of_discrete) (fun _ => lineLab P T)
    (fun _ => Measurable.of_discrete) J (fun i => cLab N (lev i) P T)
    (fun i hi => cLab_nested (hmono i hi))
    (fun _ v => v.1) (fun _ _ _ => rfl)
  have hsum := sum_le_sum (s := range J) (fun i hi =>
    (hW i (mem_range.mp hi)).trans (window_information_le_original μ (lev i) (lev (i + 1))))
  have hdp := mutual_comp_le μ (Λ := lineLab P T) (Y := pointLab P T)
    (Z := cLab N (lev J) P T) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete (cLab N (lev J) P T) (cLab_of_point _)
  exact hsum.trans (hc.trans hdp)

/-- The full three-branch profile cost is a lower bound on ACTUAL
point--line information, uniformly over all source-dependent partitions
and all monotone slope patterns from a fixed finite dimension grid.
The tolerance precedes the block length; no sparse caps are imposed. -/
theorem uniform_grid_profile_information
    (G : ℕ) (V : ℕ → ℝ) {s k ℓ εP εI : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hkhalf : k ≤ 1 / 2)
    (hV0 : ∀ i < G, 0 ≤ V i)
    (hR : ∀ i < G, RFrozen s (min 2 (V i)) (max 0 (envelope k (V i))))
    (hℓ : 0 < ℓ) (hεP : 0 ≤ εP) (hεI : 0 < εI) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      RegularSource ρ η s d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (K : ℕ) (χ lev : ℕ → ℕ),
      (∀ i < K, χ i < G) →
      (∀ i j : ℕ, i ≤ j → j < K → V (χ i) ≤ V (χ j)) →
      (∀ i j : ℕ, i ≤ j → j ≤ K → lev i ≤ lev j) →
      (∀ i : ℕ, i ≤ K → lev i ≤ n) →
      (∀ i : ℕ, i < K → ∀ j : ℕ, lev i ≤ j → j ≤ lev (i + 1) →
        V (χ i) * ((j : ℝ) - lev i) ≤ gridLogProfile N P j - gridLogProfile N P (lev i)) →
      (∀ i : ℕ, i < K → gridLogProfile N P (lev (i + 1)) - gridLogProfile N P (lev i) ≤
        (V (χ i) + εP) * ((lev (i + 1) : ℝ) - lev i)) →
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        ((N : ℝ) * Real.log 2) *
          ((gridLogProfile N P (lev u) + gridLogProfile N P (lev v)) / 2 -
            gridLogProfile N P (lev 0) + k * ((lev v : ℝ) - lev u) +
              ((lev K : ℝ) - lev v) - (εP + εI) * ((lev K : ℝ) - lev 0)) -
          (K : ℝ) * (1 + εI * Real.log 4) -
          (∑ i ∈ range K, if ρ ≤ mesh N (lev (i + 1)) ∧
              wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
          mutualInformation (incLaw P T m) (lineLab P T) (pointLab P T) := by
  classical
  have hr0 (i : ℕ) (_hi : i < G) : 0 ≤ max 0 (envelope k (V i)) := le_max_left _ _
  have henv1 (i : ℕ) : envelope k (V i) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 (i : ℕ) : max 0 (envelope k (V i)) ≤ 1 := max_le zero_le_one (henv1 i)
  obtain ⟨η₀, hη₀, hfamily⟩ := uniform_finite_window_rates G (fun _ => s)
    (fun i => min 2 (V i)) (fun i => max 0 (envelope k (V i))) (fun _ _ => hs) (fun _ _ => hs1)
    (fun i hi => le_min (by norm_num) (hV0 i hi)) (fun _ _ => min_le_left _ _)
    hr0 (fun i _ => (hr1 i).trans (by norm_num)) hR hℓ hεI
  obtain ⟨Δp, hΔp, hprefixBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (half_pos hη₀) (show (0 : ℝ) < 18 by norm_num)
  refine ⟨η₀ / 2, half_pos hη₀, ?_⟩
  intro N hN
  obtain ⟨Δw, hΔw, hw⟩ := hfamily N hN
  refine ⟨min Δw Δp, lt_min hΔw hΔp, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale d P m T src hΩ K χ lev hχ hDmono hlev hlevn hlower hupper
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty hP hm hcard
  haveI := incLaw_prob hP hm hcard
  have src₀ := src.mono_eta hρ hρ1.le (show η₀ / 2 ≤ η₀ by linarith)
  let L := (N : ℝ) * Real.log 2
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  let good (i : ℕ) : Prop := ρ ≤ mesh N (lev (i + 1)) ∧ wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ
  let bad (i : ℕ) : ℝ := if good i then 0 else L * ((lev (i + 1) : ℝ) - lev i)
  let C := 1 + εI * Real.log 4
  let W (i : ℕ) : ℝ :=
    L * (((lev (i + 1) : ℝ) - lev i) * envelope k (V (χ i))) -
      (εI * L) * ((lev (i + 1) : ℝ) - lev i) - C - bad i
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmono (i : ℕ) (hi : i < K) : lev i ≤ lev (i + 1) := hlev i (i + 1) (by omega) (by omega)
  have hlen (i : ℕ) (hi : i < K) : 0 ≤ (lev (i + 1) : ℝ) - lev i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hmono i hi))
  have hW (i : ℕ) (hi : i < K) : W i ≤ information (incLaw P T m) (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T) := by
    by_cases hg : good i
    · have hpref (x : Plane) (hx : x ∈ P) (j : ℕ) (hj : j ≤ lev (i + 1) - lev i) :
          (((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N 0)).card : ℝ) ≤
            ρ ^ (-η₀) * (mesh N j) ^ s * ((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N j)).card :=
        src.original_pencil_prefix_allowance hρ hρ1 (by positivity) hs hs1 le_rfl
          (hprefixBudget ρ hρ (hρΔ.trans_le (min_le_right _ _))) x hx j
          (hg.1.trans (mesh_mono N (by omega)))
      have hiw := hw (χ i) (hχ i hi) ρ hρ (hρΔ.trans_le (min_le_left _ _)) hρ1 n (lev i) (lev (i + 1))
        (hmono i hi) (hlevn _ (by omega)) hscale hg.1 hg.2 s d P m T hs hs1 src₀
        (by
          intro j haj hjb
          exact (mul_le_mul_of_nonneg_right (min_le_right 2 (V (χ i)))
            (sub_nonneg.mpr (Nat.cast_le.mpr haj))).trans (hlower i hi j haj hjb)) hpref inferInstance
      have hlog : Real.log (1 / wmesh N (lev i) (lev (i + 1))) =
          L * ((lev (i + 1) : ℝ) - lev i) + Real.log 4 := by
        rw [log_inv_wmesh, Nat.cast_sub (hmono i hi)]
      rw [hlog] at hiw
      have hprice := mul_nonneg (hr0 (χ i) (hχ i hi)) hlog4
      dsimp only [W, C, bad]
      rw [if_pos hg]
      have hweak := mul_le_mul_of_nonneg_right (le_max_right 0 (envelope k (V (χ i))))
        (mul_nonneg hL.le (hlen i hi))
      nlinarith only [hiw, hprice, hweak]
    · have hi0 := information_nonneg (incLaw P T m) (X := gLab N (lev i) (lev (i + 1)) P T)
        (Y := cLab N (lev (i + 1)) P T) (Z := cLab N (lev i) P T)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      have hp := mul_le_mul_of_nonneg_right (henv1 (χ i)) (mul_nonneg hL.le (hlen i hi))
      have he := mul_nonneg hεI.le (mul_nonneg hL.le (hlen i hi))
      dsimp only [W, bad]
      rw [if_neg hg]
      nlinarith only [hi0, hp, he, hC]
  have hchain := prefix_chain_information_ge (incLaw P T m) K lev hmono W hW
  have htotal := window_lengths_sum K lev
  have hsumW : (∑ i ∈ range K, W i) =
      L * (∑ i ∈ range K, ((lev (i + 1) : ℝ) - lev i) * envelope k (V (χ i))) -
        εI * L * ((lev K : ℝ) - lev 0) - (K : ℝ) * C - ∑ i ∈ range K, bad i := by
    dsimp only [W]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul, htotal]
  rw [hsumW] at hchain
  let H : ℝ → ℝ := fun t => gridLogProfile N P ⌊t⌋₊
  have hH (a : ℕ) : H (a : ℝ) = gridLogProfile N P a := by simp [H]
  obtain ⟨u, v, huv, hvK, hcost⟩ := ProfileFunctional.cut_cost_of_monotone_partition_general H
    (fun i => (lev i : ℝ)) (fun i => V (χ i)) K hkhalf hεP
    (fun i j hij hj => Nat.cast_le.mpr (hlev i j hij hj)) hDmono
    (by intro i hi; simpa only [hH] using hupper i hi)
  dsimp only [ProfileFunctional.windowCost] at hcost
  simp only [hH] at hcost
  have hscaled := mul_le_mul_of_nonneg_left hcost hL.le
  refine ⟨u, v, huv, hvK, ?_⟩
  change L * _ - (K : ℝ) * C - (∑ i ∈ range K, bad i) ≤ _
  nlinarith only [hscaled, hchain]

end Submission.Obl.br3_ren_wang.Supercritical
