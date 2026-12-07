import Submission.Obl.br3_ren_wang.Supercritical.ActualProfileInformation
import Submission.Obl.br3_ren_wang.CoarseWindowInformation
import Submission.Obl.br3_ren_wang.Supercritical.UniformDominatedWindows
import Submission.Obl.br3_ren_wang.Supercritical.FullChartRates
import Submission.Obl.br3_ren_wang.Supercritical.NonnegativeChartCuts
import Submission.Lib.BR3ChartProfileTools.Information

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3ChartChainCuts (rate cutCost depth height chainCost cutCost_mono)
open Submission.Lib.BR3ChartProfileTools.Information (information_cancellation)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- The full four-branch profile cost is a lower bound on ACTUAL
COARSE ordinary-window information under any small-power-dominated law, uniformly over all source-dependent partitions
and all monotone slope patterns from a fixed finite dimension grid.
The tolerance precedes the block length; no sparse caps are imposed.
The angular rate is certified by ORIGINAL pencil prefixes through the
outer window length, independently of the original source dimension. -/
theorem uniform_grid_dominated_full_coarse_profile_information
    (G : ℕ) (V : ℕ → ℝ) {s γ ℓ εP εI : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    (hV0 : ∀ i < G, 0 ≤ V i)
    (hV2 : ∀ i < G, V i ≤ 2)
    (hR : ∀ i < G, RFrozen s (V i) (rate s γ (V i)))
    (hℓ : 0 < ℓ) (hεP : 0 ≤ εP) (hεI : 0 < εI) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) → ∀ (K : ℕ) (χ lev : ℕ → ℕ),
      (∀ i < K, χ i < G) →
      (∀ i j : ℕ, i ≤ j → j < K → V (χ i) ≤ V (χ j)) →
      (∀ i j : ℕ, i ≤ j → j ≤ K → lev i ≤ lev j) →
      (∀ i : ℕ, i ≤ K → lev i ≤ n) →
      (∀ i : ℕ, i < K → ∀ j : ℕ, lev i ≤ j → j ≤ lev (i + 1) →
        V (χ i) * ((j : ℝ) - lev i) ≤ gridLogProfile N P j - gridLogProfile N P (lev i)) →
      (∀ i : ℕ, i < K → gridLogProfile N P (lev (i + 1)) - gridLogProfile N P (lev i) ≤
        (V (χ i) + εP) * ((lev (i + 1) : ℝ) - lev i)) →
      (∀ x ∈ P, ∀ j ≤ lev K - lev 0,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        ((N : ℝ) * Real.log 2) *
          (cutCost s γ ((lev v : ℝ) - lev u)
            (gridLogProfile N P (lev u) - gridLogProfile N P (lev 0))
            (gridLogProfile N P (lev v) - gridLogProfile N P (lev 0))
            ((lev K : ℝ) - lev v) - (εP + εI) * ((lev K : ℝ) - lev 0)) -
          (K : ℝ) * (1 + εI * Real.log 4 + Real.log 121) -
          (∑ i ∈ range K, if ρ ≤ mesh N (lev (i + 1)) ∧
              wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
          information (tableMeasure q) (gLab N (lev 0) (lev K) P T)
            (cLab N (lev K) P T) (cLab N (lev 0) P T) := by
  classical
  have hr0 (i : ℕ) (hi : i < G) : 0 ≤ rate s γ (V i) := full_chart_rate_nonneg hs (hV0 i hi)
  have hr1 (i : ℕ) : rate s γ (V i) ≤ 1 := full_chart_rate_le_one _ _ _
  obtain ⟨η₀, ζ, hη₀, hζ, hfamily⟩ := uniform_finite_dominated_window_rates G (fun _ => s)
    V (fun i => rate s γ (V i)) (fun _ _ => hs) (fun _ _ => hs1)
    hV0 hV2 (fun i _ => (hr1 i).trans (by norm_num)) hR hℓ hεI
  refine ⟨η₀, ζ, hη₀, hζ, ?_⟩
  intro N hN
  obtain ⟨Δw, hΔw, hw⟩ := hfamily N hN
  refine ⟨Δw, hΔw, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom K χ lev hχ hDmono hlev hlevn hlower hupper hprefix
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty hP hm hcard
  haveI := tableMeasure_probability q hq hq1
  let L := (N : ℝ) * Real.log 2
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  let good (i : ℕ) : Prop := ρ ≤ mesh N (lev (i + 1)) ∧ wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ
  let bad (i : ℕ) : ℝ := if good i then 0 else L * ((lev (i + 1) : ℝ) - lev i)
  let C := 1 + εI * Real.log 4
  let W (i : ℕ) : ℝ :=
    L * (((lev (i + 1) : ℝ) - lev i) * rate s γ (V (χ i))) -
      (εI * L) * ((lev (i + 1) : ℝ) - lev i) - C - bad i
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmono (i : ℕ) (hi : i < K) : lev i ≤ lev (i + 1) := hlev i (i + 1) (by omega) (by omega)
  have hlen (i : ℕ) (hi : i < K) : 0 ≤ (lev (i + 1) : ℝ) - lev i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hmono i hi))
  have hW (i : ℕ) (hi : i < K) : W i ≤ information (tableMeasure q) (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T) := by
    by_cases hg : good i
    · have hpref (x : Plane) (hx : x ∈ P) (j : ℕ) (hj : j ≤ lev (i + 1) - lev i) :
          (((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N 0)).card : ℝ) ≤
            ρ ^ (-η₀) * (mesh N j) ^ s * ((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N j)).card :=
        hprefix x hx j (by
          have hlo := hlev 0 i (Nat.zero_le _) (by omega : i ≤ K)
          have hhi := hlev (i + 1) K (by omega : i + 1 ≤ K) le_rfl
          omega)
      have hiw := hw (χ i) (hχ i hi) ρ hρ hρΔ hρ1 n (lev i) (lev (i + 1))
        (hmono i hi) (hlevn _ (by omega)) hscale hg.1 hg.2 s₀ d P m T hs₀ hs₀1 src
        (by
          intro j haj hjb
          exact hlower i hi j haj hjb) hpref inferInstance q hq hq1 hdom
      have hlog : Real.log (1 / wmesh N (lev i) (lev (i + 1))) =
          L * ((lev (i + 1) : ℝ) - lev i) + Real.log 4 := by
        rw [log_inv_wmesh, Nat.cast_sub (hmono i hi)]
      rw [hlog] at hiw
      have hprice := mul_nonneg (hr0 (χ i) (hχ i hi)) hlog4
      dsimp only [W, C, bad]
      rw [if_pos hg]
      have hlog2 : Real.log 2 ≤ 1 := by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [hh]
      nlinarith only [hiw, hprice, hlog2]
    · have hi0 := information_nonneg (tableMeasure q) (X := gLab N (lev i) (lev (i + 1)) P T)
        (Y := cLab N (lev (i + 1)) P T) (Z := cLab N (lev i) P T)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      have hp := mul_le_mul_of_nonneg_right (hr1 (χ i)) (mul_nonneg hL.le (hlen i hi))
      have he := mul_nonneg hεI.le (mul_nonneg hL.le (hlen i hi))
      dsimp only [W, bad]
      rw [if_neg hg]
      nlinarith only [hi0, hp, he, hC]
  have hchain := CoarseWindow.coarse_chain_information_ge (tableMeasure q) K lev hlev W hW
  have htotal := window_lengths_sum K lev
  have hsumW : (∑ i ∈ range K, W i) =
      L * (∑ i ∈ range K, ((lev (i + 1) : ℝ) - lev i) * rate s γ (V (χ i))) -
        εI * L * ((lev K : ℝ) - lev 0) - (K : ℝ) * C - ∑ i ∈ range K, bad i := by
    dsimp only [W]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul, htotal]
  rw [hsumW] at hchain
  let l := fun i => (lev (i + 1) : ℝ) - lev i
  let D := fun i => V (χ i)
  let F := fun j => gridLogProfile N P (lev j) - gridLogProfile N P (lev 0) -
    εP * ((lev j : ℝ) - lev 0)
  have hF (j : ℕ) (hj : j ≤ K) : F j ≤ height l D j := by
    induction j with
    | zero => simp only [F, sub_self, mul_zero, height, range_zero, sum_empty, le_refl]
    | succ j ih =>
      have hprev := ih (by omega)
      have hu := hupper j (by omega)
      simp only [F, height, sum_range_succ] at hprev ⊢
      dsimp only [l, D]
      nlinarith only [hprev, hu]
  obtain ⟨u, v, huv, hvK, hcut⟩ := FullChartCuts.inherited_cut_bound
    (fun _ => s) γ l D F K hγ (fun i hi => hlen i hi)
    (fun i hi => hV0 _ (hχ i hi)) hDmono
    (fun _ _ => ⟨hs, hs1⟩) (fun _ _ _ _ => le_rfl) hF
  have hd (j : ℕ) : depth l j = (lev j : ℝ) - lev 0 := by
    simpa only [depth, l] using sum_range_sub (fun i => (lev i : ℝ)) j
  have hdepth : depth l v - depth l u = (lev v : ℝ) - lev u := by rw [hd, hd]; ring
  have htail : depth l K - depth l v = (lev K : ℝ) - lev v := by rw [hd, hd]; ring
  have hcost : chainCost (fun _ => s) γ l D K =
      ∑ i ∈ range K, ((lev (i + 1) : ℝ) - lev i) * rate s γ (V (χ i)) := rfl
  rw [hdepth, htail, hcost] at hcut
  let E := εP * ((lev K : ℝ) - lev 0)
  have hEu : εP * ((lev u : ℝ) - lev 0) ≤ E := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr (hlev u K (huv.trans hvK) le_rfl)) _) hεP
  have hEv : εP * ((lev v : ℝ) - lev 0) ≤ E := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Nat.cast_le.mpr (hlev v K hvK le_rfl)) _) hεP
  have hmonoCost := cutCost_mono (p := s) (γ := γ)
    (L := (lev v : ℝ) - lev u) (tail := (lev K : ℝ) - lev v)
    (show gridLogProfile N P (lev u) - gridLogProfile N P (lev 0) - E ≤ F u by
      dsimp only [F]; linarith only [hEu])
    (show gridLogProfile N P (lev v) - gridLogProfile N P (lev 0) - E ≤ F v by
      dsimp only [F]; linarith only [hEv])
  have hcancel := information_cancellation s γ ((lev v : ℝ) - lev u)
    (gridLogProfile N P (lev u) - gridLogProfile N P (lev 0))
    (gridLogProfile N P (lev v) - gridLogProfile N P (lev 0)) ((lev K : ℝ) - lev v) E
  have hfunctional : cutCost s γ ((lev v : ℝ) - lev u)
      (gridLogProfile N P (lev u) - gridLogProfile N P (lev 0))
      (gridLogProfile N P (lev v) - gridLogProfile N P (lev 0)) ((lev K : ℝ) - lev v) - E ≤
      ∑ i ∈ range K, ((lev (i + 1) : ℝ) - lev i) * rate s γ (V (χ i)) := by
    linarith only [hmonoCost, hcut, hcancel]
  have hscaled := mul_le_mul_of_nonneg_left hfunctional hL.le
  refine ⟨u, v, huv, hvK, ?_⟩
  change L * _ - (K : ℝ) * (C + Real.log 121) - (∑ i ∈ range K, bad i) ≤ _
  dsimp only [E] at hscaled
  nlinarith only [hscaled, hchain]

end Submission.Obl.br3_ren_wang.Supercritical
