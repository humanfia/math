import Submission.Obl.br3_ren_wang.Supercritical.ActualProfileInformation
import Submission.Obl.br3_ren_wang.CoarseWindowInformation
import Submission.Obl.br3_ren_wang.Supercritical.UniformDominatedWindows

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- The full three-branch profile cost is a lower bound on ACTUAL
COARSE ordinary-window information under any small-power-dominated law, uniformly over all source-dependent partitions
and all monotone slope patterns from a fixed finite dimension grid.
The tolerance precedes the block length; no sparse caps are imposed.
The angular rate is certified by ORIGINAL pencil prefixes through the
outer window length, independently of the original source dimension. -/
theorem uniform_grid_dominated_coarse_profile_information
    (G : ℕ) (V : ℕ → ℝ) {s k ℓ εP εI : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hkhalf : k ≤ 1 / 2)
    (hV0 : ∀ i < G, 0 ≤ V i)
    (hR : ∀ i < G, RFrozen s (min 2 (V i)) (max 0 (envelope k (V i))))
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
          ((gridLogProfile N P (lev u) + gridLogProfile N P (lev v)) / 2 -
            gridLogProfile N P (lev 0) + k * ((lev v : ℝ) - lev u) +
              ((lev K : ℝ) - lev v) - (εP + εI) * ((lev K : ℝ) - lev 0)) -
          (K : ℝ) * (1 + εI * Real.log 4 + Real.log 121) -
          (∑ i ∈ range K, if ρ ≤ mesh N (lev (i + 1)) ∧
              wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
          information (tableMeasure q) (gLab N (lev 0) (lev K) P T)
            (cLab N (lev K) P T) (cLab N (lev 0) P T) := by
  classical
  have hr0 (i : ℕ) (_hi : i < G) : 0 ≤ max 0 (envelope k (V i)) := le_max_left _ _
  have henv1 (i : ℕ) : envelope k (V i) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 (i : ℕ) : max 0 (envelope k (V i)) ≤ 1 := max_le zero_le_one (henv1 i)
  obtain ⟨η₀, ζ, hη₀, hζ, hfamily⟩ := uniform_finite_dominated_window_rates G (fun _ => s)
    (fun i => min 2 (V i)) (fun i => max 0 (envelope k (V i))) (fun _ _ => hs) (fun _ _ => hs1)
    (fun i hi => le_min (by norm_num) (hV0 i hi)) (fun _ _ => min_le_left _ _)
    (fun i _ => (hr1 i).trans (by norm_num)) hR hℓ hεI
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
    L * (((lev (i + 1) : ℝ) - lev i) * envelope k (V (χ i))) -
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
          exact (mul_le_mul_of_nonneg_right (min_le_right 2 (V (χ i)))
            (sub_nonneg.mpr (Nat.cast_le.mpr haj))).trans (hlower i hi j haj hjb)) hpref inferInstance q hq hq1 hdom
      have hlog : Real.log (1 / wmesh N (lev i) (lev (i + 1))) =
          L * ((lev (i + 1) : ℝ) - lev i) + Real.log 4 := by
        rw [log_inv_wmesh, Nat.cast_sub (hmono i hi)]
      rw [hlog] at hiw
      have hprice := mul_nonneg (hr0 (χ i) (hχ i hi)) hlog4
      dsimp only [W, C, bad]
      rw [if_pos hg]
      have hweak := mul_le_mul_of_nonneg_right (le_max_right 0 (envelope k (V (χ i))))
        (mul_nonneg hL.le (hlen i hi))
      have hlog2 : Real.log 2 ≤ 1 := by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [hh]
      nlinarith only [hiw, hprice, hweak, hlog2]
    · have hi0 := information_nonneg (tableMeasure q) (X := gLab N (lev i) (lev (i + 1)) P T)
        (Y := cLab N (lev (i + 1)) P T) (Z := cLab N (lev i) P T)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      have hp := mul_le_mul_of_nonneg_right (henv1 (χ i)) (mul_nonneg hL.le (hlen i hi))
      have he := mul_nonneg hεI.le (mul_nonneg hL.le (hlen i hi))
      dsimp only [W, bad]
      rw [if_neg hg]
      nlinarith only [hi0, hp, he, hC]
  have hchain := CoarseWindow.coarse_chain_information_ge (tableMeasure q) K lev hlev W hW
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
  change L * _ - (K : ℝ) * (C + Real.log 121) - (∑ i ∈ range K, bad i) ≤ _
  nlinarith only [hscaled, hchain]


/-- A genuine exactly regular configuration supplies its OWN superlinear
profile partition and hence its full three-branch information cost for
the ACTUAL COARSE ordinary window-line observation under any later
small-power-dominated probability law on the original incidences. The
number of pieces and the input tolerance precede the block length. The
only losses are the displayed profile, window and short-scale losses. -/
theorem exists_dominated_coarse_partition_bound {γ s εP : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : GlobalRate γ) (hend : EndpointFamily)
    (hεP : 0 < εP) :
    ∃ K : ℕ, 0 < K ∧ ∀ ℓ εI : ℝ, 0 < ℓ → 0 < εI →
      ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) → ∀ (a b : ℕ), a ≤ b → b ≤ n →
      (∀ x ∈ P, ∀ j ≤ b - a,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∃ part : SuperlinearPartition (gridLogProfile N P) a b K 0 εP,
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        ((N : ℝ) * Real.log 2) *
          ((gridLogProfile N P (part.cut u) + gridLogProfile N P (part.cut v)) / 2 -
            gridLogProfile N P a + (s / 2 - γ) * ((part.cut v : ℝ) - part.cut u) +
              ((b : ℝ) - part.cut v) - (εP + εI) * ((b : ℝ) - a)) -
          (K : ℝ) * (1 + εI * Real.log 4 + Real.log 121) -
          (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
              wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
          information (tableMeasure q) (gLab N a b P T)
            (cLab N b P T) (cLab N a P T) := by
  classical
  obtain ⟨K, hK, hpart⟩ := exists_superlinear_partition 0 2 εP hεP
  refine ⟨K, hK, ?_⟩
  intro ℓ εI hℓ hεI
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_grid_dominated_coarse_profile_information K (fun i => min 2 (εP * i))
    hs.le hs1.le (show s / 2 - γ ≤ 1 / 2 by linarith)
    (fun i hi => le_min (by norm_num) (mul_nonneg hεP.le (Nat.cast_nonneg i)))
    (fun i hi => by
      have hr := global_profile_grid_rate_general hγ hs hs1 hbase hend
        (le_min (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hεP.le (Nat.cast_nonneg i)))
        (min_le_left 2 (εP * i))
      simpa only [min_eq_right (min_le_left 2 (εP * i))] using hr)
    hℓ hεP.le hεI
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom a b hab hbn hprefix
  obtain ⟨hp⟩ := exact_profile_of_frozen_regularity hρ hscale src.cfg
    (blockGrid N) (fun _ _ _ => rfl) src.point_regular
  have hmono (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) :
      0 ≤ gridLogProfile N P j - gridLogProfile N P i := by
    rw [gridLogProfile_interval hp src.cfg.1 hij hjn]
    apply div_nonneg _ (mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))).le
    exact sum_nonneg (fun v hv => hp.log_branching_nonneg ((mem_Ico.mp hv).2.trans_le hjn))
  have hlip := gridLogProfile_lipschitz hN hp src.cfg.1
  obtain ⟨part⟩ := hpart (gridLogProfile N P) a b hab
    (by intro j haj hjb; simpa only [zero_mul] using hmono a j haj (hjb.trans hbn))
    (by intro i j hai hij hjb; exact (le_abs_self _).trans (hlip i j hij (hjb.trans hbn)))
  obtain ⟨u, v, huv, hvK, hcost⟩ := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom
    K id part.cut (fun i hi => hi)
    (fun i j hij _ => min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hεP.le))
    part.mono (fun i hi => (part.bounds i hi).2.trans hbn)
    (by
      intro i hi j hij hj
      change min 2 (εP * i) * ((j : ℝ) - part.cut i) ≤ _
      exact (mul_le_mul_of_nonneg_right (min_le_right 2 (εP * i))
        (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans (by
          simpa only [zero_add] using part.lower i hi j hij hj))
    (by
      intro i hi
      change gridLogProfile N P (part.cut (i + 1)) - gridLogProfile N P (part.cut i) ≤
        (min 2 (εP * i) + εP) * ((part.cut (i + 1) : ℝ) - part.cut i)
      by_cases hdi : εP * i ≤ 2
      · rw [min_eq_right hdi]
        simpa only [zero_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using part.upper i hi
      · rw [min_eq_left (le_of_not_ge hdi)]
        have hmono' := part.mono i (i + 1) (by omega) (by omega)
        exact ((le_abs_self _).trans
          (hlip _ _ hmono' ((part.bounds (i + 1) (by omega)).2.trans hbn))).trans
            (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 + εP)
              (sub_nonneg.mpr (Nat.cast_le.mpr hmono'))))
    (by simpa only [part.first, part.last] using hprefix)
  refine ⟨part, u, v, huv, hvK, ?_⟩
  simpa only [id_eq, part.first, part.last] using hcost

/-- A genuine exactly regular configuration supplies its OWN superlinear
profile partition and hence its full three-branch information cost for
the ACTUAL COARSE ordinary window-line observation under any later
small-power-dominated probability law on the original incidences. The
number of pieces and the input tolerance precede the block length. The
only losses are the displayed profile, window and short-scale losses. -/
theorem uniform_actual_dominated_coarse_profile_information {γ s ℓ εP εI : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : GlobalRate γ) (hend : EndpointFamily)
    (hℓ : 0 < ℓ) (hεP : 0 < εP) (hεI : 0 < εI) :
    ∃ K : ℕ, 0 < K ∧ ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) → ∀ (a b : ℕ), a ≤ b → b ≤ n →
      (∀ x ∈ P, ∀ j ≤ b - a,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∃ part : SuperlinearPartition (gridLogProfile N P) a b K 0 εP,
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        ((N : ℝ) * Real.log 2) *
          ((gridLogProfile N P (part.cut u) + gridLogProfile N P (part.cut v)) / 2 -
            gridLogProfile N P a + (s / 2 - γ) * ((part.cut v : ℝ) - part.cut u) +
              ((b : ℝ) - part.cut v) - (εP + εI) * ((b : ℝ) - a)) -
          (K : ℝ) * (1 + εI * Real.log 4 + Real.log 121) -
          (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
              wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
          information (tableMeasure q) (gLab N a b P T)
            (cLab N b P T) (cLab N a P T) := by
  obtain ⟨K, hK, hfamily⟩ := exists_dominated_coarse_partition_bound
    hγ hs hs1 hbase hend hεP
  exact ⟨K, hK, hfamily ℓ εI hℓ hεI⟩

end Submission.Obl.br3_ren_wang.Supercritical
