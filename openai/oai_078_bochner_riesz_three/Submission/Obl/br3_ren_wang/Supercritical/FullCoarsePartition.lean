import Submission.Obl.br3_ren_wang.Supercritical.DominatedFullCoarseProfileInformation

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3ChartChainCuts (cutCost)
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- A genuine exactly regular configuration supplies its OWN superlinear
profile partition and hence its full four-branch information cost for
the ACTUAL COARSE ordinary window-line observation under any later
small-power-dominated probability law on the original incidences. The
number of pieces and the input tolerance precede the block length. The
only losses are the displayed profile, window and short-scale losses. -/
theorem exists_dominated_full_coarse_partition_bound {γ s εP : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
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
          (cutCost s γ ((part.cut v : ℝ) - part.cut u)
            (gridLogProfile N P (part.cut u) - gridLogProfile N P a)
            (gridLogProfile N P (part.cut v) - gridLogProfile N P a)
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
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_grid_dominated_full_coarse_profile_information
    K (fun i => min 2 (εP * i)) hs.le hs1 hγ.le
    (fun i hi => le_min (by norm_num) (mul_nonneg hεP.le (Nat.cast_nonneg i)))
    (fun i hi => min_le_left _ _)
    (fun i hi => global_full_chart_rate hγ hbase hend hs hs1
      (le_min (by norm_num) (mul_nonneg hεP.le (Nat.cast_nonneg i))))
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

end Submission.Obl.br3_ren_wang.Supercritical
