/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalPredecessors.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalStart
import Submission.Obl.br3_selected_profile_affine_block_laws.PredecessorNesting

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3CapRoot

def finiteCapAperture {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) :
    ApertureTable γ ρ 1 (1 + a) 0 a where
  n := F.n
  m := F.m
  p := F.p
  μ := F.μ
  ν := F.ν
  V := F.V
  A₀ := F.A₀
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  level := F.h
  nonneg := F.nonneg
  prob := F.prob
  row := F.row
  col := F.col
  time := F.time
  sep := by simpa only [Real.rpow_one] using F.sep
  width := by
    intro i j hij
    simpa only [InRectangle, Real.rpow_zero, zero_add, Real.rpow_one, and_assoc] using F.compat i j hij
  cap := F.cap

theorem finiteCapAperture_score {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) :
    (finiteCapAperture F).score = F.excess + F.h := by
  dsimp only [finiteCapAperture, ApertureTable.score, FiniteCapData.excess]
  ring

noncomputable def criticalPredecessorDepth {γ β m : ℝ}
    (F : CriticalSequence γ β m) (u : ℝ) (l : ℕ) : ℝ :=
  dyadicTimeDepth (F.ρ l) (dyadicTimeLevel (F.ρ l) u)

abbrev CriticalPredecessorRoots {γ β m : ℝ}
    (F : CriticalSequence γ β m) (u : ℝ) (l : ℕ) :=
  CoarseRootFamily (finiteCapAperture (F.data l)) (dyadicTimeLevel (F.ρ l) u)

noncomputable def criticalPredecessor {γ β m : ℝ}
    (F : CriticalSequence γ β m) (u : ℝ) (l : ℕ) (O : CriticalPredecessorRoots F u l) :
    ApertureData (F.ρ l) (criticalPredecessorDepth F u l) (1 + F.a l) :=
  coarseRootPredecessor (finiteCapAperture (F.data l)) (F.precision_pos l)
    (F.precision_lt_one l) (by norm_num) (dyadicTimeLevel (F.ρ l) u) (F.data l).norm O

theorem criticalPredecessorDepth_tendsto {γ β m : ℝ}
    (F : CriticalSequence γ β m) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (criticalPredecessorDepth F u) atTop (𝓝 u) := by
  have hlog := log_precision_tendsto F.precision_pos F.precision_tendsto
  have herror : Tendsto (fun l => Real.log 2 / Real.log (1 / F.ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hbound (l : ℕ) := dyadicTimeDepth_level_bounds (F.precision_pos l)
    (F.precision_lt_one l) hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun l => u - Real.log 2 / Real.log (1 / F.ρ l)) atTop (𝓝 u) by
      simpa using tendsto_const_nhds.sub herror) tendsto_const_nhds
  · intro l
    have hh := (hbound l).2.2
    change u - Real.log 2 / Real.log (1 / F.ρ l) ≤ criticalPredecessorDepth F u l
    exact (sub_lt_iff_lt_add.mpr hh).le
  · exact fun l => (hbound l).2.1

/-- At any fixed intermediate duration the actual predecessor can be chosen
between matching upper and lower rate estimates. -/
theorem eventually_criticalPredecessor_bounds {γ β m : ℝ}
    (F : CriticalSequence γ β m) (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    {u κ : ℝ} (hu : 0 < u) (hu1 : u < 1) (hκ : 0 < κ) :
    ∀ᶠ l in atTop, ∃ O : CriticalPredecessorRoots F u l,
      (finiteCapAperture (F.data l)).score ≤ (criticalPredecessor F u l O).score γ +
        β * (1 - criticalPredecessorDepth F u l) + 2 * κ +
        Real.log 14641 / Real.log (1 / F.ρ l) ∧
      (criticalPredecessor F u l O).score γ ≤
        (F.data l).h + β * criticalPredecessorDepth F u l + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_exists_root_predecessor hγ hγ1
    (show 0 < (1 - u) / 2 by linarith) (show (1 - u) / 2 ≤ 1 + m by linarith)
    hκ hκ Hbase
  obtain ⟨ρ₁, hρ₁, Hρ₁⟩ := finiteBound_uniform_aperture_root hγ hγ1
    (show 0 < u / 2 by linarith) (show u / 2 ≤ 1 + m by linarith) hκ Hbase
  have hsmall₀ := F.precision_tendsto.eventually
    (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hsmall₁ := F.precision_tendsto.eventually
    (gt_mem_nhds (lt_min hρ₁ zero_lt_one))
  have htime := (criticalPredecessorDepth_tendsto F hu.le).eventually
    (lt_mem_nhds (show u / 2 < u by linarith))
  filter_upwards [hsmall₀, hsmall₁, htime] with l hl₀ hl₁ htime
  have hr := dyadicTimeDepth_level_bounds (F.precision_pos l) (F.precision_lt_one l) hu.le
  have hlowtime : (1 - u) / 2 ≤ 1 - criticalPredecessorDepth F u l := by
    change (1 - u) / 2 ≤ 1 - dyadicTimeDepth (F.ρ l) (dyadicTimeLevel (F.ρ l) u)
    linarith [hr.2.1]
  obtain ⟨O, hO⟩ := Hρ (F.ρ l) (F.precision_pos l) hl₀ 1 (1 + F.a l) 0 (F.a l)
    (by norm_num) (F.aspect_pos l).le (by linarith) (by linarith [F.aspect_le l])
    (finiteCapAperture (F.data l)) (dyadicTimeLevel (F.ρ l) u) hlowtime (F.data l).norm
  refine ⟨O, ?_, ?_⟩
  · change (finiteCapAperture (F.data l)).score ≤
        (criticalPredecessor F u l O).score γ +
          β * (1 - criticalPredecessorDepth F u l) + κ + κ +
          Real.log 14641 / Real.log (1 / F.ρ l) at hO
    convert hO using 1 <;> ring
  · exact Hρ₁ (F.ρ l) (F.precision_pos l) hl₁ _ _ htime.le
      (by dsimp only [criticalPredecessorDepth] at hr ⊢; linarith [hr.2.1, F.aspect_pos l])
      (by linarith [F.aspect_le l]) (criticalPredecessor F u l O) (F.data l).h
      (rootBound_of_finiteCapData (F.data l) (F.precision_pos l) (F.precision_lt_one l))

/-- A fixed earlier time has concrete near-saturated predecessors along
one strict subsequence of the critical input. -/
theorem exists_saturated_criticalPredecessors {γ β m : ℝ}
    (F : SaturatedCriticalInput γ β m) (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ O : ∀ l, CriticalPredecessorRoots F.seq u (φ l),
        Tendsto (fun l => (criticalPredecessor F.seq u (φ l) (O l)).score γ)
          atTop (𝓝 (F.τ + β * u)) := by
  classical
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ (n : ℕ) : 0 < κ n := by dsimp [κ]; positivity
  have hκlim : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, Hφ⟩ := extraction_forall_of_eventually
    (fun n => eventually_criticalPredecessor_bounds F.seq hγ hγ1 hm Hbase hu hu1 (hκ n))
  choose O hO using Hφ
  refine ⟨φ, hφ, O, ?_⟩
  have hlim := hφ.tendsto_atTop
  have hdepth := (criticalPredecessorDepth_tendsto F.seq hu.le).comp hlim
  have hlog := (log_precision_tendsto F.seq.precision_pos F.seq.precision_tendsto).comp hlim
  have herror : Tendsto (fun l => Real.log 14641 / Real.log (1 / F.seq.ρ (φ l)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have hβr : Tendsto (fun l => β * (1 - criticalPredecessorDepth F.seq u (φ l)))
      atTop (𝓝 (β * (1 - u))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hdepth)
  have htwo : Tendsto (fun l => 2 * κ l) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul hκlim
  have hlow : Tendsto (fun l => (F.seq.data (φ l)).excess + (F.seq.data (φ l)).h -
        β * (1 - criticalPredecessorDepth F.seq u (φ l)) - 2 * κ l -
        Real.log 14641 / Real.log (1 / F.seq.ρ (φ l))) atTop (𝓝 (F.τ + β * u)) := by
    have heq : β + F.τ - β * (1 - u) = F.τ + β * u := by ring
    simpa only [Function.comp_def, sub_zero, heq] using
      ((((F.seq.excess_tendsto.add F.level_tendsto).comp hlim).sub hβr).sub htwo).sub herror
  have hupp : Tendsto (fun l => (F.seq.data (φ l)).h +
        β * criticalPredecessorDepth F.seq u (φ l) + κ l)
        atTop (𝓝 (F.τ + β * u)) := by
    simpa using ((F.level_tendsto.comp hlim).add (tendsto_const_nhds.mul hdepth)).add hκlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp
  · intro l
    have hh := (hO l).1
    rw [finiteCapAperture_score] at hh
    linarith only [hh]
  · exact fun l => (hO l).2

end Submission.Obl.br3_selected_profile_affine_block_laws
