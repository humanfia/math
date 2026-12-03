/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalMeshDiagonal.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
CriticalMeshDiagonal.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CriticalMeshDiagonal.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteMenuConstruction
import Submission.Obl.br3_selected_profile_affine_block_laws.RealClockMenus
import Submission.Obl.br3_selected_profile_affine_block_laws.LevelBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open scoped FiniteApertureMesh

/-- Growing finite menus are realized on one strict subsequence of the
supplied original critical cap input. Every finite error, cap-level shift
and normalized reference-density cost is controlled before the inner
precision is chosen. The original particle and raw time remain the source. -/
theorem critical_mesh_diagonal {γ β m : ℝ} (F : CriticalInput γ β m)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 ≤ m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (k : ℕ → ℕ) (u : ∀ n, Fin (k n + 1) → ℝ) (τ Δ : ℕ → ℝ)
    (hτ : ∀ n, 0 < τ n) (hΔ : ∀ n, 0 < Δ n)
    (hu : ∀ n, StrictMono (u n)) (hutop : ∀ n, u n (Fin.last (k n)) = 1)
    (hulower : ∀ n i, 4 * τ n ≤ u n i)
    (hugap : ∀ n i j, i < j → 4 * τ n ≤ u n j - u n i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ M : ∀ n, FiniteApertureMesh γ (F.seq.ρ (φ n)) (1 + F.seq.a (φ n))
        (F.seq.data (φ n)).V (F.seq.data (φ n)).A₀ (F.seq.data (φ n)).c
        (Function.uncurry (F.seq.data (φ n)).p) (roundedClockStages (F.seq.ρ (φ n)) (u n)),
      ∀ n, (M n).Saturated β (Δ n) ∧
        (F.seq.data (φ n)).h ≤ (M n).level ∧
        (M n).level ≤ (F.seq.data (φ n)).h + Δ n ∧
        0 ≤ Real.log (M n).densityBound / Real.log (1 / F.seq.ρ (φ n)) ∧
        Real.log (M n).densityBound / Real.log (1 / F.seq.ρ (φ n)) ≤ Δ n ∧
        (∀ i, |stageDuration (F.seq.ρ (φ n)) (roundedClockStages (F.seq.ρ (φ n)) (u n) i) -
          u n i| ≤ Δ n) ∧
        (∀ i, ((M n).observation i).score γ ≤ (M n).level +
          β * stageDuration (F.seq.ρ (φ n)) (roundedClockStages (F.seq.ρ (φ n)) (u n) i) + Δ n) ∧
        (M n).originalFrame = (F.seq.data (φ n)).r := by
  classical
  have hK : 1 ≤ 1 + m := by linarith only [hm]
  have hτ1 (n : ℕ) : τ n ≤ 1 := by
    have hh := hulower n (Fin.last (k n))
    rw [hutop n] at hh
    linarith only [hh, hτ n]
  have hev (n : ℕ) : ∀ᶠ l in atTop,
      ∃ M : FiniteApertureMesh γ (F.seq.ρ l) (1 + F.seq.a l)
        (F.seq.data l).V (F.seq.data l).A₀ (F.seq.data l).c
        (Function.uncurry (F.seq.data l).p) (roundedClockStages (F.seq.ρ l) (u n)),
      M.Saturated β (Δ n) ∧
        (F.seq.data l).h ≤ M.level ∧ M.level ≤ (F.seq.data l).h + Δ n ∧
        0 ≤ Real.log M.densityBound / Real.log (1 / F.seq.ρ l) ∧
        Real.log M.densityBound / Real.log (1 / F.seq.ρ l) ≤ Δ n ∧
        (∀ i, |stageDuration (F.seq.ρ l) (roundedClockStages (F.seq.ρ l) (u n) i) - u n i| ≤ Δ n) ∧
        (∀ i, (M.observation i).score γ ≤ M.level +
          β * stageDuration (F.seq.ρ l) (roundedClockStages (F.seq.ρ l) (u n) i) + Δ n) ∧
        M.originalFrame = (F.seq.data l).r := by
    obtain ⟨δ₀, ρ₀, B, hδ₀, hρ₀, hB, Hρ⟩ := finite_mesh_exists_uniform
      hγ hγ1 (hτ n) (hτ1 n) hK Hbase (k n) (Δ n) (hΔ n)
    obtain ⟨ρclock, hρclock, Hclock⟩ := exists_precision_threshold
      (C := Real.log 2) (κ := min (τ n) (Δ n)) (lt_min (hτ n) (hΔ n))
    obtain ⟨ρdensity, hρdensity, Hdensity⟩ := exists_precision_threshold
      (C := Real.log B) (κ := Δ n) (hΔ n)
    obtain ⟨ρupper, hρupper, Hupper⟩ := exists_apertureBoundAt hγ hγ1
      (hτ n) ((hτ1 n).trans hK) (hΔ n) Hbase
    have hsmall := F.seq.precision_tendsto.eventually
      (gt_mem_nhds (lt_min (lt_min hρ₀ (lt_min hρclock (lt_min hρdensity hρupper))) zero_lt_one))
    have hnear := F.seq.excess_tendsto.eventually
      (lt_mem_nhds (show β - δ₀ < β by linarith only [hδ₀]))
    filter_upwards [hsmall, hnear] with l hl hn
    rcases lt_min_iff.mp hl with ⟨hcut, hρ1⟩
    rcases lt_min_iff.mp hcut with ⟨hc₀, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hcclock, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hcdensity, hcupper⟩
    have hρ := F.seq.precision_pos l
    have hell : 0 < Real.log (1 / F.seq.ρ l) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
    have hclock := Hclock (F.seq.ρ l) hρ (lt_min hcclock hρ1)
    have hclockτ := (hclock.trans_le (min_le_left _ _)).le
    have hclockΔ := (hclock.trans_le (min_le_right _ _)).le
    let menu := realClockMenu hρ hρ1 (hτ n) (u n) (hu n) (hutop n) (hulower n) (hugap n) hclockτ
    have hLK : 1 + F.seq.a l ≤ 1 + m := by linarith only [F.seq.aspect_le l]
    obtain ⟨M, hsat, hlow, hupp, hden, hframe⟩ := Hρ (F.seq.ρ l) hρ (lt_min hc₀ hρ1)
      (F.seq.a l) (F.seq.data l) (F.seq.aspect_pos l).le hLK hn.le menu
    have hd0 : 0 ≤ Real.log M.densityBound / Real.log (1 / F.seq.ρ l) :=
      div_nonneg (Real.log_nonneg M.one_le_density) hell.le
    have hdup : Real.log M.densityBound / Real.log (1 / F.seq.ρ l) ≤ Δ n :=
      (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le M.one_le_density) hden)
        hell.le).trans (Hdensity (F.seq.ρ l) hρ (lt_min hcdensity hρ1)).le
    refine ⟨M, hsat, hlow, hupp, hd0, hdup, ?_, ?_, hframe⟩
    · intro i
      have hupos : ∀ i, 0 ≤ u n i := fun i => by linarith only [hulower n i, hτ n]
      have hh := roundedClockStages_bounds hρ hρ1 hupos (hutop n) i
      apply abs_le.mpr
      constructor <;> linarith only [hh.1, hh.2, hclockΔ, hΔ n]
    · intro i
      let G := (M.observation i).obs.toAperture M.nonneg M.prob
      have hh := Hupper (F.seq.ρ l) hρ (lt_min hcupper hρ1)
        (stageDuration (F.seq.ρ l) (menu.stage i)) (1 + F.seq.a l)
        (menu.duration i).1 ((menu.duration i).2.trans (by linarith only [F.seq.aspect_pos l]))
        hLK G M.level M.cap
      exact ((M.observation i).obs.toAperture_score M.nonneg M.prob γ).symm.le.trans hh
  obtain ⟨φ, hφ, Hφ⟩ := extraction_forall_of_eventually hev
  choose M hM using Hφ
  exact ⟨φ, hφ, M, hM⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
