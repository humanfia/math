/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalDyadicMeshes.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/- Original terminal-frame invariant and its preservation additionally adapted
from this LOT tree, o080/x0559, commit f5e5a654358a127b507c113a82365eb1f7ac5a9f,
CriticalDyadicMeshes.lean. Original attributions below are retained. -/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CriticalDyadicMeshes.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalMeshDiagonal
import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open scoped FiniteApertureMesh

noncomputable def meshError (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem meshError_pos (n : ℕ) : 0 < meshError n := by unfold meshError; positivity

theorem meshError_tendsto : Tendsto meshError atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- One common sequence with an increasing nested dyadic menu. All its
finite laws come from one strict subsequence of the supplied critical input. -/
structure CriticalDyadicMeshes {γ β m : ℝ} (F : CriticalInput γ β m) where
  index : ℕ → ℕ
  index_strict : StrictMono index
  mesh : ∀ n, FiniteApertureMesh γ (F.seq.ρ (index n)) (1 + F.seq.a (index n))
    (F.seq.data (index n)).V (F.seq.data (index n)).A₀ (F.seq.data (index n)).c
    (Function.uncurry (F.seq.data (index n)).p)
    (roundedClockStages (F.seq.ρ (index n)) (dyadicMenuTime n))
  saturated : ∀ n, (mesh n).Saturated β (meshError n)
  level_bounds : ∀ n, (F.seq.data (index n)).h ≤ (mesh n).level ∧
    (mesh n).level ≤ (F.seq.data (index n)).h + meshError n
  density_bounds : ∀ n, 0 ≤ Real.log (mesh n).densityBound / Real.log (1 / F.seq.ρ (index n)) ∧
    Real.log (mesh n).densityBound / Real.log (1 / F.seq.ρ (index n)) ≤ meshError n
  clock_bounds : ∀ n i,
    |stageDuration (F.seq.ρ (index n))
      (roundedClockStages (F.seq.ρ (index n)) (dyadicMenuTime n) i) - dyadicMenuTime n i| ≤ meshError n
  score_upper : ∀ n i, ((mesh n).observation i).score γ ≤ (mesh n).level +
    β * stageDuration (F.seq.ρ (index n))
      (roundedClockStages (F.seq.ρ (index n)) (dyadicMenuTime n) i) + meshError n
  originalFrame_eq : ∀ n, (mesh n).originalFrame = (F.seq.data (index n)).r

theorem exists_critical_dyadic_meshes {γ β m : ℝ} (F : CriticalInput γ β m)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 ≤ m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) : Nonempty (CriticalDyadicMeshes F) := by
  obtain ⟨φ, hφ, M, hM⟩ := critical_mesh_diagonal F hγ hγ1 hm Hbase
    dyadicMenuSize dyadicMenuTime dyadicMenuGap meshError dyadicMenuGap_pos meshError_pos
    dyadicMenuTime_strictMono dyadicMenuTime_last dyadicMenuTime_lower dyadicMenuTime_gap
  exact ⟨{
    index := φ
    index_strict := hφ
    mesh := M
    saturated := fun n => (hM n).1
    level_bounds := fun n => ⟨(hM n).2.1, (hM n).2.2.1⟩
    density_bounds := fun n => ⟨(hM n).2.2.2.1, (hM n).2.2.2.2.1⟩
    clock_bounds := fun n => (hM n).2.2.2.2.2.1
    score_upper := fun n => (hM n).2.2.2.2.2.2.1
    originalFrame_eq := fun n => (hM n).2.2.2.2.2.2.2 }⟩

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

theorem level_tendsto : Tendsto (fun n => (S.mesh n).level) atTop (𝓝 F.τ) := by
  have hbase := F.level_tendsto.comp S.index_strict.tendsto_atTop
  have hupp := hbase.add meshError_tendsto
  simp only [add_zero] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hbase hupp
    (fun n => (S.level_bounds n).1) (fun n => (S.level_bounds n).2)

theorem density_cost_tendsto :
    Tendsto (fun n => Real.log (S.mesh n).densityBound / Real.log (1 / F.seq.ρ (S.index n)))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds meshError_tendsto
    (fun n => (S.density_bounds n).1) (fun n => (S.density_bounds n).2)

theorem duration_tendsto (i : ∀ n, Fin (dyadicMenuSize n + 1)) {u : ℝ}
    (hu : Tendsto (fun n => dyadicMenuTime n (i n)) atTop (𝓝 u)) :
    Tendsto (fun n => stageDuration (F.seq.ρ (S.index n))
      (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (i n))) atTop (𝓝 u) := by
  have hlo : Tendsto (fun n => dyadicMenuTime n (i n) - meshError n) atTop (𝓝 u) := by
    simpa only [sub_zero] using hu.sub meshError_tendsto
  have hup : Tendsto (fun n => dyadicMenuTime n (i n) + meshError n) atTop (𝓝 u) := by
    simpa only [add_zero] using hu.add meshError_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
  · intro n
    have hh := (abs_le.mp (S.clock_bounds n (i n))).1
    linarith only [hh]
  · intro n
    have hh := (abs_le.mp (S.clock_bounds n (i n))).2
    linarith only [hh]

/-- Any sequence of retained times approaching a fixed time has the same
saturated score limit on this one original subsequence. -/
theorem score_tendsto (i : ∀ n, Fin (dyadicMenuSize n + 1)) {u : ℝ}
    (hu : Tendsto (fun n => dyadicMenuTime n (i n)) atTop (𝓝 u)) :
    Tendsto (fun n => ((S.mesh n).observation (i n)).score γ) atTop (𝓝 (F.τ + β * u)) := by
  have hβ : Tendsto (fun _ : ℕ => β) atTop (𝓝 β) := tendsto_const_nhds
  have hvalue := S.level_tendsto.add (hβ.mul (S.duration_tendsto i hu))
  have hlo : Tendsto (fun n => (S.mesh n).level + β * stageDuration (F.seq.ρ (S.index n))
      (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (i n)) - meshError n)
      atTop (𝓝 (F.τ + β * u)) := by simpa only [sub_zero] using hvalue.sub meshError_tendsto
  have hup : Tendsto (fun n => (S.mesh n).level + β * stageDuration (F.seq.ρ (S.index n))
      (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (i n)) + meshError n)
      atTop (𝓝 (F.τ + β * u)) := by simpa only [add_zero] using hvalue.add meshError_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
    (fun n => S.saturated n (i n)) (fun n => S.score_upper n (i n))

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws
