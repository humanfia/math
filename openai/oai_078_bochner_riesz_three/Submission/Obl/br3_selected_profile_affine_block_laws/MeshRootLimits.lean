/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshRootLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def rootLevel : ℝ :=
  rootSupremum ρ γ L (fiberMass M.p (fun ω => (M.source ω).1)) V A

theorem cap_rootBound (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    RootBound ρ γ L (fiberMass M.p (fun ω => (M.source ω).1)) V A M.level :=
  Submission.Lib.BR3CapRoot.rootBound_of_capMassBound hρ hρ1 _ V A
    ((Obs.sum_push M.p (fun ω => (M.source ω).1)).trans M.prob) M.cap

theorem rootLevel_le_level (hρ : 0 < ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L) : M.rootLevel ≤ M.level :=
  rootSupremum_le (fiberMass_nonneg M.p (fun ω => (M.source ω).1) M.nonneg) hL
    (M.cap_rootBound hρ hρ1)

end FiniteApertureMesh

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

/-- The selected cap benchmark and the ACTUAL current-law root supremum
coincide asymptotically, by the retained terminal saturation. -/
theorem root_gap_tendsto (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 ≤ m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    Tendsto (fun l => (S.mesh l).level - (S.mesh l).rootLevel) atTop (𝓝 0) := by
  let i := fun l => Fin.last (dyadicMenuSize l)
  let ρ := fun l => F.seq.ρ (S.index l)
  have ht (l : ℕ) : stageDuration (ρ l) (roundedClockStages (ρ l) (dyadicMenuTime l) (i l)) = 1 := by
    simp only [i, roundedClockStages, ite_true, stageDuration]
  have hscore : Tendsto (fun l => ((S.mesh l).observation (i l)).score γ) atTop (𝓝 (F.τ + β)) := by
    have hh := S.score_tendsto i (by
      simp only [i, dyadicMenuTime_last]
      exact tendsto_const_nhds)
    simpa only [mul_one] using hh
  have hdef : Tendsto (fun l => (S.mesh l).level + β - ((S.mesh l).observation (i l)).score γ)
      atTop (𝓝 0) := by
    simpa only [sub_self] using (S.level_tendsto.add_const β).sub hscore
  have hρlim : Tendsto ρ atTop (𝓝 0) := F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_root
    hγ hγ1 (K := 1 + m) (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ 1 + m)
    (show 0 < ε / 2 by positivity) Hbase
  have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hsat := hdef.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [hprec, hsat] with l hpl hsl
  let M := S.mesh l
  let G := (M.observation (i l)).obs.toAperture M.nonneg M.prob
  have hρ := F.seq.precision_pos (S.index l)
  have hρ1 := F.seq.precision_lt_one (S.index l)
  have hL : 0 ≤ 1 + F.seq.a (S.index l) := by linarith only [F.seq.aspect_pos (S.index l)]
  have hupper := M.rootLevel_le_level hρ hρ1 hL
  have hnormroot : RootBound (ρ l) γ (1 + F.seq.a (S.index l)) G.μ G.V G.A₀ M.rootLevel :=
    rootBound_rootSupremum (M.cap_rootBound hρ hρ1)
  have hh := Hρ (ρ l) hρ hpl
    (stageDuration (ρ l) (roundedClockStages (ρ l) (dyadicMenuTime l) (i l)))
    (1 + F.seq.a (S.index l)) (by rw [ht])
    (by rw [ht]; linarith only [F.seq.aspect_pos (S.index l)])
    (by linarith only [F.seq.aspect_le (S.index l)]) G M.rootLevel hnormroot
  have hGscore : G.score γ = (M.observation (i l)).score γ :=
    (M.observation (i l)).obs.toAperture_score M.nonneg M.prob γ
  rw [hGscore] at hh
  simp only [ht, mul_one] at hh
  change dist (M.level - M.rootLevel) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hupper)]
  change M.level + β - (M.observation (i l)).score γ < ε / 2 at hsl
  linarith only [hh, hsl]

theorem rootLevel_tendsto (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 ≤ m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    Tendsto (fun l => (S.mesh l).rootLevel) atTop (𝓝 F.τ) := by
  have hh := S.level_tendsto.sub (S.root_gap_tendsto hγ hγ1 hm Hbase)
  simpa only [sub_sub_cancel, sub_zero] using hh

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws

/- Adapted from this LOT tree, o080/x0559, commit d674eaf,
Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshRootLimits.lean.
Fixed-horizon root benchmark API; original variable-horizon API retained above. -/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def rootBenchmark (H : ℝ) : ℝ :=
  rootSupremum ρ γ H (fiberMass M.p (fun ω => (M.source ω).1)) V A

theorem particle_probability : (∑ i, fiberMass M.p (fun ω => (M.source ω).1) i) = 1 := by
  rw [conditional_cell_mass_sum, M.prob]

theorem cap_root_bound (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    RootBound ρ γ L (fiberMass M.p (fun ω => (M.source ω).1)) V A M.level :=
  Submission.Lib.BR3CapRoot.rootBound_of_capMassBound hρ hρ1 _ _ _ M.particle_probability M.cap

theorem extended_root_bound (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H : ℝ} (hL : 0 ≤ L) (hLH : L ≤ H) :
    RootBound ρ γ H (fiberMass M.p (fun ω => (M.source ω).1)) V A (M.level + 2 * (H - L)) :=
  rootBound_extend_horizon hρ hρ1.le hγ hγ1 hL hLH M.particle_probability (M.cap_root_bound hρ hρ1)

theorem rootBenchmark_le_extended_level (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {H : ℝ} (hL : 0 ≤ L) (hLH : L ≤ H) : M.rootBenchmark H ≤ M.level + 2 * (H - L) :=
  rootSupremum_le (fun i => fiberMass_nonneg M.p _ M.nonneg i) (hL.trans hLH)
    (M.extended_root_bound hρ hρ1 hγ hγ1 hL hLH)

end FiniteApertureMesh

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

/-- The ACTUAL root supremum of each selected mesh law, at the fixed
limiting horizon, converges to the original critical cap level. The
universal root estimate and terminal saturation supply the lower bound. -/
theorem rootBenchmark_tendsto (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    Tendsto (fun n => (S.mesh n).rootBenchmark (1 + m)) atTop (𝓝 F.τ) := by
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  have hhor (n : ℕ) : 1 + F.seq.a (S.index n) ≤ 1 + m := by
    linarith only [F.seq.aspect_le (S.index n)]
  have hhor0 (n : ℕ) : 0 ≤ 1 + F.seq.a (S.index n) := by
    linarith only [F.seq.aspect_pos (S.index n)]
  have hupper (n : ℕ) : (S.mesh n).rootBenchmark (1 + m) ≤
      (S.mesh n).level + 2 * (m - F.seq.a (S.index n)) := by
    have hh := (S.mesh n).rootBenchmark_le_extended_level (F.seq.precision_pos _) (F.seq.precision_lt_one _)
      hγ.le hγ1.le (hhor0 n) (hhor n)
    linarith only [hh]
  have hupperlim : Tendsto (fun n => (S.mesh n).level + 2 * (m - F.seq.a (S.index n)))
      atTop (𝓝 F.τ) := by
    simpa only [Function.comp_def, sub_self, mul_zero, add_zero] using S.level_tendsto.add
      (((tendsto_const_nhds (x := m)).sub (F.seq.aspect_tendsto.comp S.index_strict.tendsto_atTop)).const_mul 2)
  let terminal := fun n => Fin.last (dyadicMenuSize n)
  have hscore : Tendsto (fun n => ((S.mesh n).observation (terminal n)).score γ)
      atTop (𝓝 (F.τ + β)) := by
    have ht : Tendsto (fun n => dyadicMenuTime n (terminal n)) atTop (𝓝 1) := by
      simpa only [terminal, dyadicMenuTime_last] using (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [mul_one] using S.score_tendsto terminal ht
  have hρlim := F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop
  apply tendsto_order.2
  constructor
  · intro z hz
    let κ := (F.τ - z) / 4
    have hκ : 0 < κ := by dsimp only [κ]; linarith only [hz]
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_root hγ hγ1 zero_lt_one
      (show (1 : ℝ) ≤ 1 + m by linarith only [hm]) hκ Hbase
    have hprecision := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
    have hnear := hscore.eventually (lt_mem_nhds (show z + β + κ < F.τ + β by dsimp only [κ]; linarith only [hz]))
    filter_upwards [hprecision, hnear] with n hnρ hns
    have ht : stageDuration (F.seq.ρ (S.index n))
        (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (terminal n)) = 1 := by
      simp only [terminal, roundedClockStages, ite_true, stageDuration]
    let O := (S.mesh n).observation (terminal n)
    let G := O.obs.toAperture (S.mesh n).nonneg (S.mesh n).prob
    have Hext := (S.mesh n).extended_root_bound (F.seq.precision_pos _) (F.seq.precision_lt_one _)
      hγ.le hγ1.le (hhor0 n) (hhor n)
    have Hroot := rootBound_mono_horizon (hhor n) (rootBound_rootSupremum Hext)
    have hh := Hρ (F.seq.ρ (S.index n)) (F.seq.precision_pos _) hnρ _ _
      (by rw [ht]) (by rw [ht]; linarith only [F.seq.aspect_pos (S.index n)]) (hhor n)
      G ((S.mesh n).rootBenchmark (1 + m)) Hroot
    have hs := (O.obs.toAperture_score (S.mesh n).nonneg (S.mesh n).prob γ).symm.le.trans hh
    change O.score γ ≤ (S.mesh n).rootBenchmark (1 + m) + β * _ + κ at hs
    have hs' : O.score γ ≤ (S.mesh n).rootBenchmark (1 + m) + β + κ := by
      calc
        _ ≤ _ := hs
        _ = _ := by rw [ht, mul_one]
    change z + β + κ < O.score γ at hns
    linarith only [hns, hs']
  · intro z hz
    filter_upwards [hupperlim.eventually (gt_mem_nhds hz)] with n hn
    exact (hupper n).trans_lt hn

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws
