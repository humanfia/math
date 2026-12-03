/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshPhysicalObstacle.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshPhysicalObstacle.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalProfileLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshRootLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileObstacleLimit

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

namespace PhysicalProfile

theorem matchedAperturePoint_mem_domain {m i v : ℝ} (hv : 0 ≤ v) :
    matchedAperturePoint m i v ∈ matchedProfileDomain m := by
  change 0 ≤ v ∧ (i + v) - i ≤ v ∧ (i + m * v) - i ≤ m * v ∧
    (i + (1 + m) * v) - (i + m * v) ≤ v ∧
    (i + (1 + m) * v) - (i + v) ≤ m * v
  exact ⟨hv, by linarith, by linarith, by nlinarith, by nlinarith⟩

theorem matchedAperturePoint_continuous (m : ℝ) :
    Continuous (fun q : ℝ × ℝ => matchedAperturePoint m q.1 q.2) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst
  · exact continuous_fst.add continuous_snd
  · exact continuous_fst.add (continuous_const.mul continuous_snd)
  · exact continuous_fst.add (continuous_const.mul continuous_snd)
  · exact continuous_snd

end PhysicalProfile

namespace MeshPhysicalProfileLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : MeshPhysicalProfileLimits R)

/-- The obstacle is derived for the actual mesh physical profile and the
SAME time profile. No canonical aperture or upper-bound hypothesis remains. -/
theorem obstacle_strict (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) {i v : ℝ}
    (hi : 0 ≤ i) (hv : 0 < v) (hstrict : i + m * v + v < 1 + m) :
    2 * i + (1 - γ) * m * v + 2 * R.time v - β * v ≤
      P.profile (PhysicalProfile.matchedAperturePoint m i v) + F.τ := by
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  let idx := fun n => R.shape.index (P.index n)
  have hidx : Tendsto idx atTop atTop := R.shape.index_strict.tendsto_atTop.comp P.index_strict.tendsto_atTop
  let ρ := fun n => F.seq.ρ (S.index (idx n))
  let t := fun n => PhysicalProfile.dyadicClockDepth (ρ n) (parameterDepthLevel (ρ n) v)
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp hidx
  have hclock : Tendsto t atTop (𝓝 v) := PhysicalProfile.dyadicClockDepth_parameter_tendsto
    (fun n => F.seq.precision_pos _) (fun n => F.seq.precision_lt_one _) hρlim hv.le
  have hprofile := P.profile_tendsto.tendsto_at
    (PhysicalProfile.matchedAperturePoint_mem_domain (m := m) (i := i) hv.le)
  have htime := (R.time_tendsto.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ v)).comp
    P.index_strict.tendsto_atTop
  have hroot := (S.rootBenchmark_tendsto hγ hγ1 Hbase).comp hidx
  have herror : Tendsto (fun n => 3 * Real.log 16 / Real.log (1 / ρ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto
      (fun n => F.seq.precision_pos _) hρlim)
  have hleft : Tendsto (fun n => 2 * i + (1 - γ) * m * v +
      2 * (S.mesh (idx n)).timeProfile v - β * t n) atTop
      (𝓝 (2 * i + (1 - γ) * m * v + 2 * R.time v - β * v)) :=
    ((htime.const_mul 2).const_add (2 * i + (1 - γ) * m * v)).sub (hclock.const_mul β)
  apply le_of_forall_pos_le_add
  intro κ hκ
  have hright : Tendsto (fun n => (S.mesh (idx n)).physicalDepthProfile m
      (PhysicalProfile.matchedAperturePoint m i v) + (S.mesh (idx n)).rootBenchmark (1 + m) + κ +
      3 * Real.log 16 / Real.log (1 / ρ n)) atTop
      (𝓝 (P.profile (PhysicalProfile.matchedAperturePoint m i v) + F.τ + κ)) := by
    simpa only [add_zero, Function.comp_def] using ((hprofile.add hroot).add_const κ).add herror
  apply le_of_tendsto_of_tendsto hleft hright
  have hτK : v / 2 ≤ 1 + m := by nlinarith only [hstrict, hi, mul_nonneg hm hv.le, hv]
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_rootSupremum hγ hγ1
    (div_pos hv (by norm_num : (0 : ℝ) < 2)) hτK hκ Hbase
  have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have htop := (hclock.const_add (i + m * v)).eventually (gt_mem_nhds hstrict)
  have hbottom := hclock.eventually (lt_mem_nhds (show v / 2 < v by linarith only [hv]))
  filter_upwards [hprec, htop, hbottom] with n hnρ hntop hnbot
  have htH : t n ≤ 1 + m := by nlinarith only [hntop, hi, mul_nonneg hm hv.le]
  have Hupper (G : ApertureData (ρ n) (t n) (1 + m)) :
      G.score γ ≤ rootSupremum (ρ n) γ (1 + m) G.μ G.V G.A₀ + β * t n + κ := by
    have hμ : ∀ j, 0 ≤ G.μ j := by
      intro j
      rw [G.row]
      exact sum_nonneg fun k _ => G.nonneg j k
    have hμ1 : ∑ j, G.μ j = 1 := by simp_rw [G.row]; exact G.prob
    have hr := rootBound_twice_horizon (L := 1 + m)
      (F.seq.precision_pos (S.index (idx n))) (F.seq.precision_lt_one (S.index (idx n)))
      hγ.le hγ1.le G.μ G.V G.A₀ hμ hμ1
    have hh := Hρ (ρ n) (F.seq.precision_pos _) hnρ (t n) (1 + m) hnbot.le htH le_rfl G ⟨_, hr⟩
    linarith only [hh]
  exact PhysicalProfile.matchedPhysicalProfile_finite_obstacle
    (F.seq.precision_pos _) (F.seq.precision_lt_one _) hm hi hv.le hntop.le
    (S.mesh (idx n)).p (fun ω => ((S.mesh (idx n)).source ω).1)
    (F.seq.data (S.index (idx n))).V (F.seq.data (S.index (idx n))).A₀
    (fun ω => (F.seq.data (S.index (idx n))).c ((S.mesh (idx n)).source ω).2)
    (S.mesh (idx n)).originalSlope (S.mesh (idx n)).nonneg (S.mesh (idx n)).prob
    (F.seq.data (S.index (idx n))).norm
    (fun ω => ((F.seq.data (S.index (idx n))).time ((S.mesh (idx n)).source ω).2).1)
    (S.mesh (idx n)).originalSlope_abs Hupper

/-- Continuity supplies the closed aperture side throughout the open
time slab, including the upper spatial boundary. -/
theorem obstacle (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) {i v : ℝ}
    (hi : 0 ≤ i) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hbound : i + m * v + v ≤ 1 + m) :
    2 * i + (1 - γ) * m * v + 2 * R.time v - β * v ≤
      P.profile (PhysicalProfile.matchedAperturePoint m i v) + F.τ := by
  by_cases hstrict : i + m * v + v < 1 + m
  · exact P.obstacle_strict hγ hγ1 Hbase hi hv.1 hstrict
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  have hi0 : 0 < i := by
    have hg : 0 < (1 + m) * (1 - v) := mul_pos (by linarith only [hm]) (sub_pos.mpr hv.2)
    have he := le_of_not_gt hstrict
    nlinarith only [hg, he]
  let ix := fun n : ℕ => i - i / ((n : ℝ) + 1)
  have hix0 (n : ℕ) : 0 ≤ ix n := by
    have hd : i / ((n : ℝ) + 1) ≤ i :=
      (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by
        nlinarith only [mul_nonneg hi (Nat.cast_nonneg (α := ℝ) n)])
    exact sub_nonneg.mpr hd
  have hixlt (n : ℕ) : ix n < i := by
    have hp : 0 < i / ((n : ℝ) + 1) := div_pos hi0 (by positivity)
    dsimp only [ix]
    linarith only [hp]
  have hdiv : Tendsto (fun n : ℕ => i / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := i)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hix : Tendsto ix atTop (𝓝 i) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := i)).sub hdiv
  have hpoint := ((PhysicalProfile.matchedAperturePoint_continuous m).tendsto (i, v)).comp
    (hix.prodMk_nhds (tendsto_const_nhds (x := v)))
  have hright := ((P.profile_lipschitz.continuous.tendsto
    (PhysicalProfile.matchedAperturePoint m i v)).comp hpoint).add_const F.τ
  have hleft := (((hix.const_mul 2).add_const ((1 - γ) * m * v)).add_const (2 * R.time v)).sub_const (β * v)
  apply le_of_tendsto_of_tendsto hleft hright
  exact Eventually.of_forall fun n => P.obstacle_strict hγ hγ1 Hbase (hix0 n) hv.1
    (by linarith only [hbound, hixlt n])

end MeshPhysicalProfileLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
