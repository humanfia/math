/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshApertureObstacle.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshApertureObstacle.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalObstacle
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureDepthProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

namespace PhysicalProfile

theorem physicalAperturePoint_mem_domain {m b a v : ℝ} (hv : 0 ≤ v) (hdepth : a - b ≤ m * v) :
    physicalAperturePoint b a v ∈ matchedProfileDomain m := by
  change 0 ≤ v ∧ (b + v) - b ≤ v ∧ a - b ≤ m * v ∧
    (a + v) - a ≤ v ∧ (a + v) - (b + v) ≤ m * v
  exact ⟨hv, by linarith, hdepth, by linarith, by linarith⟩

theorem physicalAperturePoint_continuous (v : ℝ) :
    Continuous (fun q : ℝ × ℝ => physicalAperturePoint q.1 q.2 v) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst
  · exact continuous_fst.add continuous_const
  · exact continuous_snd
  · exact continuous_snd.add continuous_const
  · exact continuous_const

end PhysicalProfile

namespace MeshPhysicalProfileLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : MeshPhysicalProfileLimits R)

/-- The obstacle is derived for the actual mesh physical profile and the
SAME time profile. No canonical aperture or upper-bound hypothesis remains. -/
theorem aperture_obstacle_strict (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) {b a v : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hdepth : a - b ≤ m * v)
    (hv : 0 < v) (hstrict : a + v < 1 + m) :
    apertureWeight γ b a + 2 * R.time v - β * v ≤
      P.profile (PhysicalProfile.physicalAperturePoint b a v) + F.τ := by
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
    (PhysicalProfile.physicalAperturePoint_mem_domain hv.le hdepth)
  have htime := (R.time_tendsto.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ v)).comp
    P.index_strict.tendsto_atTop
  have hroot := (S.rootBenchmark_tendsto hγ hγ1 Hbase).comp hidx
  have herror : Tendsto (fun n => 3 * Real.log 16 / Real.log (1 / ρ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto
      (fun n => F.seq.precision_pos _) hρlim)
  have hleft : Tendsto (fun n => apertureWeight γ b a +
      2 * (S.mesh (idx n)).timeProfile v - β * t n) atTop
      (𝓝 (apertureWeight γ b a + 2 * R.time v - β * v)) :=
    ((htime.const_mul 2).const_add (apertureWeight γ b a)).sub (hclock.const_mul β)
  apply le_of_forall_pos_le_add
  intro κ hκ
  have hright : Tendsto (fun n => (S.mesh (idx n)).physicalDepthProfile m
      (PhysicalProfile.physicalAperturePoint b a v) + (S.mesh (idx n)).rootBenchmark (1 + m) + κ +
      3 * Real.log 16 / Real.log (1 / ρ n)) atTop
      (𝓝 (P.profile (PhysicalProfile.physicalAperturePoint b a v) + F.τ + κ)) := by
    simpa only [add_zero, Function.comp_def] using ((hprofile.add hroot).add_const κ).add herror
  apply le_of_tendsto_of_tendsto hleft hright
  have hτK : v / 2 ≤ 1 + m := by linarith only [hstrict, hb.trans hba, hv]
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture_rootSupremum hγ hγ1
    (div_pos hv (by norm_num : (0 : ℝ) < 2)) hτK hκ Hbase
  have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have htop := (hclock.const_add a).eventually (gt_mem_nhds hstrict)
  have hbottom := hclock.eventually (lt_mem_nhds (show v / 2 < v by linarith only [hv]))
  filter_upwards [hprec, htop, hbottom] with n hnρ hntop hnbot
  have htH : t n ≤ 1 + m := by linarith only [hntop, hb.trans hba]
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
  exact PhysicalProfile.physicalApertureProfile_finite_obstacle
    (F.seq.precision_pos _) (F.seq.precision_lt_one _) hb hba hv.le hntop.le
    (S.mesh (idx n)).p (fun ω => ((S.mesh (idx n)).source ω).1)
    (F.seq.data (S.index (idx n))).V (F.seq.data (S.index (idx n))).A₀
    (fun ω => (F.seq.data (S.index (idx n))).c ((S.mesh (idx n)).source ω).2)
    (S.mesh (idx n)).originalSlope (S.mesh (idx n)).nonneg (S.mesh (idx n)).prob
    (F.seq.data (S.index (idx n))).norm
    (fun ω => ((F.seq.data (S.index (idx n))).time ((S.mesh (idx n)).source ω).2).1)
    (S.mesh (idx n)).originalSlope_abs Hupper

/-- The full aperture obstacle includes the upper spatial boundary,
while keeping the original matched label clock and time profile. -/
theorem aperture_obstacle (hγ : 0 < γ) (hγ1 : γ < 1)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) {b a v : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hdepth : a - b ≤ m * v)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hbound : a + v ≤ 1 + m) :
    apertureWeight γ b a + 2 * R.time v - β * v ≤
      P.profile (PhysicalProfile.physicalAperturePoint b a v) + F.τ := by
  by_cases hstrict : a + v < 1 + m
  · exact P.aperture_obstacle_strict hγ hγ1 Hbase hb hba hdepth hv.1 hstrict
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  have ha0 : 0 < a := by linarith only [le_of_not_gt hstrict, hv.2, hm]
  let s := fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)
  have hs0 (n : ℕ) : 0 ≤ s n := div_nonneg (Nat.cast_nonneg n) (by positivity)
  have hs1 (n : ℕ) : s n < 1 := (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith)
  have hsid (n : ℕ) : s n = 1 - 1 / ((n : ℝ) + 1) := by
    dsimp only [s]
    field_simp
    ring
  have hs : Tendsto s atTop (𝓝 (1 : ℝ)) := by
    simpa only [← hsid, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hblim : Tendsto (fun n => s n * b) atTop (𝓝 b) := by simpa only [one_mul] using hs.mul_const b
  have halim : Tendsto (fun n => s n * a) atTop (𝓝 a) := by simpa only [one_mul] using hs.mul_const a
  have hleft : Tendsto (fun n => apertureWeight γ (s n * b) (s n * a) + 2 * R.time v - β * v)
      atTop (𝓝 (apertureWeight γ b a + 2 * R.time v - β * v)) := by
    simpa only [apertureWeight] using
      (((hblim.const_mul (1 + γ)).add (halim.const_mul (1 - γ))).add_const (2 * R.time v)).sub_const (β * v)
  have hpoint := ((PhysicalProfile.physicalAperturePoint_continuous v).tendsto (b, a)).comp
    (hblim.prodMk_nhds halim)
  have hright := ((P.profile_lipschitz.continuous.tendsto
    (PhysicalProfile.physicalAperturePoint b a v)).comp hpoint).add_const F.τ
  apply le_of_tendsto_of_tendsto hleft hright
  apply Eventually.of_forall
  intro n
  apply P.aperture_obstacle_strict hγ hγ1 Hbase (mul_nonneg (hs0 n) hb)
    (mul_le_mul_of_nonneg_left hba (hs0 n)) ?_ hv.1 ?_
  · have hh := mul_le_of_le_one_left (sub_nonneg.mpr hba) (hs1 n).le
    nlinarith only [hh, hdepth]
  · have hh := mul_lt_of_lt_one_left ha0 (hs1 n)
    linarith only [hh, hbound]

end MeshPhysicalProfileLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
