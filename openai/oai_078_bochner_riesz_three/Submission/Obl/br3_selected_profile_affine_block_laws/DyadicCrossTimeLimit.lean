/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicCrossTimeLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCrossTimeLimit

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

/-- Cross-time agreement of the ORIGINAL recorded frames, with all
finite-law saturation and conditional-reference inputs discharged on the
same scalar subsequence. -/
theorem cross_time_angle_event_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    {q t : DyadicTimeIndex} (hqt : dyadicIndexTime q < dyadicIndexTime t) {E : ℝ} (hE : 0 ≤ E)
    (hgap : 6 * (|R.shape.b q - R.shape.b t| + |R.shape.a q - R.shape.a t|) +
      2 * (dyadicIndexTime t - dyadicIndexTime q) < 2 * γ * (R.shape.a q - R.shape.b q - E)) :
    Tendsto (fun l => ∑ ω : (S.mesh (R.shape.index l)).Ω,
      if (F.seq.ρ (S.index (R.shape.index l))) ^ E ≤
        |(((S.mesh (R.shape.index l)).observation (dyadicObservationIndex t (R.shape.index l))).obs.r
            (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex t (R.shape.index l))).obs.label ω) *
          star (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.r
            (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.label ω))).im|
      then (S.mesh (R.shape.index l)).p ω else 0) atTop (𝓝 0) := by
  let τ := dyadicIndexTime q / 2
  have hτ : 0 < τ := half_pos (dyadicIndexTime_mem q).1
  have hτK : τ ≤ 1 + m := by
    dsimp [τ]
    linarith only [(dyadicIndexTime_mem q).2, hm]
  let duration := fun l (u : DyadicTimeIndex) => stageDuration (F.seq.ρ (S.index (R.shape.index l)))
    (roundedClockStages (F.seq.ρ (S.index (R.shape.index l)))
      (dyadicMenuTime (R.shape.index l)) (dyadicObservationIndex u (R.shape.index l)))
  have hqtime : Tendsto (fun l => duration l q) atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have httime : Tendsto (fun l => duration l t) atTop (𝓝 (dyadicIndexTime t)) :=
    (S.duration_at_dyadic_tendsto t).comp R.shape.index_strict.tendsto_atTop
  have hlow := (hqtime.eventually (lt_mem_nhds (show τ < dyadicIndexTime q by
    dsimp [τ]; linarith only [(dyadicIndexTime_mem q).1]))).mono fun l hl => hl.le
  have hordered := R.shape.index_strict.tendsto_atTop.eventually (S.eventually_dyadic_stages_lt hqt)
  have htimeorder := ((httime.sub hqtime).eventually (lt_mem_nhds (sub_pos.mpr hqt))).mono
    (fun l hl => sub_nonneg.mp hl.le)
  obtain ⟨offset, hoffset⟩ := eventually_atTop.mp (hordered.and (hlow.and htimeorder))
  let shift := fun l : ℕ => l + offset
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h offset
  let idx := fun l => R.shape.index (shift l)
  have hidx : StrictMono idx := R.shape.index_strict.comp hshift
  let ρ := fun l => F.seq.ρ (S.index (idx l))
  let L := fun l => 1 + F.seq.a (S.index (idx l))
  let M := fun l => S.mesh (idx l)
  let i := fun l => dyadicObservationIndex q (idx l)
  let j := fun l => dyadicObservationIndex t (idx l)
  have htail (l : ℕ) := hoffset (shift l) (by dsimp [shift]; omega)
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp hidx.tendsto_atTop
  have hroot : Tendsto (fun l => (M l).rootLevel) atTop (𝓝 F.τ) :=
    (S.rootLevel_tendsto hγ hγ1 hm Hbase).comp hidx.tendsto_atTop
  have hqdur := hqtime.comp hshift.tendsto_atTop
  have htdur := httime.comp hshift.tendsto_atTop
  have hqscore := (S.score_at_dyadic_tendsto q).comp hidx.tendsto_atTop
  have htscore := (S.score_at_dyadic_tendsto t).comp hidx.tendsto_atTop
  have hleft : Tendsto (fun l => (M l).rootLevel + β * duration (shift l) q -
      ((M l).observation (i l)).score γ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using! (hroot.add (hqdur.const_mul β)).sub hqscore
  have hright : Tendsto (fun l => (M l).rootLevel + β * duration (shift l) t -
      ((M l).observation (j l)).score γ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using! (hroot.add (htdur.const_mul β)).sub htscore
  apply (tendsto_add_atTop_iff_nat offset).mp
  exact mesh_cross_time_angle_event_tendsto_zero hγ hγ1 hβ hτ hτK Hbase
    ρ L (fun l => (F.seq.data (S.index (idx l))).V) (fun l => (F.seq.data (S.index (idx l))).A₀)
    (fun l => (F.seq.data (S.index (idx l))).c)
    (fun l => Function.uncurry (F.seq.data (S.index (idx l))).p)
    (fun l => roundedClockStages (ρ l) (dyadicMenuTime (idx l))) M i j
    (fun l => (htail l).1)
    (fun l => F.seq.precision_pos (S.index (idx l)))
    (fun l => F.seq.precision_lt_one (S.index (idx l))) hρlim
    (fun l => ⟨(htail l).2.1, (htail l).2.2, by
      have hh := ((M l).time_range (j l)).2
      have ha := F.seq.aspect_pos (S.index (idx l))
      change stageDuration (ρ l) _ ≤ 1 + F.seq.a (S.index (idx l))
      linarith only [hh, ha], by linarith only [F.seq.aspect_le (S.index (idx l))]⟩)
    hqdur htdur ((R.shape.b_tendsto q).comp hshift.tendsto_atTop)
    ((R.shape.a_tendsto q).comp hshift.tendsto_atTop)
    ((R.shape.b_tendsto t).comp hshift.tendsto_atTop)
    ((R.shape.a_tendsto t).comp hshift.tendsto_atTop)
    hleft hright (S.density_cost_tendsto.comp hidx.tendsto_atTop) hE hgap

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
