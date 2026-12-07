/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/TerminalFrameCoherence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TerminalFrameCoherence.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedMeshPath
import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicTerminalChains
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteFrameChains

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

theorem matched_shape_cost_le {b : ℝ → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    {m r t : ℝ} (hm : 0 ≤ m) (hrt : r ≤ t) :
    6 * (|b r - b t| + |(b r + m * r) - (b t + m * t)|) + 2 * (t - r) ≤
      (12 * (K : ℝ) + 6 * m + 2) * (t - r) := by
  have hbi : |b r - b t| ≤ (K : ℝ) * (t - r) := by
    have hh := hb.dist_le_mul t r
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)] at hh
    simpa only [abs_sub_comm] using hh
  have hai : |(b r + m * r) - (b t + m * t)| ≤ ((K : ℝ) + m) * (t - r) := by
    have heq : (b r + m * r) - (b t + m * t) = (b r - b t) + m * (r - t) := by ring
    rw [heq]
    have hh := abs_add_le (b r - b t) (m * (r - t))
    rw [abs_mul, abs_of_nonneg hm, abs_sub_comm r t,
      abs_of_nonneg (sub_nonneg.mpr hrt)] at hh
    nlinarith only [hh, hbi]
  nlinarith only [hbi, hai]

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The ORIGINAL terminal frame agrees with every earlier fixed dyadic
frame at every strict sub-aspect depth. A fixed fine chain is selected
before taking the precision limit; no late law restriction is made. -/
theorem terminal_frame_angle_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) {d : ℝ}
    (hd : 0 ≤ d) (hdepth : d < m * dyadicIndexTime q) :
    Tendsto (fun l => ∑ ω : (S.mesh (R.shape.index l)).Ω,
      if (F.seq.ρ (S.index (R.shape.index l))) ^ d ≤
        |((S.mesh (R.shape.index l)).originalFrame ((S.mesh (R.shape.index l)).source ω).2 *
          star (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.r
            (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.label ω))).im|
      then (S.mesh (R.shape.index l)).p ω else 0) atTop (𝓝 0) := by
  classical
  let u := dyadicIndexTime q
  let ν := (m * u - d) / 2
  have hν : 0 < ν := half_pos (sub_pos.mpr hdepth)
  have hmargin : 0 < m * u - (d + ν) := by dsimp only [ν]; linarith only [hdepth]
  let C := 12 * (K : ℝ) + 6 * m + 2
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := 2 * γ * (m * u - (d + ν)) / C
  have hε : 0 < ε := div_pos (mul_pos (by positivity) hmargin) hC
  obtain ⟨k, hk, Q, hQmono, hQ0, hQlast, hstep⟩ := exists_dyadic_chain_to_terminal q hq hε
  have hblo (v : DyadicTimeIndex) : R.shape.b v = b (dyadicIndexTime v) := by
    rw [← P.b_dyadic]
    exact heq (dyadicIndexTime_mem v)
  have halo (v : DyadicTimeIndex) : R.shape.a v = b (dyadicIndexTime v) + m * dyadicIndexTime v := by
    have hh := hmatch _ (dyadicIndexTime_mem v)
    rw [P.a_dyadic, P.b_dyadic, hblo] at hh
    linarith only [hh]
  have hlow (j : Fin (k + 1)) : u ≤ dyadicIndexTime (Q j) := by
    have hh := hQmono.monotone (Fin.zero_le j)
    simpa only [hQ0] using hh
  have hgap (j : Fin k) :
      6 * (|R.shape.b (Q j.castSucc) - R.shape.b (Q j.succ)| +
        |R.shape.a (Q j.castSucc) - R.shape.a (Q j.succ)|) +
        2 * (dyadicIndexTime (Q j.succ) - dyadicIndexTime (Q j.castSucc)) <
      2 * γ * (R.shape.a (Q j.castSucc) - R.shape.b (Q j.castSucc) - (d + ν)) := by
    rw [hblo, hblo, halo, halo]
    have hbound := matched_shape_cost_le hb hm.le (hQmono (Fin.castSucc_lt_succ (i := j))).le
    have hsmall := mul_lt_mul_of_pos_left (hstep j) hC
    have hcancel : C * ε = 2 * γ * (m * u - (d + ν)) := by dsimp only [ε]; field_simp
    rw [hcancel] at hsmall
    have hinc := mul_le_mul_of_nonneg_left (hlow j.castSucc) hm.le
    have hscaled := mul_le_mul_of_nonneg_left hinc (show 0 ≤ 2 * γ by positivity)
    change _ ≤ C * _ at hbound
    nlinarith only [hbound, hsmall, hscaled]
  let M := fun l => S.mesh (R.shape.index l)
  let frame := fun l (j : Fin (k + 1)) (ω : (M l).Ω) =>
    ((M l).observation (dyadicObservationIndex (Q j) (R.shape.index l))).obs.r
      (((M l).observation (dyadicObservationIndex (Q j) (R.shape.index l))).obs.label ω)
  have hpairs (j : Fin k) : Tendsto (fun l => ∑ ω : (M l).Ω,
      if (F.seq.ρ (S.index (R.shape.index l))) ^ (d + ν) ≤
        |(frame l j.succ ω * star (frame l j.castSucc ω)).im|
      then (M l).p ω else 0) atTop (𝓝 0) :=
    R.cross_time_angle_event_tendsto_zero hγ hγ1 hβ hm.le Hbase
      (hQmono (Fin.castSucc_lt_succ (i := j))) (add_nonneg hd hν.le) (hgap j)
  have hbad := fin_chain_angle_event_tendsto_zero
    (fun l => F.seq.ρ (S.index (R.shape.index l))) (fun l => F.seq.precision_pos _)
    ((F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop)
    hν (fun l => (M l).p) (fun l => (M l).nonneg) frame
    (fun l ω _ j => (((M l).observation (dyadicObservationIndex (Q j) (R.shape.index l))).obs.shape _).2.2.2.2)
    hpairs
  have hend (l : ℕ) (ω : (M l).Ω) : frame l (Fin.last k) ω =
      (M l).originalFrame ((M l).source ω).2 := by
    dsimp only [frame]
    rw [hQlast, terminalDyadicIndex_observation]
    exact (M l).terminal_frame _ ω (by simp only [roundedClockStages, ite_true])
  have hfirst (l : ℕ) (ω : (M l).Ω) : frame l 0 ω =
      ((M l).observation (dyadicObservationIndex q (R.shape.index l))).obs.r
        (((M l).observation (dyadicObservationIndex q (R.shape.index l))).obs.label ω) := by
    dsimp only [frame]
    rw [hQ0]
  apply hbad.congr'
  apply Eventually.of_forall
  intro l
  apply sum_congr rfl
  intro ω _
  rw [hend, hfirst]

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
