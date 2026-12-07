/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicChainMinimality.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicCrossTimeLimit
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshAngularResidual
import Submission.Obl.br3_selected_profile_affine_block_laws.AngleChains
import Submission.Obl.br3_selected_profile_affine_block_laws.ChainRigidity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

noncomputable def coherenceVariationConstant (γ : ℝ) : ℝ := 100 / γ + 100

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

set_option maxHeartbeats 500000 in
/-- The actual saturated finite meshes discharge the inner finite-chain
premise. Each chain is fixed before taking its precision limit. -/
theorem chain_minimality (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ChainAspectLowerBound dyadicTimeDomain P.b P.a m (coherenceVariationConstant γ) := by
  classical
  intro k hk q hq hqD d hd hmargin
  have hex (j : Fin (k + 1)) : ∃ Q : DyadicTimeIndex, dyadicIndexTime Q = q j := hqD j
  choose Q hQ using hex
  have hbq (j : Fin (k + 1)) : P.b (q j) = R.shape.b (Q j) := by rw [← hQ j, P.b_dyadic]
  have haq (j : Fin (k + 1)) : P.a (q j) = R.shape.a (Q j) := by rw [← hQ j, P.a_dyadic]
  have hqmem (j : Fin (k + 1)) : q j ∈ Ioc (0 : ℝ) 1 := by
    rw [← hQ j]
    exact dyadicIndexTime_mem (Q j)
  have hC : 0 ≤ coherenceVariationConstant γ := by unfold coherenceVariationConstant; positivity
  have hγC : 6 ≤ 2 * γ * coherenceVariationConstant γ := by
    have heq : 2 * γ * coherenceVariationConstant γ = 200 + 200 * γ := by
      unfold coherenceVariationConstant
      field_simp <;> ring
    rw [heq]
    linarith only [hγ]
  let cost := fun j : Fin k =>
    6 * (|P.b (q j.castSucc) - P.b (q j.succ)| + |P.a (q j.castSucc) - P.a (q j.succ)|) +
      2 * (q j.succ - q j.castSucc)
  have hcost (j : Fin k) : cost j ≤ 6 * shapeVariation P.b P.a (q j.castSucc) (q j.succ) := by
    dsimp only [cost, shapeVariation]
    rw [abs_sub_comm (P.b (q j.castSucc)) (P.b (q j.succ)),
      abs_sub_comm (P.a (q j.castSucc)) (P.a (q j.succ))]
    nlinarith only [le_abs_self (q j.succ - q j.castSucc), abs_nonneg (q j.succ - q j.castSucc)]
  have hbasegap (j : Fin k) : cost j < 2 * γ * (P.a (q j.castSucc) - P.b (q j.castSucc) - d) := by
    have hv : 0 ≤ shapeVariation P.b P.a (q j.castSucc) (q j.succ) := by unfold shapeVariation; positivity
    have h₁ := mul_le_mul_of_nonneg_right hγC hv
    have h₂ := mul_lt_mul_of_pos_left ((hmargin j).trans_le (min_le_left _ _))
      (show 0 < 2 * γ by positivity)
    nlinarith only [hcost j, h₁, h₂]
  have hslack : ∀ᶠ ν : ℝ in 𝓝 0, ∀ j : Fin k,
      cost j < 2 * γ * (P.a (q j.castSucc) - P.b (q j.castSucc) - (d + ν)) := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun ν : ℝ => 2 * γ * (P.a (q j.castSucc) - P.b (q j.castSucc) - (d + ν))) := by
      fun_prop
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa only [add_zero] using hbasegap j))
  obtain ⟨ε, hε, hεbound⟩ := Metric.eventually_nhds_iff.mp hslack
  let ν := ε / 2
  have hν : 0 < ν := half_pos hε
  have hpairgap (j : Fin k) : cost j <
      2 * γ * (P.a (q j.castSucc) - P.b (q j.castSucc) - (d + ν)) := by
    apply hεbound _ j
    rw [Real.dist_eq, sub_zero, abs_of_pos hν]
    dsimp [ν]
    linarith only [hε]
  have hpairs (j : Fin k) :
      Tendsto (fun l => ∑ ω : (S.mesh (R.shape.index l)).Ω,
        if (F.seq.ρ (S.index (R.shape.index l))) ^ (d + ν) ≤
          |(((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q j.succ) (R.shape.index l))).obs.r
              (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q j.succ) (R.shape.index l))).obs.label ω) *
            star (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q j.castSucc) (R.shape.index l))).obs.r
              (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q j.castSucc) (R.shape.index l))).obs.label ω))).im|
        then (S.mesh (R.shape.index l)).p ω else 0) atTop (𝓝 0) := by
    apply R.cross_time_angle_event_tendsto_zero hγ hγ1 hβ hm Hbase
    · rw [hQ, hQ]
      exact hq Fin.castSucc_lt_succ
    · linarith only [hd, hν]
    · simpa only [hQ, ← hbq, ← haq, cost] using hpairgap j
  let node : ℕ → Fin (k + 1) := fun v => ⟨min v k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnode0 : node 0 = 0 := by apply Fin.ext; simp [node]
  have hnodek : node k = Fin.last k := by apply Fin.ext; simp [node]
  have hnodej (j : Fin k) : node j.val = j.castSucc := by
    apply Fin.ext
    simp only [node, Fin.val_mk, Fin.val_castSucc, min_eq_left (Nat.le_of_lt j.isLt)]
  have hnodej' (j : Fin k) : node (j.val + 1) = j.succ := by
    apply Fin.ext
    simp only [node, Fin.val_mk, Fin.val_succ, min_eq_left (Nat.succ_le_of_lt j.isLt)]
  let frameAt := fun l (v : Fin (k + 1)) (ω : (S.mesh (R.shape.index l)).Ω) =>
    ((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q v) (R.shape.index l))).obs.r
      (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q v) (R.shape.index l))).obs.label ω)
  let frames := fun l v => frameAt l (node v)
  have hpairsNat (v : ℕ) (hv : v ∈ range k) :
      Tendsto (fun l => ∑ ω : (S.mesh (R.shape.index l)).Ω,
        if (F.seq.ρ (S.index (R.shape.index l))) ^ (d + ν) ≤
          |(frames l (v + 1) ω * star (frames l v ω)).im|
        then (S.mesh (R.shape.index l)).p ω else 0) atTop (𝓝 0) := by
    let j : Fin k := ⟨v, mem_range.mp hv⟩
    have hj : node v = j.castSucc := hnodej j
    have hj' : node (v + 1) = j.succ := hnodej' j
    dsimp only [frames]
    simpa only [hj, hj'] using! hpairs j
  have hρlim := (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hbad := finite_chain_angle_event_tendsto_zero (Ω := fun l => (S.mesh (R.shape.index l)).Ω) k
    (fun l => F.seq.ρ (S.index (R.shape.index l))) (fun l => F.seq.precision_pos _) hρlim hν
    (fun l => (S.mesh (R.shape.index l)).p) (fun l => (S.mesh (R.shape.index l)).nonneg) frames
    (fun l ω _ v _ =>
      (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q (node v)) (R.shape.index l))).obs.shape _).2.2.2.2)
    hpairsNat
  have hqt : dyadicIndexTime (Q 0) < dyadicIndexTime (Q (Fin.last k)) := by
    rw [hQ, hQ]
    apply hq
    change 0 < k
    exact hk
  have hordered := R.shape.index_strict.tendsto_atTop.eventually (S.eventually_dyadic_stages_lt hqt)
  have hlast : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_mk, Fin.val_last]
    omega
  have hdt : d < R.shape.a (Q (Fin.last k)) - R.shape.b (Q (Fin.last k)) := by
    have hlastmargin := (hmargin (⟨k - 1, by omega⟩ : Fin k)).trans_le (min_le_right _ _)
    rw [hlast] at hlastmargin
    have hv : 0 ≤ coherenceVariationConstant γ *
        shapeVariation P.b P.a (q ((⟨k - 1, by omega⟩ : Fin k).castSucc)) (q (Fin.last k)) := by
      unfold shapeVariation
      positivity
    rw [← haq, ← hbq]
    linarith only [hlastmargin, hv]
  have hdK : d ≤ 1 + m := by
    have hb := P.bounds (q (Fin.last k)) (hqmem (Fin.last k))
    have he := hdt
    rw [← haq, ← hbq] at he
    nlinarith only [hb.1, hb.2.2, (hqmem (Fin.last k)).1, he]
  have hbaddiv : Tendsto (fun l => ∑ ω : (S.mesh (R.shape.index l)).Ω,
      if (F.seq.ρ (S.index (R.shape.index l))) ^ d ≤
        |(((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q (Fin.last k)) (R.shape.index l))).obs.r
            (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q (Fin.last k)) (R.shape.index l))).obs.label ω) /
          ((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q 0) (R.shape.index l))).obs.r
            (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q 0) (R.shape.index l))).obs.label ω)).im|
      then (S.mesh (R.shape.index l)).p ω else 0) atTop (𝓝 0) := by
    have hh := hbad
    dsimp only [frames] at hh
    simp only [hnode0, hnodek] at hh
    dsimp only [frameAt] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro l
    apply sum_congr rfl
    intro ω _
    rw [Submission.Obl.br3_near_extremizer_coarse_angle_selection.unit_div_eq
      (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex (Q 0) (R.shape.index l))).obs.shape _).2.2.2.2]
  have hangle := S.angularPredictionEntropy_tendsto_zero R.shape.index R.shape.index_strict.tendsto_atTop
    (fun l => dyadicObservationIndex (Q 0) (R.shape.index l))
    (fun l => dyadicObservationIndex (Q (Fin.last k)) (R.shape.index l))
    hordered (fun _ => d) (fun _ => hd) (fun _ => hdK) hbaddiv
  have hinner := R.residual_aspect_ge_of_angular_prediction hγ hγ1 Hbase Hbelow hqt hd hdt hangle
  simpa only [hQ, ← haq, ← hbq] using hinner

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
