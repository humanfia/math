/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SelfPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelfCoherence
import Submission.Obl.br3_selected_profile_affine_block_laws.AngularTimeGrowth

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3PacketCut (conditionalCopyLaw_eq)
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {γ ρ t L b a : ℝ}

theorem timeRefinedTable_push (F : ApertureTable γ ρ t L b a) :
    Obs.push (Function.uncurry F.p) (fun ω => ((ω.1, apertureTimeCode F ω.2), ω.2)) =
      Function.uncurry (timeRefinedTable F.p (apertureTimeCode F)) := by
  classical
  ext ⟨⟨i, c⟩, j⟩
  unfold Obs.push Submission.Lib.BR3Transport.fiberMass
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_eq_single i]
  · simp only [true_and]
    rw [sum_eq_single j]
    · simp only [and_true, timeRefinedTable, Function.uncurry_apply_pair]
    · intro j' _ hj'
      simp only [hj', and_false, ite_false]
    · simp
  · intro i' _ hi'
    simp only [hi', false_and, ite_false, sum_const_zero]
  · simp

theorem timeRefinedTable_probability (F : ApertureTable γ ρ t L b a) :
    (∑ i, ∑ j, timeRefinedTable F.p (apertureTimeCode F) i j) = 1 := by
  calc
    _ = ∑ q, Function.uncurry (timeRefinedTable F.p (apertureTimeCode F)) q :=
      (Fintype.sum_prod_type _).symm
    _ = 1 := by
      rw [← timeRefinedTable_push, Obs.sum_push, Fintype.sum_prod_type]
      exact F.prob

/-- Conditioning on the refined base is EXACTLY conditioning on the
original particle and original actual time, including repeated fibers. -/
theorem timeRefinedTable_angular_entropy (F : ApertureTable γ ρ t L b a) (d : ℝ) :
    Obs.condEnt (Function.uncurry (timeRefinedTable F.p (apertureTimeCode F)))
      (fun q => gridIndex (16 * ρ ^ d) (F.r q.2)) Prod.fst = apertureAngleGivenTime F d := by
  classical
  rw [← timeRefinedTable_push, Obs.condEnt_push]
  unfold apertureAngleGivenTime
  apply Obs.condEnt_congr
  · intro ω ω'
    rfl
  · intro ω ω'
    simp only [Prod.mk.injEq, apertureTimeCode_eq_iff]

/-- Terminal angular prediction below the limiting aspect, constructed
from the original saturated apertures and their actual same-time replicas. -/
theorem self_aperture_subaspect_prediction {γ β K τ e₀ d₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hd₀ : d₀ < e₀)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ T Hor B A D : ℕ → ℝ) (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hasp : Tendsto (fun l => A l - B l) atTop (𝓝 e₀))
    (hdepth : Tendsto D atTop (𝓝 d₀)) (hD : ∀ l, 0 ≤ D l ∧ D l ≤ K)
    (hell : ∀ l, 1 ≤ Real.log (1 / ρ l))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (htime : ∀ l, τ ≤ T l)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    Tendsto (fun l => apertureAngleGivenTime (F l) (D l) / Real.log (1 / ρ l)) atTop (𝓝 0) := by
  have hnear := self_replica_near_tendsto_one hγ hγ1 hτ hτK hd₀ Hbase
    ρ T Hor B A D F hρ hρ1 hρlim hasp hdepth hshape htime hnorm hdef
  have hcopies : Tendsto (fun l => ∑ i, ∑ j, ∑ k,
      if |((F l).r j * star ((F l).r k)).im| ≤ (ρ l) ^ D l then
        timeRefinedTable (F l).p (apertureTimeCode (F l)) i j *
          timeRefinedTable (F l).p (apertureTimeCode (F l)) i k /
            (∑ q, timeRefinedTable (F l).p (apertureTimeCode (F l)) i q) else 0)
      atTop (𝓝 1) := by
    simpa only [selfReplicaLaw, sharedTimeReplicaLaw, Fintype.sum_prod_type, conditionalCopyLaw_eq] using hnear
  have hh := normal_prefix_entropy_tendsto_zero_of_copies (fun l => (F l).m)
    (fun l => timeRefinedTable (F l).p (apertureTimeCode (F l)))
    (fun l => timeRefinedTable_nonneg (F l).p (apertureTimeCode (F l)) (F l).nonneg)
    (fun l => timeRefinedTable_probability (F l)) (fun l => (F l).r) (fun l j => ((F l).time j).2)
    ρ D hρ hρ1 hρlim (fun l => (hD l).1) (fun l => (hD l).2) hell hcopies
  simpa only [timeRefinedTable_angular_entropy] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
