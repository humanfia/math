/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AspectPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelfPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Prediction at every smaller angular depth, together with the actual
finite grid capacity, gives prediction at the full limiting aspect. -/
theorem self_aperture_aspect_prediction {γ β K τ e₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (he₀ : 0 < e₀)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ T Hor B A : ℕ → ℝ) (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hasp : Tendsto (fun l => A l - B l) atTop (𝓝 e₀))
    (hell : ∀ l, 1 ≤ Real.log (1 / ρ l))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (htime : ∀ l, τ ≤ T l)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    Tendsto (fun l => apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l))
      atTop (𝓝 0) := by
  classical
  have heK : e₀ ≤ K := le_of_tendsto hasp (Eventually.of_forall fun l => by
    linarith [(hshape l).1, (hshape l).2.2.1, (hshape l).2.2.2, htime l])
  have hlog : Tendsto (fun l => 2 * Real.log 7 / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min (e₀ / 2) (ε / 16)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηe : η ≤ e₀ / 2 := min_le_left _ _
  have hηε : η ≤ ε / 16 := min_le_right _ _
  let d := e₀ - η
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hde : d < e₀ := by dsimp [d]; linarith
  have hdK : d ≤ K := hde.le.trans heK
  have hcoarse := self_aperture_subaspect_prediction hγ hγ1 hτ hτK hde Hbase
    ρ T Hor B A (fun _ => d) F hρ hρ1 hρlim hasp tendsto_const_nhds
    (fun _ => ⟨hd, hdK⟩) hell hshape htime hnorm hdef
  have hc := hcoarse.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have hl := hlog.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  have hlow := hasp.eventually (lt_mem_nhds hde)
  have hhigh := hasp.eventually (gt_mem_nhds (show e₀ < e₀ + η by linarith))
  filter_upwards [hc, hl, hlow, hhigh] with l hcl hll hdl hel
  have hellp : 0 < Real.log (1 / ρ l) := lt_of_lt_of_le zero_lt_one (hell l)
  have hp : ∀ ω : Fin (F l).n × Fin (F l).m, 0 ≤ Function.uncurry (F l).p ω :=
    fun ω => (F l).nonneg ω.1 ω.2
  have hp1 : ∑ ω, Function.uncurry (F l).p ω = 1 := by
    rw [Fintype.sum_prod_type]
    exact (F l).prob
  have hcap := angular_prefix_condEnt_increment (Function.uncurry (F l).p) hp hp1
    (fun ω => ω.2) (F l).r (fun ω => (ω.1, (F l).c ω.2)) (hρ l) (hρ1 l).le hdl.le
  change apertureAngleGivenTime (F l) (A l - B l) ≤ apertureAngleGivenTime (F l) d +
    2 * (((A l - B l) - d) * Real.log (1 / ρ l) + Real.log 7) at hcap
  have hdiv := div_le_div_of_nonneg_right hcap hellp.le
  have hcost : 2 * (((A l - B l) - d) * Real.log (1 / ρ l) + Real.log 7) / Real.log (1 / ρ l) =
      2 * ((A l - B l) - d) + 2 * Real.log 7 / Real.log (1 / ρ l) := by
    field_simp
  rw [add_div, hcost] at hdiv
  have hnonneg : 0 ≤ apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l) := by
    exact div_nonneg (Obs.condEnt_nonneg hp _ _) hellp.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  dsimp only [d] at hdiv hcl
  linarith only [hdiv, hcl, hll, hel, hηε, hε]

/-- The finite initial segment is irrelevant: positive limiting duration
and precision tending to zero supply all uniform lower cutoffs. -/
theorem aperture_aspect_prediction_of_limits {γ β K t₀ e₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (ht₀ : 0 < t₀) (he₀ : 0 < e₀)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ T Hor B A : ℕ → ℝ) (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 t₀)) (hasp : Tendsto (fun l => A l - B l) atTop (𝓝 e₀))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    Tendsto (fun l => apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l))
      atTop (𝓝 0) := by
  have htK : t₀ ≤ K := le_of_tendsto hT (Eventually.of_forall fun l => by
    linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2.1, (hshape l).2.2.2])
  have htime := (hT.eventually (lt_mem_nhds (show t₀ / 2 < t₀ by linarith))).mono
    (fun l hl => hl.le)
  have hlog := (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim).eventually_ge_atTop 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.and htime)
  have hshift : StrictMono (fun l : ℕ => l + N) := fun _ _ h => Nat.add_lt_add_right h N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact self_aperture_aspect_prediction hγ hγ1 (by positivity : 0 < t₀ / 2)
    (by linarith : t₀ / 2 ≤ K) he₀ Hbase
    (fun l => ρ (l + N)) (fun l => T (l + N)) (fun l => Hor (l + N))
    (fun l => B (l + N)) (fun l => A (l + N)) (fun l => F (l + N))
    (fun l => hρ (l + N)) (fun l => hρ1 (l + N)) (hρlim.comp hshift.tendsto_atTop)
    (hasp.comp hshift.tendsto_atTop) (fun l => (hN (l + N) (by omega)).1)
    (fun l => hshape (l + N)) (fun l => (hN (l + N) (by omega)).2)
    (fun l => hnorm (l + N)) (hdef.comp hshift.tendsto_atTop)

end Submission.Obl.br3_selected_profile_affine_block_laws
