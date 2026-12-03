/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AngularTimeGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicSaturation
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsDeficits

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {γ ρ t L b a d : ℝ}

noncomputable def apertureTimeEntropy (F : ApertureTable γ ρ t L b a) : ℝ :=
  Obs.condEnt (Function.uncurry F.p) (fun ω => F.c ω.2) Prod.fst

noncomputable def apertureCoarseTimeEntropy (F : ApertureTable γ ρ t L b a) (N : ℕ) : ℝ :=
  Obs.condEnt (Function.uncurry F.p) (fun ω => dyadicTimeCell N (F.c ω.2)) Prod.fst

noncomputable def apertureAngleGivenTime (F : ApertureTable γ ρ t L b a) (d : ℝ) : ℝ :=
  Obs.condEnt (Function.uncurry F.p) (fun ω => gridIndex (16 * ρ ^ d) (F.r ω.2))
    (fun ω => (ω.1, F.c ω.2))

/-- An orientation prefix can gain at most the information in the finer
time, plus the prediction error that remains at that time. -/
theorem anisoAngularEntropy_le_time_increment
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :
    anisoAngularEntropy F N d ≤ apertureTimeEntropy F - apertureCoarseTimeEntropy F N +
      apertureAngleGivenTime F d := by
  classical
  let p := Function.uncurry F.p
  let C := fun ω : Fin F.n × Fin F.m => F.c ω.2
  let Cr := fun ω : Fin F.n × Fin F.m => dyadicTimeCell N (F.c ω.2)
  let R := fun ω : Fin F.n × Fin F.m => gridIndex (16 * ρ ^ d) (F.r ω.2)
  have hp : ∀ ω, 0 ≤ p ω := fun ω => F.nonneg ω.1 ω.2
  have hh := conditional_time_localization_le p hp (fun ω => (ω.1, Cr ω)) R C
  have heq : Obs.condEnt p R (fun ω => ((ω.1, Cr ω), C ω)) =
      Obs.condEnt p R (fun ω => (ω.1, C ω)) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      rfl
    · intro ω ω'
      simp only [Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, congrArg (dyadicTimeCell N) h.2⟩, h.2⟩⟩
  rw [heq, obs_nested_conditional_increment p C Cr Prod.fst
    (fun _ _ h => congrArg (dyadicTimeCell N) h)] at hh
  change anisoAngularEntropy F N d ≤ apertureAngleGivenTime F d +
    (apertureTimeEntropy F - apertureCoarseTimeEntropy F N) at hh
  linarith only [hh]

/-- The improvement at aspect zero forces actual time-prefix growth,
up to the terminal normal-prediction error. -/
theorem uniform_time_growth_of_isotropic_improvement {γ β δ K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbetter : FiniteBound γ (β - δ) 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a : ℝ) (F : ApertureTable γ ρ t L b a) (N : ℕ),
      0 ≤ b → b ≤ a → a + t ≤ L → L ≤ K →
      τ ≤ dyadicTimeDepth ρ N → τ ≤ t - dyadicTimeDepth ρ N →
      (∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) →
      δ * (t - dyadicTimeDepth ρ N) ≤ F.level + β * t - F.score + 2 * κ +
        2 * ((apertureTimeEntropy F - apertureCoarseTimeEntropy F N) / Real.log (1 / ρ)) +
        2 * (apertureAngleGivenTime F (a - b) / Real.log (1 / ρ)) +
        (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_anisotropic_aspect_obstruction hγ hγ1 hτ hτK hκ Hbase Hbetter
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a F N hb hba hhat hLK hr hu hnorm
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := Hρ ρ hρ hsmall t L b a (a - b) F N hb (sub_nonneg.mpr hba) le_rfl hhat hLK hr hu
    (by simp) hnorm
  have hg := div_le_div_of_nonneg_right (anisoAngularEntropy_le_time_increment F N (a - b)) hell.le
  linear_combination (norm := ring_nf) hh + 2 * hg
  norm_num

/-- Terminal angular prediction turns the aspect-zero improvement into
a strictly positive slope bound for the limiting conditional time profile. -/
theorem time_increment_ge_of_prediction {γ β δ r u v K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hr : 0 < r) (hu : 0 < u)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbetter : FiniteBound γ (β - δ) 0)
    (ρ T Hor B A : ℕ → ℝ) (N : ℕ → ℕ)
    (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r))
    (hU : Tendsto (fun l => T l - dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 u))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0))
    (hangle : Tendsto (fun l => apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l))
      atTop (𝓝 0))
    (hinc : Tendsto (fun l => (apertureTimeEntropy (F l) - apertureCoarseTimeEntropy (F l) (N l)) /
      Real.log (1 / ρ l)) atTop (𝓝 v)) : δ * u / 2 ≤ v := by
  have hT : Tendsto T atTop (𝓝 (r + u)) := by
    convert hR.add hU using 1 <;> funext l <;> ring
  have hTK : r + u ≤ K := le_of_tendsto hT (Eventually.of_forall fun l => by
    linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2.1, (hshape l).2.2.2])
  let τ := min r u / 2
  have hτ : 0 < τ := div_pos (lt_min hr hu) (by norm_num)
  have hτr : τ < r := by dsimp [τ]; linarith [min_le_left r u]
  have hτu : τ < u := by dsimp [τ]; linarith [min_le_right r u]
  have hτK : τ ≤ K := by linarith
  have hrlow := (hR.eventually (lt_mem_nhds hτr)).mono fun l hl => hl.le
  have hulow := (hU.eventually (lt_mem_nhds hτu)).mono fun l hl => hl.le
  have hell := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hcover : Tendsto (fun l => (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ l))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hell
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have htwinc := htwo.mul hinc
  have htwangle : Tendsto (fun l => 2 * (apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l)))
      atTop (𝓝 0) := by simpa only [mul_zero] using htwo.mul hangle
  have hlhs : Tendsto (fun l => δ * (T l - dyadicTimeDepth (ρ l) (N l))) atTop (𝓝 (δ * u)) :=
    tendsto_const_nhds.mul hU
  have hmain : δ * u ≤ 2 * v := by
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_time_growth_of_isotropic_improvement
      hγ hγ1 hτ hτK (show 0 < η / 2 by positivity) Hbase Hbetter
    have hprec := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
    have hbound : ∀ᶠ l in atTop, δ * (T l - dyadicTimeDepth (ρ l) (N l)) ≤
        (F l).level + β * T l - (F l).score + 2 * (η / 2) +
          2 * ((apertureTimeEntropy (F l) - apertureCoarseTimeEntropy (F l) (N l)) / Real.log (1 / ρ l)) +
          2 * (apertureAngleGivenTime (F l) (A l - B l) / Real.log (1 / ρ l)) +
          (Real.log (515 ^ 4 : ℕ) + 8 * Real.log 16) / Real.log (1 / ρ l) := by
      filter_upwards [hprec, hrlow, hulow] with l hpl hrl hul
      exact Hρ (ρ l) (hρ l) hpl (T l) (Hor l) (B l) (A l) (F l) (N l)
        (hshape l).1 (hshape l).2.1 (hshape l).2.2.1 (hshape l).2.2.2 hrl hul (hnorm l)
    have hrhs := (((hdef.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * (η / 2)) atTop
      (𝓝 (2 * (η / 2))))).add htwinc).add htwangle).add hcover
    have hh := le_of_tendsto_of_tendsto hlhs hrhs hbound
    linarith only [hh]
  linarith only [hmain]

end Submission.Obl.br3_selected_profile_affine_block_laws
