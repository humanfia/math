/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCrossTimeLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCrossReference
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCrossTimeScores

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

/-- Fixed separated-clock coherence for ACTUAL changing finite meshes.
Every clock, conditional-band reference and original score is constructed
inside; the remaining hypotheses are their scalar limits. -/
theorem mesh_cross_time_angle_event_tendsto_zero
    {I : ℕ → Type} [∀ l, Fintype (I l)] {n m : ℕ → ℕ}
    {γ β K τ E r₀ t₀ br₀ ar₀ bt₀ at₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hτ : 0 < τ) (hτK : τ ≤ K)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (ρ L : ℕ → ℝ) (V A : ∀ l, Fin (n l) → ℂ) (c : ∀ l, Fin (m l) → ℝ)
    (original : ∀ l, Fin (n l) × Fin (m l) → ℝ) (stages : ∀ l, I l → Option ℕ)
    (M : ∀ l, FiniteApertureMesh γ (ρ l) (L l) (V l) (A l) (c l) (original l) (stages l))
    (i j : ∀ l, I l) (horder : ∀ l, StageLT (stages l (i l)) (stages l (j l)))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hshape : ∀ l, τ ≤ stageDuration (ρ l) (stages l (i l)) ∧
      stageDuration (ρ l) (stages l (i l)) ≤ stageDuration (ρ l) (stages l (j l)) ∧
      stageDuration (ρ l) (stages l (j l)) ≤ L l ∧ L l ≤ K)
    (hr : Tendsto (fun l => stageDuration (ρ l) (stages l (i l))) atTop (𝓝 r₀))
    (ht : Tendsto (fun l => stageDuration (ρ l) (stages l (j l))) atTop (𝓝 t₀))
    (hbr : Tendsto (fun l => ((M l).observation (i l)).b) atTop (𝓝 br₀))
    (har : Tendsto (fun l => ((M l).observation (i l)).a) atTop (𝓝 ar₀))
    (hbt : Tendsto (fun l => ((M l).observation (j l)).b) atTop (𝓝 bt₀))
    (hat : Tendsto (fun l => ((M l).observation (j l)).a) atTop (𝓝 at₀))
    (hleft : Tendsto (fun l => (M l).rootLevel + β * stageDuration (ρ l) (stages l (i l)) -
      ((M l).observation (i l)).score γ) atTop (𝓝 0))
    (hright : Tendsto (fun l => (M l).rootLevel + β * stageDuration (ρ l) (stages l (j l)) -
      ((M l).observation (j l)).score γ) atTop (𝓝 0))
    (hdep : Tendsto (fun l => Real.log (M l).densityBound / Real.log (1 / ρ l)) atTop (𝓝 0))
    (hE : 0 ≤ E)
    (hgap : 6 * (|br₀ - bt₀| + |ar₀ - at₀|) + 2 * (t₀ - r₀) < 2 * γ * (ar₀ - br₀ - E)) :
    Tendsto (fun l => ∑ ω : (M l).Ω,
      if (ρ l) ^ E ≤ |(((M l).observation (j l)).obs.r (((M l).observation (j l)).obs.label ω) *
        star (((M l).observation (i l)).obs.r (((M l).observation (i l)).obs.label ω))).im|
      then (M l).p ω else 0) atTop (𝓝 0) := by
  let N := fun l => (stages l (i l)).getD 0
  have hi (l : ℕ) : stages l (i l) = some (N l) := by
    obtain ⟨v, hv⟩ := (horder l).left_is_some
    simp only [N, hv, Option.getD_some]
  have hpj (l : ℕ) : PrefixBelow (N l) (stages l (j l)) := by
    have hh := horder l
    rw [hi l] at hh
    exact hh.prefix
  let P := fun l => (M l).crossTimePair (hρ l) (hρ1 l) (i l) (j l) (N l) (hi l) (hpj l)
  have hd (l : ℕ) : dyadicTimeDepth (ρ l) (N l) = stageDuration (ρ l) (stages l (i l)) := by
    rw [hi l]
    rfl
  have hr' := hr.congr' (Eventually.of_forall fun l => (hd l).symm)
  let cost := 6 * (|br₀ - bt₀| + |ar₀ - at₀|) + 2 * (t₀ - r₀)
  have hrt : r₀ ≤ t₀ := le_of_tendsto_of_tendsto hr ht
    (Eventually.of_forall fun l => (hshape l).2.1)
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  have hdepth : E < ar₀ - br₀ := by nlinarith only [hgap, hcost, hγ]
  let ν := min ((ar₀ - br₀ - E) / 4)
    ((2 * γ * (ar₀ - br₀ - E) - cost) / (8 * (1 + 3 * γ)))
  have hν : 0 < ν := lt_min (by positivity)
    (div_pos (sub_pos.mpr hgap) (by positivity))
  have hν₁ : ν ≤ (ar₀ - br₀ - E) / 4 := min_le_left _ _
  have hν₂ : ν ≤ (2 * γ * (ar₀ - br₀ - E) - cost) / (8 * (1 + 3 * γ)) := min_le_right _ _
  have hwidth : E + ν + ν < ar₀ - br₀ := by linarith only [hν₁, hdepth]
  have hgain : cost + (1 + γ) * ν < 2 * γ * (ar₀ - br₀ - (E + ν)) := by
    have hh := (le_div_iff₀ (show 0 < 8 * (1 + 3 * γ) by positivity)).mp hν₂
    nlinarith only [hh, hgap]
  have hconversion := cross_time_conversionLoss_tendsto P hρ hρlim hr' ht hbr (har.sub hbr) hbt (hat.sub hbt)
  have hconv : Tendsto (fun l => (P l).conversionLoss) atTop (𝓝 cost) := by
    simpa only [show br₀ + (ar₀ - br₀) = ar₀ by ring,
      show bt₀ + (at₀ - bt₀) = at₀ by ring] using hconversion
  have hdeficit : Tendsto (fun l => (P l).leftDeficit γ β + (P l).rightDeficit γ β) atTop (𝓝 0) := by
    simpa only [P, FiniteApertureMesh.crossTimePair_leftDeficit,
      FiniteApertureMesh.crossTimePair_rightDeficit, add_zero] using hleft.add hright
  have hconverted := cross_time_converted_angle_mass_tendsto_zero hγ hγ1 hβ hτ hτK Hbase P hρ hρlim
    (fun l => by simpa only [hd l] using hshape l)
    (fun l => (M l).crossTimePair_fine_bounds (hρ l) (hρ1 l) (i l) (j l) (N l) (hi l) (hpj l))
    (show 0 ≤ E + ν by linarith) hν hwidth (har.sub hbr) hconv hgain hdeficit
    (fun l => Real.log (M l).densityBound)
    (fun l => (M l).crossTimePair_angleConditionalDependence (hρ l) (hρ1 l)
      (i l) (j l) (N l) (hi l) (hpj l) (horder l) (E + ν) ν) hdep
  have hfin := cross_time_original_angle_mass_tendsto_zero P hρ hρlim hν
    (har.sub hbr) (by linarith only [hwidth, hν]) hconverted
  apply hfin.congr'
  apply Eventually.of_forall
  intro l
  have hh := (Fintype.equivFin (M l).Ω).symm.sum_comp (fun ω : (M l).Ω =>
    if (ρ l) ^ E ≤ |(((M l).observation (j l)).obs.r (((M l).observation (j l)).obs.label ω) *
      star (((M l).observation (i l)).obs.r (((M l).observation (i l)).obs.label ω))).im|
    then (M l).p ω else 0)
  simpa only [P, CrossTimeAperturePair.originalSine, FiniteApertureMesh.crossTimePair, finiteRecodeLaw] using! hh

end Submission.Obl.br3_selected_profile_affine_block_laws
