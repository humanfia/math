/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshInformation.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseStatistics
import Submission.Lib.BR3CapRoot.RootBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def spatialInformation (i : I) : ℝ :=
  Obs.mutInf M.p (fun ω => (M.source ω).1) (M.observation i).obs.label / Real.log (1 / ρ)

/-- The mesh score has its exact information decomposition on the actual
joint law, with the common selected shape and actual physical time. -/
theorem score_eq_information (i : I) :
    ((M.observation i).score γ) =
      apertureWeight γ (M.observation i).b (M.observation i).a -
        M.spatialInformation i + 2 * M.observationTimeEntropy i := by
  classical
  unfold FixedApertureObservation.score ApertureObservation.score observationScore
  simp_rw [(M.observation i).b_eq, (M.observation i).a_eq]
  rw [← sum_mul, M.prob, one_mul]
  unfold Obs.score spatialInformation observationTimeEntropy
  ring

theorem spatialInformation_nonneg (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I) :
    0 ≤ M.spatialInformation i :=
  div_nonneg (Obs.mutInf_nonneg M.nonneg M.prob _ _)
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le

/-- Removing time from the actual aperture gives a root test at the same
cap level, with just the absolute four-piece geometric covering error. -/
theorem spatial_score_le_level (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I) :
    apertureWeight γ (M.observation i).b (M.observation i).a - M.spatialInformation i ≤
      M.level + Real.log 4 / Real.log (1 / ρ) := by
  classical
  let O := M.observation i
  let D := O.obs.toAperture M.nonneg M.prob
  let q : Fin n → Fin O.obs.k → ℝ := fun j k =>
    Obs.push M.p (fun ω => ((M.source ω).1, O.obs.label ω)) (j, k)
  have hqprob : (∑ j, ∑ k, q j k) = 1 := D.prob
  have hsum : (∑ j, D.μ j) = 1 := (Obs.sum_push M.p (fun ω => (M.source ω).1)).trans M.prob
  have hroot := Submission.Lib.BR3CapRoot.rootBound_of_capMassBound hρ hρ1 D.μ D.V D.A₀ hsum M.cap
  have hsp := transport_score_le_root hρ hρ1 (M.time_range i).1.le
    D.nonneg D.prob D.row D.shape D.compat hroot
  have hw : (∑ j, ∑ k, D.p j k * apertureWeight γ (D.b k) (D.a k)) =
      apertureWeight γ O.b O.a := by
    change (∑ j : Fin n, ∑ k : Fin O.obs.k,
      q j k * apertureWeight γ (O.obs.b k) (O.obs.a k)) = apertureWeight γ O.b O.a
    simp_rw [O.b_eq, O.a_eq]
    simp_rw [← sum_mul]
    rw [hqprob, one_mul]
  have hi : tableInformation D.p = Obs.mutInf M.p (fun ω => (M.source ω).1) O.obs.label := by
    rw [tableInformation_eq_obs D.p D.nonneg D.prob]
    exact Obs.mutInf_push M.p (fun ω => ((M.source ω).1, O.obs.label ω)) Prod.fst Prod.snd
  rw [hw, hi] at hsp
  exact hsp

theorem score_sub_level_le_timeEntropy (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : I) :
    (M.observation i).score γ - M.level ≤
      2 * M.observationTimeEntropy i + Real.log 4 / Real.log (1 / ρ) := by
  rw [M.score_eq_information]
  linarith only [M.spatial_score_le_level hρ hρ1 i]

end FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

theorem spatialInformation_tendsto (q : DyadicTimeIndex) :
    Tendsto (fun n => (S.mesh (R.shape.index n)).spatialInformation
      (dyadicObservationIndex q (R.shape.index n))) atTop
      (𝓝 (apertureWeight γ (R.shape.b q) (R.shape.a q) +
        2 * R.time (dyadicIndexTime q) - (F.τ + β * dyadicIndexTime q))) := by
  have hw := ((R.shape.b_tendsto q).const_mul (1 + γ)).add
    ((R.shape.a_tendsto q).const_mul (1 - γ))
  have hs := (S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hh := (hw.add ((R.observationTimeEntropy_tendsto q).const_mul 2)).sub hs
  apply hh.congr'
  exact Eventually.of_forall fun n => by
    have he := (S.mesh (R.shape.index n)).score_eq_information
      (dyadicObservationIndex q (R.shape.index n))
    dsimp only [CriticalDyadicMeshes.bSample, CriticalDyadicMeshes.aSample, Function.comp_def]
    change apertureWeight γ _ _ + 2 * _ - _ = _
    linarith only [he]

theorem time_lower_dyadic (q : DyadicTimeIndex) :
    β * dyadicIndexTime q / 2 ≤ R.time (dyadicIndexTime q) := by
  have hs := ((S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop).sub
    (S.level_tendsto.comp R.shape.index_strict.tendsto_atTop)
  have ht := (R.observationTimeEntropy_tendsto q).const_mul 2
  have hℓ := ((Submission.Lib.BR3DepthProfiles.log_precision_tendsto F.seq.precision_pos
    F.seq.precision_tendsto).comp S.index_strict.tendsto_atTop).comp
      R.shape.index_strict.tendsto_atTop
  have herr : Tendsto (fun n => Real.log 4 /
      Real.log (1 / F.seq.ρ (S.index (R.shape.index n)))) atTop (𝓝 0) :=
    hℓ.const_div_atTop _
  have hh := le_of_tendsto_of_tendsto hs (ht.add herr) (Eventually.of_forall fun n =>
    (S.mesh (R.shape.index n)).score_sub_level_le_timeEntropy
      (F.seq.precision_pos (S.index (R.shape.index n)))
      (F.seq.precision_lt_one (S.index (R.shape.index n)))
      (dyadicObservationIndex q (R.shape.index n)))
  linarith only [hh]

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
