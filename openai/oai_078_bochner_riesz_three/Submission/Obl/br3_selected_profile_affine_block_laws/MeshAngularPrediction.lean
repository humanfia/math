/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshAngularPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit5b45db2.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshAngularPrediction.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AngularAgreementPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.PredictionTransfer
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshDependence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open scoped FiniteApertureMesh Classical

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

/-- The later actual angular prefix conditioned only on the ORIGINAL
particle and the earlier ORIGINAL raw binary time prefix. -/
noncomputable def angularPredictionEntropy (i j : I) (d : ℝ) : ℝ :=
  Obs.condEnt M.p
    (fun ω => gridIndex (16 * ρ ^ d) ((M.observation j).obs.r ((M.observation j).obs.label ω)))
    (fun ω => ((M.source ω).1, dyadicTimeCell ((stages i).getD 0) (c (M.source ω).2))) /
      Real.log (1 / ρ)

end FiniteApertureMesh

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

/-- Angular agreement plus the retained reference law gives prediction
under the actual earlier particle/time base. There is no independent-copy
or extra conditional-independence input. -/
theorem angularPredictionEntropy_tendsto_zero
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (i j : ∀ n, Fin (dyadicMenuSize (σ n) + 1))
    (horder : ∀ᶠ n in atTop, StageLT
      (roundedClockStages (F.seq.ρ (S.index (σ n))) (dyadicMenuTime (σ n)) (i n))
      (roundedClockStages (F.seq.ρ (S.index (σ n))) (dyadicMenuTime (σ n)) (j n)))
    (d : ℕ → ℝ) {K : ℝ} (hd : ∀ n, 0 ≤ d n) (hdK : ∀ n, d n ≤ K)
    (hbad : Tendsto (fun n => ∑ ω, if (F.seq.ρ (S.index (σ n))) ^ (d n) ≤
      |(((S.mesh (σ n)).observation (j n)).obs.r (((S.mesh (σ n)).observation (j n)).obs.label ω) /
        ((S.mesh (σ n)).observation (i n)).obs.r (((S.mesh (σ n)).observation (i n)).obs.label ω)).im|
        then (S.mesh (σ n)).p ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n => (S.mesh (σ n)).angularPredictionEntropy (i n) (j n) (d n))
      atTop (𝓝 0) := by
  let ρ := fun n => F.seq.ρ (S.index (σ n))
  let p := fun n => (S.mesh (σ n)).p
  let left := fun n => ((S.mesh (σ n)).observation (i n)).obs.label
  let right := fun n => ((S.mesh (σ n)).observation (j n)).obs.label
  let base := fun n ω => (((S.mesh (σ n)).source ω).1,
    dyadicTimeCell ((roundedClockStages (ρ n) (dyadicMenuTime (σ n)) (i n)).getD 0)
      ((F.seq.data (S.index (σ n))).c ((S.mesh (σ n)).source ω).2))
  let r := fun n => ((S.mesh (σ n)).observation (i n)).obs.r
  let v := fun n => ((S.mesh (σ n)).observation (j n)).obs.r
  let f := fun n q => gridIndex (16 * (ρ n) ^ (d n)) (v n q)
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp hσ
  have hrec := angular_prefix_recovery_of_agreement
    (fun n => ((S.mesh (σ n)).observation (j n)).obs.k) p
    (fun n => (S.mesh (σ n)).nonneg) (fun n => (S.mesh (σ n)).prob)
    left right r v (fun n q => (((S.mesh (σ n)).observation (i n)).obs.shape q).2.2.2.2)
    (fun n q => (((S.mesh (σ n)).observation (j n)).obs.shape q).2.2.2.2)
    ρ d (fun n => F.seq.precision_pos _) (fun n => F.seq.precision_lt_one _) hρlim hd hdK hbad
  have hdep : Tendsto (fun n => (S.mesh (σ n)).pairDependence (i n) (j n)) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun n => (S.mesh (σ n)).pairDependence_nonneg
        (F.seq.precision_pos _) (F.seq.precision_lt_one _) _ _)
      ?_ (S.density_cost_tendsto.comp hσ)
    filter_upwards [horder] with n hn
    exact (S.mesh (σ n)).pairDependence_le_density_cost
      (F.seq.precision_pos _) (F.seq.precision_lt_one _) _ _ hn
  exact obs_condEnt_processed_tendsto_zero p
    (fun n => (S.mesh (σ n)).nonneg) (fun n => (S.mesh (σ n)).prob)
    left right base f (fun n => Real.log (1 / ρ n))
    (fun n => Real.log_pos ((one_lt_div (F.seq.precision_pos _)).mpr (F.seq.precision_lt_one _)))
    hdep hrec

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws
