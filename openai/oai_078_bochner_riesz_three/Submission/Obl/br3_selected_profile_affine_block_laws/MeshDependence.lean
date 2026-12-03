/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshDependence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshDependence.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ReferenceInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh KernelReference

theorem StageLT.left_is_some {a b : Option ℕ} (h : StageLT a b) : ∃ N, a = some N := by
  cases a with
  | none => exact False.elim h
  | some N => exact ⟨N, rfl⟩

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def pairDependence (i j : I) : ℝ :=
  Obs.condMutInf M.p (M.observation i).obs.label (M.observation j).obs.label
    (fun ω => ((M.source ω).1, dyadicTimeCell ((stages i).getD 0) (c (M.source ω).2))) /
      Real.log (1 / ρ)

theorem pairDependence_nonneg (hρ : 0 < ρ) (hρ1 : ρ < 1) (i j : I) :
    0 ≤ M.pairDependence i j :=
  div_nonneg (Obs.condMutInf_nonneg M.nonneg M.prob _ _ _)
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le

/-- The full mesh retains the reference density needed by coherence;
later shape selections cost only its stated logarithm. -/
theorem pairDependence_le_density_cost (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (hij : StageLT (stages i) (stages j)) :
    M.pairDependence i j ≤ Real.log M.densityBound / Real.log (1 / ρ) := by
  let R := M.reference i j hij
  have hdep := R.dependence_le_log M.nonneg M.prob
  have hpos : 0 < R.density := lt_of_lt_of_le zero_lt_one
    (R.toKernelReference.one_le_density M.nonneg M.prob)
  have hlog := Real.log_le_log hpos (M.reference_bound i j hij)
  exact div_le_div_of_nonneg_right (hdep.trans hlog)
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le

theorem pairDependence_over_particle_le (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i j : I) (hij : StageLT (stages i) (stages j)) :
    Obs.condMutInf M.p (M.observation i).obs.label (M.observation j).obs.label
      (fun ω => (M.source ω).1) / Real.log (1 / ρ) ≤
      M.observationTimeEntropy i + Real.log M.densityBound / Real.log (1 / ρ) := by
  obtain ⟨N, hi⟩ := hij.left_is_some
  have hh := M.pairDependence_le_density_cost hρ hρ1 i j hij
  simp only [pairDependence, hi, Option.getD_some] at hh
  have ht : Obs.condEnt M.p (fun ω => dyadicTimeCell N (c (M.source ω).2))
      (fun ω => (M.source ω).1) / Real.log (1 / ρ) = M.observationTimeEntropy i :=
    (M.observationTimeEntropy_some i hi).symm
  have hb := obs_condMutInf_le_prefix_entropy M.nonneg M.prob
    (M.observation i).obs.label (M.observation j).obs.label (fun ω => (M.source ω).1)
    (fun ω => dyadicTimeCell N (c (M.source ω).2))
  have hdiv := div_le_div_of_nonneg_right hb
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le
  rw [add_div] at hdiv
  linarith only [hdiv, hh, ht]

end FiniteApertureMesh

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

theorem eventually_dyadic_stages_lt {q t : DyadicTimeIndex}
    (hqt : dyadicIndexTime q < dyadicIndexTime t) :
    ∀ᶠ n in atTop,
      StageLT (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (dyadicObservationIndex q n))
        (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (dyadicObservationIndex t n)) := by
  have hh := (S.duration_at_dyadic_tendsto t).sub (S.duration_at_dyadic_tendsto q)
  have hp := hh.eventually (lt_mem_nhds (sub_pos.mpr hqt))
  filter_upwards [hp, eventually_ge_atTop (max q.1 t.1)] with n hn hlarge
  have hu : dyadicMenuTime n (dyadicObservationIndex q n) <
      dyadicMenuTime n (dyadicObservationIndex t n) := by
    rw [dyadicObservationTime_exact q n ((le_max_left _ _).trans hlarge),
      dyadicObservationTime_exact t n ((le_max_right _ _).trans hlarge)]
    exact hqt
  exact roundedClockStages_order_of_duration_lt (F.seq.precision_pos (S.index n))
    (F.seq.precision_lt_one (S.index n)) (dyadicMenuTime n)
    ((dyadicMenuTime_strictMono n).lt_iff_lt.mp hu) (sub_pos.mp hn)

/-- All earlier/later dyadic pairs become conditionally independent in
normalized information on this SAME actual growing-mesh sequence. -/
theorem pairDependence_tendsto {q t : DyadicTimeIndex}
    (hqt : dyadicIndexTime q < dyadicIndexTime t) :
    Tendsto (fun n => (S.mesh n).pairDependence
      (dyadicObservationIndex q n) (dyadicObservationIndex t n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S.density_cost_tendsto
  · exact Eventually.of_forall fun n => (S.mesh n).pairDependence_nonneg
      (F.seq.precision_pos (S.index n)) (F.seq.precision_lt_one (S.index n)) _ _
  · filter_upwards [S.eventually_dyadic_stages_lt hqt] with n hn
    exact (S.mesh n).pairDependence_le_density_cost
      (F.seq.precision_pos (S.index n)) (F.seq.precision_lt_one (S.index n)) _ _ hn

end CriticalDyadicMeshes

end Submission.Obl.br3_selected_profile_affine_block_laws
