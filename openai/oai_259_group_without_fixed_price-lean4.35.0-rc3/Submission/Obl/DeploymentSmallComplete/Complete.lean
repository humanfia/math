import Submission.Obl.DeploymentSmallComplete.AtomSelection
import Submission.Obl.DeploymentSmallComplete.Partitions

namespace Submission.Obl.DeploymentSmallComplete

open Set MeasureTheory Filter
open scoped ENNReal Topology
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma measurable_reciprocal (U : Setoid Z) (A : FixedPrice.Graphing μ)
    (hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w) :
    Measurable (fun z => (ENat.toENNReal {w | U.r z w}.encard)⁻¹) := by
  exact measurable_classMass_of_enumeration (fun i => (A i).measurableSet_dom)
    (fun i => Partial.measurable (A i)) hA

/-- Finite separating partitions and their uniformly ordered atoms give arbitrarily small
Borel complete sets. The finite averages converge to the reciprocal-class integral. -/
theorem enumerated_small_complete (U : Setoid Z) (A : FixedPrice.Graphing μ)
    (hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w)
    (e : ℝ≥0∞) (he : 0 < e) :
    ∃ M : Set Z, MeasurableSet M ∧ (∀ z, ∃ w ∈ M, U.r z w) ∧
      μ M ≤ (∫⁻ z, (ENat.toENNReal {w | U.r z w}.encard)⁻¹ ∂μ) + e := by
  classical
  obtain ⟨f, hf, hfi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  let F (n : ℕ) (z : Z) : ℝ≥0∞ :=
    (ENat.toENNReal (classAtoms U (atomMap f n) z).encard)⁻¹
  have hm (n : ℕ) : Measurable (F n) := by
    have henc := measurable_encard.comp (measurable_classAtoms U A hA (measurable_prefix hf n))
    exact ((Measurable.of_discrete : Measurable ENat.toENNReal).comp henc).inv
  have hb (n : ℕ) (z : Z) : F n z ≤ 1 := by
    have hc : (1 : ℕ∞) ≤ (classAtoms U (atomMap f n) z).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨atomMap f n z, z, U.refl z, rfl⟩
    exact ENNReal.inv_le_one.mpr (by
      simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono hc)
  have hlim : Tendsto (fun n => ∫⁻ z, F n z ∂μ) atTop
      (𝓝 (∫⁻ z, (ENat.toENNReal {w | U.r z w}.encard)⁻¹ ∂μ)) := by
    exact tendsto_lintegral_of_dominated_convergence (fun _ => 1) hm
      (fun n => Eventually.of_forall (hb n)) (by simp)
      (Eventually.of_forall fun z => tendsto_prefix_mass hfi {w | U.r z w})
  have hfinite : (∫⁻ z, (ENat.toENNReal {w | U.r z w}.encard)⁻¹ ∂μ) ≠ ⊤ :=
    kappa_ne_top μ (fun z => U.refl z)
  have hlt := ENNReal.lt_add_right hfinite he.ne'
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  let : LinearOrder (Fin n → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin n → Bool)) (Fintype.equivFin _).injective
  obtain ⟨M, hM, hcomplete, hmeasure⟩ :=
    exists_firstAtomSet_measure_le U A hA (measurable_prefix hf n)
  exact ⟨M, hM, hcomplete, hmeasure.trans hn.le⟩

end Submission.Obl.DeploymentSmallComplete
