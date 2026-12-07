import Mathlib

open MeasureTheory Set

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

/-- Glue compatible local measures along the disjointification of a finite cover. -/
noncomputable def glueMeasure (U : Fin n → Set X) (μ : Fin n → Measure X) : Measure X :=
  Measure.sum (fun i => (μ i).restrict (disjointed U i))

lemma glueMeasure_restrict (U : Fin n → Set X) (μ : Fin n → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcover : ⋃ i, U i = univ)
    (V : Set X) (ν : Measure X)
    (hcompat : ∀ i, (μ i).restrict V = ν.restrict (U i)) :
    (glueMeasure U μ).restrict V = ν := by
  have hP : ∀ i, MeasurableSet (disjointed U i) := by
    intro i
    rw [disjointed, Finset.sup_eq_iSup]
    exact (hU i).diff (MeasurableSet.biUnion (Finset.countable_toSet _) (fun j _ => hU j))
  have hPV (i : Fin n) : ((μ i).restrict (disjointed U i)).restrict V =
      ν.restrict (disjointed U i) := by
    rw [← Measure.restrict_comm (hP i), hcompat i,
      Measure.restrict_restrict_of_subset (disjointed_subset U i)]
  rw [glueMeasure, Measure.restrict_sum_of_countable]
  simp_rw [hPV]
  rw [← Measure.restrict_iUnion (disjoint_disjointed U) hP, iUnion_disjointed,
    hcover, Measure.restrict_univ]

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
