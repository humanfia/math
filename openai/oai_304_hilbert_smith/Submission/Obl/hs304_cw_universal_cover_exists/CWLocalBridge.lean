import Submission.Obl.hs304_cw_universal_cover_exists.LocalContraction
import Submission.Obl.hs304_cw_compact_finite_subcomplex

/-! # The local CW input from finite subcomplexes and their neighborhoods -/

open Set Topology

namespace Submission.Obl.hs304_cw_universal_cover_exists

/-- Finite CW local contractibility and neighborhood retractions suffice for
the semilocal loop condition in the universal covering construction. -/
theorem cw_semilocal_of_finite_local_and_neighborhood_retract
    (hfinite : ∀ (X : Type) [TopologicalSpace X] [T2Space X] (E : Set X)
      [Topology.CWComplex E], Topology.CWComplex.Finite E → LocallyContractibleSpace E)
    (hneigh : ∀ (C : TopCat.{0}) [T2Space C]
      [Topology.CWComplex (univ : Set C)]
      (E : Topology.CWComplex.Subcomplex (univ : Set C)),
      Topology.CWComplex.Finite (E : Set C) →
      ∃ (N : Set C) (hEN : (E : Set C) ⊆ N), IsOpen N ∧
        ∃ r : ContinuousMap N (E : Set C),
          r.comp (ContinuousMap.inclusion hEN) = ContinuousMap.id (E : Set C) ∧
          (ContinuousMap.subtypeVal N).Homotopic
            ((ContinuousMap.subtypeVal (E : Set C)).comp r))
    (C : TopCat.{0}) [T2Space C] [Topology.CWComplex (univ : Set C)] (x : C) :
    ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  obtain ⟨E, hxE, hEf⟩ := Submission.hs304_cw_compact_finite_subcomplex C
    (univ : Set C) {x} isCompact_singleton (subset_univ _)
  have hx : x ∈ (E : Set C) := hxE (mem_singleton x)
  obtain ⟨N, hEN, hNo, r, hr, hH⟩ := hneigh C E hEf
  exact semilocal_of_neighborhood_retraction hEN hNo r hr hH
    (hfinite C (E : Set C) hEf) ⟨x, hx⟩

end Submission.Obl.hs304_cw_universal_cover_exists
