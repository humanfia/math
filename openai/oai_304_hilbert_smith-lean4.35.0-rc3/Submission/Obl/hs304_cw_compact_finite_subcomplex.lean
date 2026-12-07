import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_cw_compact_finite_subcomplex.Compact

/-- A compact subset of a Hausdorff CW complex lies in a finite subcomplex. -/
theorem Submission.hs304_cw_compact_finite_subcomplex :
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (C : Set Y) [Topology.CWComplex C]
      (K : Set Y), IsCompact K → K ⊆ C →
      ∃ E : Topology.CWComplex.Subcomplex C,
        K ⊆ (E : Set Y) ∧ Topology.CWComplex.Finite (E : Set Y) := by
  intro Y _ _ C _ K hK hKC
  exact Submission.Obl.hs304_cw_compact_finite_subcomplex.exists_finite_subcomplex_of_isCompact
    C hK hKC
