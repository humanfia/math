import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_compact_characters_separate.Averaging
import Submission.Obl.hs304_compact_characters_separate.Regular

/-!
# Continuous characters separate points of compact abelian groups

The regular representation on `L²` moves a continuous function separating `1`
and `x`. Haar averaging supplies a self-adjoint smoothing operator, and a
Gelfand character of the commutative operator algebra supplies the required
continuous circle-valued character.
-/

theorem Submission.hs304_compact_characters_separate : ∀ (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (x : K), x ≠ 1 → ∃ χ : PontryaginDual K, χ x ≠ 1 := by
  intro K _ _ _ _ _ x hx
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let μ : MeasureTheory.Measure K :=
    MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  haveI : μ.IsHaarMeasure := inferInstanceAs
    ((MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)).IsHaarMeasure)
  haveI : μ.Regular := inferInstanceAs
    ((MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)).Regular)
  obtain ⟨v, hv⟩ :=
    Submission.Obl.hs304_compact_characters_separate.exists_regularRepresentation_apply_ne μ x hx
  exact Submission.Obl.hs304_compact_characters_separate.character_of_unitary_representation μ
    (Submission.Obl.hs304_compact_characters_separate.regularRepresentation μ)
    (Submission.Obl.hs304_compact_characters_separate.continuous_regularRepresentation_apply μ)
    (Submission.Obl.hs304_compact_characters_separate.regularRepresentation_mem_unitary μ) v x hv
