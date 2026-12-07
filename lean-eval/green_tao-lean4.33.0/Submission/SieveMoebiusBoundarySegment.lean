import Submission.SieveMoebiusAnalyticDomain
import Mathlib.Topology.MetricSpace.Thickening

namespace Submission.SieveMoebiusBoundarySegment

open Complex Metric Set
open Submission.SieveMoebiusAnalyticDomain
open Submission.SieveMoebiusNewman

def newmanBoundarySegment (height : ℝ) : Set ℂ :=
  (fun ordinate : ℝ => (ordinate : ℂ) * I) '' Icc (-height) height

lemma mem_newmanBoundarySegment_iff
    {height : ℝ} {z : ℂ} :
    z ∈ newmanBoundarySegment height ↔
      z.re = 0 ∧ |z.im| ≤ height := by
  constructor
  · rintro ⟨ordinate, hOrdinate, rfl⟩
    simpa [abs_le] using hOrdinate
  · rintro ⟨hReal, hImaginary⟩
    refine ⟨z.im, ?_, ?_⟩
    · simpa [abs_le] using hImaginary
    · apply Complex.ext <;> simp [hReal]

theorem isCompact_newmanBoundarySegment (height : ℝ) :
    IsCompact (newmanBoundarySegment height) := by
  apply isCompact_Icc.image
  fun_prop

theorem newmanBoundarySegment_subset_analyticDomain
    (modulus : ℕ) [NeZero modulus] (height : ℝ) :
    newmanBoundarySegment height ⊆ newmanAnalyticDomain modulus := by
  rintro z ⟨ordinate, hOrdinate, rfl⟩
  apply closedRightHalfPlane_subset_newmanAnalyticDomain modulus
  simp

theorem exists_boundarySegment_cthickening_subset_analyticDomain
    (modulus : ℕ) [NeZero modulus] (height : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧
      cthickening radius (newmanBoundarySegment height) ⊆
        newmanAnalyticDomain modulus := by
  exact (isCompact_newmanBoundarySegment height).exists_cthickening_subset_open
    (isOpen_newmanAnalyticDomain modulus)
    (newmanBoundarySegment_subset_analyticDomain modulus height)

theorem exists_boundarySegment_cthickening_differentiableOn
    (modulus : ℕ) [NeZero modulus] (height : ℝ) :
    ∃ radius : ℝ, 0 < radius ∧
      DifferentiableOn ℂ (newmanCoprimeMoebius modulus)
        (cthickening radius (newmanBoundarySegment height)) := by
  obtain ⟨radius, hRadius, hSubset⟩ :=
    exists_boundarySegment_cthickening_subset_analyticDomain modulus height
  exact ⟨radius, hRadius,
    (differentiableOn_newmanAnalyticDomain modulus).mono hSubset⟩

lemma newmanBoundarySegment_zero :
    newmanBoundarySegment 0 = {0} := by
  simp [newmanBoundarySegment]

lemma imaginary_mem_newmanBoundarySegment
    {height ordinate : ℝ} (hOrdinate : |ordinate| ≤ height) :
    (ordinate : ℂ) * I ∈ newmanBoundarySegment height := by
  refine ⟨ordinate, ?_, rfl⟩
  simpa [abs_le] using hOrdinate

end Submission.SieveMoebiusBoundarySegment
