-- Adapted from: here:o018
import Mathlib

/-! # Gluing finite-order representatives of a single measurable section -/

noncomputable section
namespace Submission.Lib.RealEllipticRegularity

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  {μ : Measure M} [μ.IsOpenPosMeasure]

/-- The local representatives for distinct points and orders coincide on their
open overlaps since the measure is positive on opens. -/
theorem smooth_rep_of_local_Ck {v : M → F}
    (h : ∀ (n : ℕ) (p : M), ∃ (U : Set M) (f : M → F), p ∈ U ∧ IsOpen U ∧
      ContMDiffOn I 𝓘(ℝ,F) n f U ∧ v =ᵐ[μ.restrict U] f) :
    ∃ f : M → F, ContMDiff I 𝓘(ℝ,F) ∞ f ∧ v =ᵐ[μ] f := by
  classical
  choose U f hx hU hd hae using h
  let g (x : M) := f 0 x x
  have agree (n : ℕ) (p : M) : EqOn g (f n p) (U n p) := by
    intro x hxp
    apply Measure.eqOn_open_of_ae_eq (μ := μ) (U := U 0 x ∩ U n p)
      (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae 0 x).symm)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae n p)))
      ((hU 0 x).inter (hU n p)) ((hd 0 x).continuousOn.mono inter_subset_left)
      ((hd n p).continuousOn.mono inter_subset_right) ⟨hx 0 x, hxp⟩
  refine ⟨g, ?_, ?_⟩
  · intro x
    apply contMDiffAt_infty.mpr
    intro n
    have hN := (hU n x).mem_nhds (hx n x)
    exact ((hd n x x (hx n x)).contMDiffAt hN).congr_of_eventuallyEq
      (mem_of_superset hN (agree n x))
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (U 0) (hU 0)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hx 0 x⟩)
    have hall := univ_subset_iff.mp ht
    have hg : ∀ᵐ x ∂μ.restrict (⋃ p ∈ t, U 0 p), v x = g x :=
      (ae_restrict_biUnion_finset_iff _ _ _).mpr fun p _ ↦ by
        filter_upwards [hae 0 p, ae_restrict_mem (hU 0 p).measurableSet] with x he hm
        exact he.trans (agree 0 p hm).symm
    rw [hall, Measure.restrict_univ] at hg
    exact hg

end Submission.Lib.RealEllipticRegularity
