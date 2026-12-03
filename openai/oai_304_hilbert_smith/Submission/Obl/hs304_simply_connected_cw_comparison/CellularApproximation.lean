import Submission.Obl.hs304_simply_connected_cw_comparison.FiniteCellularApproximation
import Submission.Obl.hs304_simply_connected_cw_comparison.DimensionalAvoidance
import Submission.Obl.hs304_cw_compact_finite_subcomplex.Compact

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- Relative cellular approximation from finite compact support. -/
theorem cellular_approximation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (C : Set Y) [CWComplex C] (k : ℕ)
    (g : C(closedBall (0 : Fin k → ℝ) 1, C)) :
    ∃ g' : C(closedBall (0 : Fin k → ℝ) 1, C),
      (∀ x, (g' x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)) ∧
      Nonempty (g.HomotopyRel g'
        {x | (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)}) := by
  have happrox (m : ℕ) (hkm : k < m)
      (f : C(closedBall (0 : Fin k → ℝ) 1, Fin m → ℝ)) :
      ∃ h : C(closedBall (0 : Fin k → ℝ) 1, Fin m → ℝ),
        (∀ x, dist (h x) (f x) < 1 / 8) ∧ ∀ x, h x ≠ 0 := by
    have hd : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by
      simpa using hkm
    exact exists_zero_avoiding_approx hd isClosed_closedBall f (by norm_num)
  let f : C(closedBall (0 : Fin k → ℝ) 1, Y) :=
    ⟨fun x ↦ (g x).val, continuous_subtype_val.comp g.continuous⟩
  obtain ⟨E, hE, hfin⟩ :=
    Submission.Obl.hs304_cw_compact_finite_subcomplex.exists_finite_subcomplex_of_isCompact C
      (isCompact_range f.continuous) (by rintro _ ⟨x, rfl⟩; exact (g x).property)
  haveI : CWComplex.Finite (E : Set Y) := hfin
  let gE : C(closedBall (0 : Fin k → ℝ) 1, (E : Set Y)) :=
    ⟨fun x ↦ ⟨f x, hE (mem_range_self x)⟩, f.continuous.subtype_mk _⟩
  obtain ⟨q, hq, ⟨HQ⟩⟩ := finite_cellular_approximation k happrox (E : Set Y) gE
  let j : C((E : Set Y), C) :=
    ⟨fun x ↦ ⟨x.val, E.subset_complex x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let g' := j.comp q
  refine ⟨g', ?_, ⟨{
    toFun := fun z ↦ j (HQ z)
    continuous_toFun := j.continuous.comp HQ.continuous
    map_zero_left := fun x ↦ congrArg j (HQ.apply_zero x)
    map_one_left := fun x ↦ congrArg j (HQ.apply_one x)
    prop' := fun t x hx ↦ congrArg j (HQ.eq_fst t
      ((subcomplex_mem_skeletonLT_iff C E (k + 1) (gE x).property).mpr hx)) }⟩⟩
  intro x
  exact (subcomplex_mem_skeletonLT_iff C E (k + 1) (q x).property).mp (hq x)

/-- The version for a CW structure on an entire space. -/
theorem cellular_approximation_univ {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] (k : ℕ)
    (g : C(closedBall (0 : Fin k → ℝ) 1, Y)) :
    ∃ g' : C(closedBall (0 : Fin k → ℝ) 1, Y),
      (∀ x, g' x ∈ (CWComplex.skeletonLT (univ : Set Y) (k + 1) : Set Y)) ∧
      Nonempty (g.HomotopyRel g'
        {x | g x ∈ (CWComplex.skeletonLT (univ : Set Y) (k + 1) : Set Y)}) := by
  let gC : C(closedBall (0 : Fin k → ℝ) 1, (univ : Set Y)) :=
    ⟨fun x ↦ ⟨g x, mem_univ _⟩, g.continuous.subtype_mk _⟩
  obtain ⟨q, hq, ⟨HQ⟩⟩ := cellular_approximation univ k gC
  let j : C((univ : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨j.comp q, hq, ⟨{
    toFun := fun z ↦ j (HQ z)
    continuous_toFun := j.continuous.comp HQ.continuous
    map_zero_left := fun x ↦ congrArg j (HQ.apply_zero x)
    map_one_left := fun x ↦ congrArg j (HQ.apply_one x)
    prop' := fun t x hx ↦ congrArg j (HQ.eq_fst t hx) }⟩⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
