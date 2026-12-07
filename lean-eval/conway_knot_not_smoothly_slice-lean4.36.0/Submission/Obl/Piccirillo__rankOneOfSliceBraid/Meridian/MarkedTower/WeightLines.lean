-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/WeightLines.lean.
-- Adapted from o150/x0392 at 715ed45, WeightLines.lean.
import Mathlib

open Set Function Topology

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem affine_scalar_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ᵃ[ℝ] ℝ) {a b : E} (hne : L a ≠ L b) : Surjective L := by
  intro t
  refine ⟨AffineMap.lineMap a b ((t-L a)/(L b-L a)),?_⟩
  rw [AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

/-- The frontier of a continuous finite affine selection at a superlevel is
covered by proper affine hyperplanes. A constant formula on the level cannot
contribute a frontier point without a nonconstant formula there as well. -/
theorem frontier_lines_of_selection {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : Y → E) (cq : Continuous q) (f : Y → ℝ) (cf : Continuous f)
    (F : Finset (E →ᵃ[ℝ] ℝ)) (sel : ∀ y, ∃ L ∈ F, f y = L (q y)) (c : ℝ) :
    ∃ lines : List (E →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Surjective l) ∧
      ∀ y ∈ frontier {z | c ≤ f z}, ∃ l ∈ lines, l (q y) = 0 := by
  classical
  let minus (L : E →ᵃ[ℝ] ℝ) := L - AffineMap.const ℝ E c
  let G := (F.image minus).filter (fun l : E →ᵃ[ℝ] ℝ => Surjective l)
  refine ⟨G.toList,fun l hl => (Finset.mem_filter.mp (Finset.mem_toList.mp hl)).2,?_⟩
  intro y hy
  let W := {z | c ≤ f z}
  have val : f y = c := by
    have h := cf.frontier_preimage_subset (Ici c) hy
    simpa [frontier_Ici] using h
  let B (L : E →ᵃ[ℝ] ℝ) := {z | f z = L (q z) ∧ f z < c}
  have outside : Wᶜ = ⋃ L ∈ F, B L := by
    ext z
    constructor
    · intro hz
      obtain ⟨L,hL,eq⟩ := sel z
      exact mem_iUnion₂.mpr ⟨L,hL,eq,lt_of_not_ge hz⟩
    · intro hz
      obtain ⟨L,_,_,lt⟩ := mem_iUnion₂.mp hz
      exact not_le.mpr lt
  have close : y ∈ closure Wᶜ := by rw [closure_compl]; exact hy.2
  rw [outside] at close
  change y ∈ closure (⋃ L ∈ (F : Set (E →ᵃ[ℝ] ℝ)), B L) at close
  rw [F.finite_toSet.closure_biUnion] at close
  obtain ⟨L,hL,near⟩ := mem_iUnion₂.mp close
  have subset : B L ⊆ {z | f z = L (q z)} := fun _ hh => hh.1
  have same : f y = L (q y) := closure_minimal subset
    (isClosed_eq cf (L.continuous_of_finiteDimensional.comp cq)) near
  obtain ⟨z,hz,lt⟩ := Set.Nonempty.of_closure (s := B L) ⟨y,near⟩
  have low : L (q z) < L (q y) := by rwa [← hz,← same,val]
  have onto : Surjective (minus L) := affine_scalar_surjective _ (a := q z) (b := q y)
    (ne_of_lt (sub_lt_sub_right low c))
  exact ⟨minus L,Finset.mem_toList.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ hL,onto⟩),sub_eq_zero.mpr (same.symm.trans val)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
