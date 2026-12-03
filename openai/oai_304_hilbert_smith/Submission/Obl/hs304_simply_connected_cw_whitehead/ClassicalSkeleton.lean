-- Adapted from o123 `hs304_cw_integral_em_homotopy_equiv` (this tree), branch x0445,
-- file Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalSkeleton.lean at commit d39704d
-- (session x0445's adaptation; where it adapts LeanPool.WhiteheadTheorem, its own comments say so).
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalCW

/-! A classical CW skeleton is obtained by gluing in its characteristic disks. -/
namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open Set Metric Topology

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (C : Set X) [Topology.CWComplex C]

abbrev Sk (n : ℕ) := (Topology.CWComplex.skeletonLT C n : Set X)

/-- Inclusion between successive classical skeleta. -/
def skSucc (n : ℕ) : C(Sk C n, Sk C (n + 1)) :=
  ⟨fun x => ⟨x, Topology.CWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- A characteristic disk lies in every skeleton strictly above its dimension. -/
def skCharacteristic (k n : ℕ) (j : Topology.CWComplex.cell C n) (hn : n < k) :
    C(closedBall (0 : Fin n → ℝ) 1, Sk C k) where
  toFun x := ⟨Topology.CWComplex.map n j x,
    (Topology.CWComplex.skeletonLT_mono (by exact_mod_cast (Nat.succ_le_of_lt hn)) :
      (Topology.CWComplex.skeletonLT C (n + 1) : Set X) ⊆ Topology.CWComplex.skeletonLT C k)
      (Topology.CWComplex.closedCell_subset_skeletonLT n j ⟨x, x.property, rfl⟩)⟩
  continuous_toFun := ((Topology.CWComplex.continuousOn n j).domRestrict).subtype_mk _

/-- The characteristic boundary lands in the preceding skeleton. -/
def skAttach (n : ℕ) (j : Topology.CWComplex.cell C n) :
    C(sphere (0 : Fin n → ℝ) 1, Sk C n) where
  toFun x := ⟨Topology.CWComplex.map n j x,
    Topology.CWComplex.cellFrontier_subset_skeletonLT n j ⟨x, x.property, rfl⟩⟩
  continuous_toFun := (((Topology.CWComplex.continuousOn n j).mono
    sphere_subset_closedBall).domRestrict).subtype_mk _

/-- The disjoint union of the new disks in a single dimension. -/
abbrev DimDisks (n : ℕ) := Σ _ : Topology.CWComplex.cell C n,
  closedBall (0 : Fin n → ℝ) 1

/-- The quotient map from a preceding skeleton and its new disks. -/
def skQuotient (n : ℕ) : Sk C n ⊕ DimDisks C n → Sk C (n + 1) :=
  Sum.elim (skSucc C n) (fun ⟨j, x⟩ => skCharacteristic C (n + 1) n j (by omega) x)

theorem continuous_skQuotient (n : ℕ) : Continuous (skQuotient C n) := by
  apply continuous_sum_dom.mpr
  exact ⟨(skSucc C n).continuous,
    continuous_sigma (fun j => (skCharacteristic C (n + 1) n j (by omega)).continuous)⟩

theorem surjective_skQuotient (n : ℕ) : Function.Surjective (skQuotient C n) := by
  intro x
  have hx : (x : X) ∈ (Topology.CWComplex.skeletonLT C ((n : ℕ∞) + 1) : Set X) := by
    simpa only [Sk, Nat.cast_add, Nat.cast_one] using x.property
  rw [← Topology.CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨j, z, hz, he⟩ := hx
    exact ⟨Sum.inr ⟨j, z, hz⟩, Subtype.ext he⟩

/-- The skeleton attachment has the quotient topology, including for infinitely many cells. -/
theorem isQuotientMap_skQuotient (n : ℕ) : IsQuotientMap (skQuotient C n) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨surjective_skQuotient C n, fun A =>
    ⟨fun h => h.preimage (continuous_skQuotient C n), fun h => ?_⟩⟩
  apply isClosed_of_characteristic (Sk C (n + 1)) A
  intro m j
  have hm : m < n + 1 := by
    have hj : (m : ℕ∞) < (n + 1 : ℕ) := by
      simpa only [Topology.RelCWComplex.skeletonLT_I, Set.mem_setOf_eq] using j.property
    exact_mod_cast hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hmn | heq
  · have hleft := h.preimage continuous_inl
    convert hleft.preimage (skCharacteristic C n m j.val hmn).continuous using 1
    ext x
    rfl
  · subst m
    have hright := h.preimage (show Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 =>
        (Sum.inr ⟨j.val, x⟩ : Sk C n ⊕ DimDisks C n)) from
      continuous_inr.comp continuous_sigmaMk)
    convert hright using 1
    ext x
    rfl

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
