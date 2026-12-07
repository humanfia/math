module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.CuspFibre.CuspCentralHomology2

/-! # A two-chart description of the path fiber over a sphere

On the overlap the two retractions to the loop space differ by left multiplication
by a family of loops parametrized by the equator.
-/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open scoped unitInterval ContinuousMap
open Mathoverflow1973
noncomputable section

public abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The two suspension charts are contractible and their overlap retracts onto the equator. -/
public theorem sphere_charts (n : ℕ) :
    ∃ U V : Set (Sphere (n + 1)), IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      ContractibleSpace U ∧ ContractibleSpace V ∧ Nonempty (↥(U ∩ V) ≃ₕ Sphere n) := by
  let e := SphereHomology.suspensionSphereHomeomorph n
  let N := (CuspCentralHomology.Suspension.northOpen : Set (CuspCentralHomology.Suspension (Sphere n)))
  let S := (CuspCentralHomology.Suspension.southOpen : Set (CuspCentralHomology.Suspension (Sphere n)))
  let : Nonempty (Sphere n) := SphereHomology.unitSphere_nonempty n
  let : ContractibleSpace N := CuspCentralHomology.Suspension.northOpen_contractibleSpace
  let : ContractibleSpace S := CuspCentralHomology.Suspension.southOpen_contractibleSpace
  refine ⟨e '' N, e '' S, e.isOpenMap _ CuspCentralHomology.Suspension.northOpen_isOpen,
    e.isOpenMap _ CuspCentralHomology.Suspension.southOpen_isOpen, ?_,
    (e.image N).symm.contractibleSpace, (e.image S).symm.contractibleSpace, ?_⟩
  · rw [← Set.image_union, show N ∪ S = Set.univ from CuspCentralHomology.Suspension.open_cover,
      Set.image_univ, e.surjective.range_eq]
  · have eq := Set.image_inter e.injective (s := N) (t := S)
    exact ⟨((Homeomorph.setCongr eq.symm).trans (e.image (N ∩ S)).symm).toHomotopyEquiv.trans
      CuspCentralHomology.Suspension.middleBandHomotopyEquiv⟩

/-- Projection off a contractible factor is an equivalence up to homotopy. -/
@[expose] public def contractibleProd (D G : Type*) [TopologicalSpace D] [TopologicalSpace G]
    [ContractibleSpace D] : D × G ≃ₕ G :=
  (((ContractibleSpace.hequiv_unit D).some).prodCongr (.refl G)).trans
    (Homeomorph.uniqueProd Unit G).toHomotopyEquiv

public theorem contractibleProd_apply (D G : Type*) [TopologicalSpace D] [TopologicalSpace G]
    [ContractibleSpace D] (z : D × G) : contractibleProd D G z = z.2 := rfl

end
end Submission.Obl.Sphere__orientationFiberLowHomology
