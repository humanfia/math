module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology1
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexStraightening
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourNormalization
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalFaces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalBoundary
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.FourChains
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Comparison

noncomputable section

open Mathoverflow1973
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open FirstHurewicz SingularMayerVietoris SecondHurewicz.SimplyConnected
open HigherHurewicz.SimplexGeometry

namespace Submission.Obl.Sphere__thirdHomotopyCyclic

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
variable [Subsingleton (HomotopyGroup.Pi 2 X x)]

private abbrev normalize (σ : SingularSimplex X 3) : BasedSimplex 3 x :=
  ThirdHurewicz.normalizedThreeSimplex x σ

/-- The alternating sum of the classes of the normalized tetrahedra of a
singular four-simplex vanishes. -/
private theorem normalized_boundary (σ : SingularSimplex X 4) :
    ∑ i : Fin 5, (-1 : ℤ) ^ i.val • basedSimplexClass (normalize x (σ.comp (simplexFace 3 i))) =
      0 := by
  let v := timeSlice (FourthHurewicz.lowerFourSimplexHomotopy x σ) 1
  have face (i : Fin 5) : v.comp (simplexFace 3 i) = (normalize x (σ.comp (simplexFace 3 i))).val :=
    (timeSlice_face (FourthHurewicz.lowerFourSimplexHomotopy_face x) σ i 1).trans
      (ThirdHurewicz.normalizationThreeSimplexHomotopy_endpoint x _)
  let cell : BasedSimplexBoundary 4 x := BasedSimplexBoundary.ofFaces v fun i s hs => by
    rw [face]
    exact (normalize x _).property s hs
  have hface (i : Fin 5) : basedSimplexBoundaryFace cell i = normalize x (σ.comp (simplexFace 3 i)) :=
    Subtype.ext (face i)
  simpa only [hface] using basedSimplexBoundary_signed_relation (n := 1) cell

/-- Normalizing a tetrahedron that was already based preserves its relative homotopy class. -/
private theorem normalize_based (τ : BasedSimplex 3 x) :
    basedSimplexClass (normalize x τ.val) = basedSimplexClass τ := by
  apply normalization_preserves_class (ThirdHurewicz.normalizationHomotopy_face x) _
    (ThirdHurewicz.normalizationThreeSimplexHomotopy_zero x) τ
  · exact (ThirdHurewicz.normalizationThreeSimplexHomotopy_endpoint x τ.val).symm
  · have h := ThirdHurewicz.normalizationHomotopy_face x (ContinuousMap.const _ x) 0
    rw [FourthHurewicz.lowerThreeSimplexHomotopy_const] at h
    exact h.symm

/-- Send each tetrahedron to its normalized cubical class. This kills boundaries,
and each cubical class has a representative given by a single based tetrahedron. -/
public theorem exists_surjective_homology_to_pi_three :
    ∃ f : (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homology 3) →ₗ[ℤ]
      Additive (HomotopyGroup.Pi 3 X x), Function.Surjective f := by
  let F := chainLift X 3 (fun σ => basedSimplexClass (normalize x σ))
  have hF (σ : SingularSimplex X 3) : F (simplexChain X 3 σ) = basedSimplexClass (normalize x σ) :=
    chainLift_simplex X 3 _ σ
  have hb : F.comp ((singularComplex X).d 4 3).hom = 0 := by
    apply chainMap_ext X 4
    intro σ
    simp only [LinearMap.comp_apply, boundary_simplex, map_sum, map_zsmul, hF, LinearMap.zero_apply]
    exact normalized_boundary x σ
  let f := HigherHurewicz.singularHomologyDesc 3 F (fun b => LinearMap.congr_fun hb b)
  refine ⟨f, fun a => ?_⟩
  obtain ⟨τ, hτ⟩ := basedSimplexClass_surjective 2 x a
  have hz : ((singularComplex X).d 3 2).hom (simplexChain X 3 τ.val) = 0 := by
    rw [boundary_simplex]
    simp [basedSimplex_face, Fin.sum_univ_succ]
  let z := ModuleHomology.mkCycle (singularComplex X) 3 (simplexChain X 3 τ.val) hz
  refine ⟨ModuleHomology.cycleClass (singularComplex X) 3 z, ?_⟩
  exact (HigherHurewicz.singularHomologyDesc_cycleClass 3 F _ z).trans
    ((hF τ.val).trans ((normalize_based x τ).trans hτ))

end Submission.Obl.Sphere__thirdHomotopyCyclic

open Submission.Obl.Sphere__thirdHomotopyCyclic

public theorem Submission.Sphere.thirdHomotopyCyclic :
    ∀ b : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Subsingleton (HomotopyGroup.Pi 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) →
      Subsingleton (HomotopyGroup.Pi 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) →
      IsCyclic (HomotopyGroup.Pi 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) := by
  intro b h₁ h₂
  let S := SphereHomology.UnitSphere 3
  have : PathConnectedSpace S := SphereHomology.unitSphere_pathConnectedSpace 2
  have : Subsingleton (FundamentalGroup S b) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (x := b)).symm.injective.subsingleton
  have : SimplyConnectedSpace S := by
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance, fun y p => ?_⟩
    have : Subsingleton (FundamentalGroup S y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y b).injective.subsingleton
    exact Quotient.exact (congrArg FundamentalGroup.toPath
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦p⟧) 1))
  obtain ⟨f, hf⟩ := exists_surjective_homology_to_pi_three (X := S) b
  let e := SphereHomology.unitSphereHomologyTopEquiv 2
  have : IsAddCyclic (SingularHomology S 3) := e.toAddEquiv.isAddCyclic.mpr inferInstance
  exact isAddCyclic_additive_iff.mp (isAddCyclic_of_surjective f hf)

end
