-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroChainClasses.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroHomologyMaps.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.PathChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexMaps

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroChainClasses.lean ======
section


/-! # Original zero-chain representatives and their actual homology classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Retain the ORIGINAL kernel's integer action on actual zero-cycles. -/
instance integralZeroCyclesModule : Module ℤ (LinearMap.ker ((integralSingularChains X).sc 0).g.hom) :=
  (LinearMap.ker ((integralSingularChains X).sc 0).g.hom).module

/-- Every original zero-chain is a cycle for the actual degree-zero differential. -/
def integralZeroCycleInclusion : (integralSingularChains X).X 0 →ₗ[ℤ]
    LinearMap.ker ((integralSingularChains X).sc 0).g.hom :=
  (LinearMap.id : (integralSingularChains X).X 0 →ₗ[ℤ] (integralSingularChains X).X 0).codRestrict
    (LinearMap.ker ((integralSingularChains X).sc 0).g.hom) (fun c => by
    change (integralSingularChains X).d 0 ((ComplexShape.down ℕ).next 0) c = 0
    rw [ChainComplex.next_nat_zero, (integralSingularChains X).shape 0 0 (by simp)]
    rfl)

/-- The original homology class of an actual zero-chain. -/
def integralZeroChainClass : (integralSingularChains X).X 0 →ₗ[ℤ] integralSingularHomology 0 X :=
  (moduleHomologyClass ((integralSingularChains X).sc 0)).comp integralZeroCycleInclusion

/-- Every element of ORIGINAL H0 is represented by an original zero-chain. -/
theorem integralZeroChainClass_surjective : Function.Surjective (integralZeroChainClass (X := X)) := by
  intro a
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 0) a
  exact ⟨c.val, hc⟩

/-- A zero-chain class vanishes exactly when the SAME chain is an actual boundary. -/
theorem integralZeroChainClass_eq_zero_iff (c : (integralSingularChains X).X 0) :
    integralZeroChainClass c = 0 ↔ ∃ b : (integralSingularChains X).X 1,
      (integralSingularChains X).d 1 0 b = c := by
  have h := moduleHomologyClass_eq_zero_iff ((integralSingularChains X).sc 0) (integralZeroCycleInclusion c)
  change (integralZeroChainClass c = 0 ↔ ∃ b : (integralSingularChains X).X ((ComplexShape.down ℕ).prev 0),
    (integralSingularChains X).d ((ComplexShape.down ℕ).prev 0) 0 b = c) at h
  exact h.trans (congrArg (fun i => ∃ b : (integralSingularChains X).X i,
    (integralSingularChains X).d i 0 b = c) (ChainComplex.prev ℕ 0)).to_iff

/-- Equality of actual zero-chain classes is equality modulo SAME original boundaries. -/
theorem integralZeroChainClass_eq_iff (c d : (integralSingularChains X).X 0) :
    integralZeroChainClass c = integralZeroChainClass d ↔ ∃ b : (integralSingularChains X).X 1,
      (integralSingularChains X).d 1 0 b = c - d := by
  rw [← sub_eq_zero, ← map_sub, integralZeroChainClass_eq_zero_iff]

/-- The ORIGINAL induced H0 map sends a zero-chain class to the class
of the SAME original image chain. -/
theorem integralZeroChainClass_map (f : C(X, Y)) (c : (integralSingularChains X).X 0) :
    integralSingularHomologyMap 0 f (integralZeroChainClass c) =
      integralZeroChainClass ((integralSingularChainMap f).f 0 c) :=
  moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 0).map
      (integralSingularChainMap f)) (integralZeroCycleInclusion c)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroChainClasses.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroHomologyMaps.lean ======
section


/-! # Actual H0 maps depend only on the original path components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every original zero-simplex is the vertex at its SAME actual point. -/
theorem integralSimplexChain_zero_vertex (σ : integralSingularSimplex 0 X) :
    integralSimplexChain 0 σ = integralVertexChain (TopCat.toSSetObj₀Equiv σ) := by
  unfold integralVertexChain
  rw [Equiv.symm_apply_apply]

/-- The original chain map takes a vertex to the vertex at its SAME image point. -/
theorem integralVertexChain_map (f : C(X, Y)) (x : X) :
    (integralSingularChainMap f).f 0 (integralVertexChain x) = integralVertexChain (f x) := by
  unfold integralVertexChain
  rw [integralSimplexChain_map]
  rfl

/-- Joined original points have equal actual H0 classes, using their
SAME original path as the bounding one-chain. -/
theorem integralZeroVertexClass_eq_of_joined {x y : X} (h : Joined x y) :
    integralZeroChainClass (integralVertexChain x) = integralZeroChainClass (integralVertexChain y) := by
  obtain ⟨p⟩ := h
  exact ((integralZeroChainClass_eq_iff (integralVertexChain y) (integralVertexChain x)).mpr
    ⟨integralPathChain p, integralPathChain_boundary p⟩).symm

/-- Two actual continuous maps induce the SAME original H0 map whenever
their values at each original point lie in the same path component.
No jointly continuous homotopy is assumed. -/
theorem integralSingularHomologyMap_zero_eq_of_joined (f g : C(X, Y))
    (h : ∀ x, Joined (f x) (g x)) : integralSingularHomologyMap 0 f = integralSingularHomologyMap 0 g := by
  have he : (integralSingularHomologyMap 0 f).comp integralZeroChainClass =
      (integralSingularHomologyMap 0 g).comp integralZeroChainClass := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    rw [integralSimplexChain_zero_vertex, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    exact integralZeroVertexClass_eq_of_joined (h _)
  apply LinearMap.ext
  intro a
  obtain ⟨c, rfl⟩ := integralZeroChainClass_surjective a
  exact LinearMap.congr_fun he c

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ZeroHomologyMaps.lean ======
