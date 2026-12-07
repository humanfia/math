-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractiblePairOne.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractibleCoverOne.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ReducedZero.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointReducedZero.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyShift.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyOne.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalSphere.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereRank.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.ContractiblePair
import Submission.DG.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology
import Mathlib.Algebra.Module.Submodule.Equiv
import Submission.DG.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
import Submission.DG.External.CanonicalTopology.Topology.Homology.Homotopy
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractiblePairOne.lean ======
section


/-! # The degree-one part of the same contractible-pair computation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- In a path-connected original ambient space, a contractible subspace
also makes the SAME absolute-to-relative map invertible in degree one. -/
theorem integralAbsoluteToRelative_one_isIso_of_contractible [PathConnectedSpace X]
    (A : Set X) [ContractibleSpace A] :
    IsIso (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 1) := by
  let := integralSingularHomology_subsingleton_of_contractible 1 (by omega) A
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology 1 A)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₂ 1).mono_g (hz.eq_of_src _ _)
  have hi := integralSingularHomologyZeroMap_isIso (singularSubspaceInclusion A)
  have hs := (integralRelativeChainSequence_shortExact A).homology_exact₁ 1 0 (by simp)
  have hδ := hs.mono_g_iff.mp (IsIso.mono_of_iso
    (HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 0))
  have he := ((integralRelativeChainSequence_shortExact A).homology_exact₃ 1 0 (by simp)).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The isomorphism is the actual degree-one quotient-projection map. -/
def integralAbsoluteToRelativeOneIsoOfContractible [PathConnectedSpace X]
    (A : Set X) [ContractibleSpace A] :
    integralSingularHomology 1 X ≅ integralRelativeHomology 1 A :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 1)
    (integralAbsoluteToRelative_one_isIso_of_contractible A)

/-- The original connecting map is injective when its ambient space is
contractible, including the low degree needed for circle homology. -/
theorem integralRelativeConnecting_zero_injective [ContractibleSpace X] (A : Set X) :
    Function.Injective (integralRelativeConnecting 0 A) := by
  let := integralSingularHomology_subsingleton_of_contractible 1 (by omega) X
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology 1 X)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₃ 1 0 (by simp)).mono_g
    (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractiblePairOne.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractibleCoverOne.lean ======
section


/-! # The exact degree-one homology kernel for the original contractible cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Retain the original kernel's integer action for the actual H0 inclusion map. -/
instance integralRelativeZeroKernelModule (A : Set X) :
    Module ℤ (LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A))) :=
  (LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A))).module

/-- For a contractible original ambient space, the SAME connecting map
identifies relative H1 with the actual kernel of the ORIGINAL H0 inclusion map. -/
def integralRelativeConnectingZeroKernelEquiv [ContractibleSpace X] (A : Set X) :
    integralRelativeHomology 1 A ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A)) :=
  (LinearEquiv.ofInjective (integralRelativeConnecting 0 A)
    (integralRelativeConnecting_zero_injective A)).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.exact_iff.mp (integralRelative_exact_subspace 0 A)).symm))

/-- A path-connected space covered by two actual contractible open sets
has ORIGINAL H1 identified with the actual kernel of the inclusion on H0
of the SAME intersection. This completes the low-degree cover computation. -/
def integralHomologyOneContractibleCoverEquiv [PathConnectedSpace X] (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    integralSingularHomology 1 X ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion (subspaceIntersection A B))) :=
  ((integralAbsoluteToRelativeOneIsoOfContractible A).toLinearEquiv.trans
    (integralRelativeOpenExcisionIso 1 A B hA hB hcover).symm.toLinearEquiv).trans
      (integralRelativeConnectingZeroKernelEquiv (subspaceIntersection A B))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ContractibleCoverOne.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ReducedZero.lean ======
section


/-! # Reduced H0 as the kernel of the actual normalized augmentation -/

noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace DifferentialGeometry.Topology

/-- Reduced degree-zero homology uses the actual augmentation kernel. -/
abbrev integralReducedHomologyZero (X : Type u) [TopologicalSpace X] :=
  LinearMap.ker (integralZeroAugmentation (X := X))

instance integralReducedHomologyZeroModule (X : Type u) [TopologicalSpace X] :
    Module ℤ (integralReducedHomologyZero X) := (integralReducedHomologyZero X).module

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

instance integralZeroMapKernelModule (f : C(X, Y)) :
    Module ℤ (LinearMap.ker (integralSingularHomologyMap 0 f)) :=
  (LinearMap.ker (integralSingularHomologyMap 0 f)).module

/-- For a path-connected target, the kernel of the ORIGINAL induced H0
map is exactly the actual augmentation kernel of its source. -/
theorem integralZeroMap_kernel_eq_reduced [PathConnectedSpace Y] (f : C(X, Y)) :
    LinearMap.ker (integralSingularHomologyMap 0 f) = integralReducedHomologyZero X := by
  have h := (integralConnectedZeroAugmentationEquiv (X := Y)).ker_comp
    (integralSingularHomologyMap 0 f)
  rw [integralConnectedZeroAugmentationEquiv_toLinearMap, integralZeroAugmentation_natural] at h
  exact h.symm

/-- The identification retains the same original H0 element. -/
def integralZeroMapKernelReducedEquiv [PathConnectedSpace Y] (f : C(X, Y)) :
    LinearMap.ker (integralSingularHomologyMap 0 f) ≃ₗ[ℤ] integralReducedHomologyZero X :=
  LinearEquiv.ofEq _ _ (integralZeroMap_kernel_eq_reduced f)

/-- An actual homotopy equivalence restricts to an equivalence of the SAME
augmentation kernels, because the original homology map preserves augmentation. -/
def integralReducedZeroHomotopyEquiv (e : X ≃ₕ Y) :
    integralReducedHomologyZero X ≃ₗ[ℤ] integralReducedHomologyZero Y := by
  let h := integralSingularHomologyHomotopyEquiv 0 e
  have he : integralReducedHomologyZero X =
      (integralReducedHomologyZero Y).comap h.toLinearMap := by
    ext a
    change integralZeroAugmentation a = 0 ↔
      integralZeroAugmentation (integralSingularHomologyMap 0 e.toFun a) = 0
    have ha := LinearMap.congr_fun (integralZeroAugmentation_natural e.toFun) a
    exact (congrArg (fun b : ℤ => b = 0) ha.symm).to_iff
  exact (LinearEquiv.ofEq _ _ he).trans (h.ofSubmodule' (integralReducedHomologyZero Y))

/-- On a path-connected space the actual reduced H0 is zero. -/
theorem integralReducedZero_subsingleton [PathConnectedSpace X] :
    Subsingleton (integralReducedHomologyZero X) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  apply (integralConnectedZeroAugmentationEquiv (X := X)).injective
  exact a.property.trans b.property.symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ReducedZero.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointReducedZero.lean ======
section


/-! # The normalized actual reduced H0 of a two-point space -/

noncomputable section

open ContinuousMap Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X]

/-- Actual H0 coordinates indexed by a specified equivalence with two points. -/
def integralZeroTwoCoordinates (e : X ≃ Bool) :
    integralSingularHomology 0 X ≃ₗ[ℤ] (Bool → ℤ) :=
  integralTotallyDisconnectedZeroEquiv.trans
    ((Finsupp.domLCongr e).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ Bool))

/-- The actual original vertex supplies one in its own coordinate. -/
theorem integralZeroTwoCoordinates_vertex (e : X ≃ Bool) (x : X) (b : Bool) :
    integralZeroTwoCoordinates e (integralZeroChainClass (integralVertexChain x)) b =
      if e x = b then 1 else 0 := by
  change (Finsupp.domLCongr (R := ℤ) (M := ℤ) e
    (integralTotallyDisconnectedZeroEquiv (integralZeroChainClass (integralVertexChain x)))) b = _
  rw [integralTotallyDisconnectedZeroEquiv_vertex, Finsupp.domLCongr_single]
  exact Finsupp.single_apply

/-- The actual normalized augmentation is the sum of those two coordinates. -/
theorem integralZeroAugmentation_twoCoordinates (e : X ≃ Bool)
    (a : integralSingularHomology 0 X) :
    integralZeroAugmentation a = integralZeroTwoCoordinates e a false +
      integralZeroTwoCoordinates e a true := by
  let s : (Bool → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ)
  have h : integralZeroAugmentation.comp integralZeroChainClass =
      (s.comp (integralZeroTwoCoordinates e).toLinearMap).comp integralZeroChainClass := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    rw [integralSimplexChain_zero_vertex, integralZeroAugmentation_vertex]
    change 1 = integralZeroTwoCoordinates e
      (integralZeroChainClass (integralVertexChain (TopCat.toSSetObj₀Equiv σ))) false +
        integralZeroTwoCoordinates e
          (integralZeroChainClass (integralVertexChain (TopCat.toSSetObj₀Equiv σ))) true
    rw [integralZeroTwoCoordinates_vertex, integralZeroTwoCoordinates_vertex]
    cases e (TopCat.toSSetObj₀Equiv σ) <;> norm_num
  obtain ⟨c, rfl⟩ := integralZeroChainClass_surjective a
  exact LinearMap.congr_fun h c

/-- The kernel of the sum map is parametrized by (-z,z). -/
def twoCoordinateSumKernelEquiv :
    LinearMap.ker ((LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ) : (Bool → ℤ) →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ where
  toFun a := a.val true
  invFun z := ⟨fun b => if b then z else -z, by change -z + z = 0; exact neg_add_cancel z⟩
  left_inv a := by
    apply Subtype.ext
    funext b
    have h : a.val false + a.val true = 0 := a.property
    cases b
    · change -a.val true = a.val false
      omega
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Original reduced H0 of the actual two-point space is Z; no generator
or augmentation equation is assumed. -/
def integralTwoPointReducedZeroEquiv (e : X ≃ Bool) :
    integralReducedHomologyZero X ≃ₗ[ℤ] ℤ := by
  let s : (Bool → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ)
  have h : integralReducedHomologyZero X =
      (LinearMap.ker s).comap (integralZeroTwoCoordinates e).toLinearMap := by
    ext a
    change integralZeroAugmentation a = 0 ↔
      integralZeroTwoCoordinates e a false + integralZeroTwoCoordinates e a true = 0
    rw [integralZeroAugmentation_twoCoordinates e]
  exact ((LinearEquiv.ofEq _ _ h).trans
    ((integralZeroTwoCoordinates e).ofSubmodule' (LinearMap.ker s))).trans
      twoCoordinateSumKernelEquiv

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoPointReducedZero.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyShift.lean ======
section


/-! # Dimension shift for the original singular homology of a sphere -/

noncomputable section

open CategoryTheory ContinuousMap Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual intersection of the two pole complements is homotopy
 equivalent to the unit sphere in the pole's orthogonal hyperplane. -/
def spherePoleIntersectionHomotopyEquiv (v : sphere (0 : E) 1) :
    subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ ≃ₕ
      sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1 :=
  (sphereDoublePunctureHomeomorph v).toHomotopyEquiv.trans
    (puncturedSpaceSphereHomotopyEquiv _)

/-- Original sphere homology shifts down one degree to the same original
lower-dimensional sphere. The map uses the actual relative connecting
homomorphism, excision, stereographic projection and radial normalization. -/
def integralSphereHomologyShiftEquiv (n : ℕ) (v : sphere (0 : E) 1) :
    integralSingularHomology (n + 2) (sphere (0 : E) 1) ≃ₗ[ℤ]
      integralSingularHomology (n + 1) (sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1) := by
  letI := spherePuncture_contractible v
  letI := spherePuncture_contractible (-v)
  exact (integralHomologyContractibleCoverEquiv n {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)).trans
      (integralSingularHomologyHomotopyEquiv (n + 1) (spherePoleIntersectionHomotopyEquiv v))

/-- Degree one is the actual kernel of the inclusion on H0 of the same
intersection, with no generator or homology computation assumed. -/
def integralSphereHomologyOneKernelEquiv [PathConnectedSpace (sphere (0 : E) 1)]
    (v : sphere (0 : E) 1) :
    integralSingularHomology 1 (sphere (0 : E) 1) ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0
        (singularSubspaceInclusion (subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ))) := by
  letI := spherePuncture_contractible v
  letI := spherePuncture_contractible (-v)
  exact integralHomologyOneContractibleCoverEquiv {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyShift.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyOne.lean ======
section


/-! # The degree-one sphere computation uses actual reduced H0 -/

noncomputable section

open ContinuousMap Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Original H1 of the sphere is original reduced H0 of the lower sphere,
using the same pole charts and the normalized original augmentation. -/
def integralSphereHomologyOneReducedEquiv [PathConnectedSpace (sphere (0 : E) 1)]
    (v : sphere (0 : E) 1) :
    integralSingularHomology 1 (sphere (0 : E) 1) ≃ₗ[ℤ]
      integralReducedHomologyZero (sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1) := by
  letI := spherePuncture_contractible (-v)
  exact ((integralSphereHomologyOneKernelEquiv v).trans
    (integralZeroMapKernelReducedEquiv (singularSubspaceInclusion
      (subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ)))).trans
        (integralReducedZeroHomotopyEquiv (spherePoleIntersectionHomotopyEquiv v))

/-- The required path-connectedness is proved from actual vector-space
rank, rather than included as a sphere-homology hypothesis. -/
theorem unitSphere_pathConnected_of_rank (h : 1 < Module.rank ℝ E) :
    PathConnectedSpace (sphere (0 : E) 1) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 (by norm_num))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereHomologyOne.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalSphere.lean ======
section


/-! # The actual unit sphere of a one-dimensional real inner product space -/

noncomputable section

open Set Metric Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In dimension one, the actual unit sphere consists precisely of the
specified unit vector and its antipode. -/
theorem oneDimUnitSphere_eq_or_antipode (hd : finrank ℝ E = 1)
    (v x : sphere (0 : E) 1) : x = v ∨ x = -v := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hd
  have hv : (v : E) ≠ 0 := by
    intro h
    have hn := norm_eq_of_mem_sphere v
    rw [h, norm_zero] at hn
    norm_num at hn
  have hspan : ℝ ∙ (v : E) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton hv).trans hd.symm)
  have hx : (x : E) ∈ ℝ ∙ (v : E) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  have hn : |r| = 1 := by
    have h := congrArg norm hr
    simpa [norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere x, Real.norm_eq_abs] using h
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn with h | h
  · left
    apply Subtype.ext
    simpa [h] using hr.symm
  · right
    apply Subtype.ext
    simpa [h] using hr.symm

/-- A concrete two-point parametrization of that original sphere. -/
def oneDimUnitSphereEquivBool (hd : finrank ℝ E = 1) (v : sphere (0 : E) 1) :
    sphere (0 : E) 1 ≃ Bool := (Equiv.ofBijective (fun b : Bool => if b then -v else v) (by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [unitSphere_ne_antipode v, (unitSphere_ne_antipode v).symm]
  · intro x
    rcases oneDimUnitSphere_eq_or_antipode hd v x with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩)).symm

/-- This actual sphere is finite; its inherited Hausdorff topology is therefore discrete. -/
theorem oneDimUnitSphere_finite (hd : finrank ℝ E = 1) (v : sphere (0 : E) 1) :
    Finite (sphere (0 : E) 1) := Finite.of_equiv Bool (oneDimUnitSphereEquivBool hd v).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OneDimensionalSphere.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereRank.lean ======
section


/-! # Finite-dimensional sphere prerequisites on the actual vector spaces -/

noncomputable section

open Set Metric Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]

/-- Positive actual dimension supplies an actual unit vector. -/
def unitSpherePointOfFinrankPos (h : 0 < finrank ℝ E) : sphere (0 : E) 1 := by
  letI := Module.nontrivial_of_finrank_pos h
  exact ⟨(NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr (by norm_num) |>.choose,
    (NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr (by norm_num) |>.choose_spec⟩

/-- The actual reduced H0 of a zero-sphere is Z, with a proved two-point
model and the normalized original augmentation. -/
def integralZeroSphereReducedEquiv (hd : finrank ℝ E = 1) :
    integralReducedHomologyZero (sphere (0 : E) 1) ≃ₗ[ℤ] ℤ := by
  let v := unitSpherePointOfFinrankPos (E := E) (by omega)
  letI := oneDimUnitSphere_finite hd v
  exact integralTwoPointReducedZeroEquiv (oneDimUnitSphereEquivBool hd v)

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Passing to the actual pole hyperplane lowers dimension by exactly one. -/
theorem unitSpherePoleHyperplane_finrank (n : ℕ) (hd : finrank ℝ E = n + 1)
    (v : sphere (0 : E) 1) : finrank ℝ (ℝ ∙ (v : E))ᗮ = n := by
  let : Fact (finrank ℝ E = n + 1) := ⟨hd⟩
  apply Submodule.finrank_orthogonal_span_singleton
  intro h
  have hn := norm_eq_of_mem_sphere v
  rw [h, norm_zero] at hn
  norm_num at hn

/-- Dimension at least two supplies actual sphere path-connectedness. -/
theorem unitSphere_pathConnected_of_finrank (hd : 1 < finrank ℝ E) :
    PathConnectedSpace (sphere (0 : E) 1) := by
  apply unitSphere_pathConnected_of_rank
  rw [← finrank_eq_rank ℝ E]
  exact_mod_cast hd

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SphereRank.lean ======
