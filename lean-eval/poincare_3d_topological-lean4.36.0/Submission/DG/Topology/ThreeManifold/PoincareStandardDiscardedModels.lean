-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/SphericalSpaceFormProjective.lean, DifferentialGeometry/Topology/ThreeManifold/PoincareStandardDiscardedModels.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.ThreeManifold.PoincareStandard
import Submission.DG.Topology.ThreeManifold.PoincareStandardClassification
import Submission.DG.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import Submission.DG.Topology.ThreeManifold.PoincareStandardDiscarded

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SphericalSpaceFormProjective.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

private abbrev ProjectiveSphereSpace := EuclideanSpace ℝ (Fin 4)
private abbrev ProjectiveSphereThree := Metric.sphere (0 : ProjectiveSphereSpace) 1

private noncomputable def antipodalIsometry :
    ProjectiveSphereSpace ≃ₗᵢ[ℝ] ProjectiveSphereSpace :=
  LinearIsometryEquiv.neg ℝ

private theorem antipodalIsometry_mul_self : antipodalIsometry * antipodalIsometry = 1 := by
  refine LinearIsometryEquiv.ext fun v => ?_
  simp [antipodalIsometry, LinearIsometryEquiv.coe_neg]

private theorem antipodalIsometry_inv : antipodalIsometry⁻¹ = antipodalIsometry := by
  rw [inv_eq_iff_mul_eq_one]
  exact antipodalIsometry_mul_self

private theorem antipodalIsometry_fixed_point_free (x : ProjectiveSphereThree) :
    DifferentialGeometry.Geometry.sphereDiffeo (n := 3) antipodalIsometry x ≠ x := by
  intro h
  have hx : -(x : ProjectiveSphereSpace) = (x : ProjectiveSphereSpace) := by
    have hval := congrArg (fun z : ProjectiveSphereThree => (z : ProjectiveSphereSpace)) h
    simpa [antipodalIsometry, LinearIsometryEquiv.coe_neg] using hval
  exact ne_neg_of_mem_unit_sphere ℝ x (Subtype.ext hx.symm)

private theorem antipodalIsometry_ne_one : antipodalIsometry ≠ 1 := by
  intro h
  have hx := antipodalIsometry_fixed_point_free
    (⟨EuclideanSpace.single 0 1, by simp⟩ : ProjectiveSphereThree)
  rw [h] at hx
  exact hx (Subtype.ext (by simp))

namespace SphericalSpaceFormGroup

noncomputable def antipodal : SphericalSpaceFormGroup where
  group :=
    { carrier := {g | g = 1 ∨ g = antipodalIsometry}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl (one_mul 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · exact Or.inl antipodalIsometry_mul_self
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl
        · exact Or.inl inv_one
        · exact Or.inr antipodalIsometry_inv }
  finite := by
    have hfin : ({g : ProjectiveSphereSpace ≃ₗᵢ[ℝ] ProjectiveSphereSpace |
        g = 1 ∨ g = antipodalIsometry} : Set _).Finite := by
      rw [show {g : ProjectiveSphereSpace ≃ₗᵢ[ℝ] ProjectiveSphereSpace |
          g = 1 ∨ g = antipodalIsometry} = insert antipodalIsometry {1} by
        ext g
        simp [or_comm]]
      exact (Set.finite_singleton 1).insert antipodalIsometry
    exact hfin.to_subtype
  positive := by
    intro γ
    rcases γ.2 with h | h
    · rw [h]
      exact DifferentialGeometry.Geometry.sphereDiffeo_preservesOrientation_of_det_eq_one _
        (by
          change LinearMap.det (1 : ProjectiveSphereSpace →ₗ[ℝ] ProjectiveSphereSpace) = 1
          exact LinearMap.det_id)
    · rw [h]
      exact DifferentialGeometry.Geometry.sphereDiffeo_preservesOrientation_of_fixed_point_free _
        antipodalIsometry_fixed_point_free
  free := by
    intro γ x hx
    rcases γ.2 with h | h
    · exact Subtype.ext h
    · rw [h] at hx
      exact absurd hx (antipodalIsometry_fixed_point_free x)

theorem not_subsingleton_antipodal_group : ¬ Subsingleton ↥antipodal.group := by
  intro h
  refine antipodalIsometry_ne_one (congrArg Subtype.val (h.elim
    (⟨antipodalIsometry, Or.inr rfl⟩ : ↥antipodal.group) 1))

theorem not_subsingleton_fundamentalGroup_antipodal (p : antipodal.manifold.Carrier) :
    ¬ Subsingleton (FundamentalGroup antipodal.manifold.Carrier p) := fun h =>
  not_subsingleton_antipodal_group
    (@Equiv.subsingleton _ _ (fundamentalGroupManifoldEquiv antipodal p).symm h)

theorem isStandardFactor_antipodal : isStandardFactor antipodal.manifold :=
  isStandardFactor_spherical antipodal

theorem exists_isStandardFactor_not_subsingleton_group :
    ∃ G : SphericalSpaceFormGroup, ¬ Subsingleton ↥G.group ∧ isStandardFactor G.manifold :=
  ⟨antipodal, not_subsingleton_antipodal_group, isStandardFactor_antipodal⟩

theorem exists_isStandardFactor_nonsimplyConnected :
    ∃ N : ConnectedClosedOrientedManifold.{0} 3, isStandardFactor N ∧
      ∀ p : N.Carrier, ¬ Subsingleton (FundamentalGroup N.Carrier p) :=
  ⟨antipodal.manifold, isStandardFactor_antipodal,
    not_subsingleton_fundamentalGroup_antipodal⟩

theorem isPoincareStandard_antipodal :
    isPoincareStandard antipodal.manifold.Carrier :=
  isPoincareStandard_of_standard_factor antipodal.manifold isStandardFactor_antipodal

theorem isPoincareStandard_connectedSum_antipodal :
    isPoincareStandard (connectedSum antipodal.manifold antipodal.manifold).Carrier :=
  isPoincareStandard_connectedSum_of_standardFactor antipodal.manifold antipodal.manifold
    isStandardFactor_antipodal isStandardFactor_antipodal

theorem nonempty_connectedSum_antipodal :
    Nonempty (connectedSum antipodal.manifold antipodal.manifold).Carrier :=
  inferInstance

end SphericalSpaceFormGroup

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SphericalSpaceFormProjective.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardDiscardedModels.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

def projectiveThreeSpaceLift : ConnectedClosedOrientedManifold.{u} 3 :=
  ConnectedClosedOrientedManifold.ulift.{0, u} SphericalSpaceFormGroup.antipodal.manifold

theorem isStandardFactor_projectiveThreeSpaceLift :
    isStandardFactor projectiveThreeSpaceLift.{u} :=
  Or.inl ⟨SphericalSpaceFormGroup.antipodal,
    ⟨(ClosedOrientedManifold.uliftOrientedDiffeomorph
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold).symm⟩⟩

theorem isPoincareStandard_projectiveThreeSpaceLift :
    isPoincareStandard projectiveThreeSpaceLift.{u}.Carrier :=
  isPoincareStandard_of_standard_factor projectiveThreeSpaceLift.{u}
    isStandardFactor_projectiveThreeSpaceLift

theorem nonempty_projectiveThreeSpaceLift :
    Nonempty projectiveThreeSpaceLift.{u}.Carrier := inferInstance

def isProjectiveThreeSpaceConnectedSum
    (M : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
    (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).toClosedOrientedManifold)

theorem isPoincareStandard_of_isProjectiveThreeSpaceConnectedSum
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (h : isProjectiveThreeSpaceConnectedSum M) : isPoincareStandard M.Carrier := by
  obtain ⟨ρ⟩ := h
  exact isPoincareStandard_of_diffeomorph ρ.1
    (isPoincareStandard_connectedSum_of_standardFactor projectiveThreeSpaceLift
      projectiveThreeSpaceLift isStandardFactor_projectiveThreeSpaceLift
      isStandardFactor_projectiveThreeSpaceLift)

theorem isProjectiveThreeSpaceConnectedSum_self :
    isProjectiveThreeSpaceConnectedSum
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}) :=
  ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩

theorem nonempty_connectedSum_projectiveThreeSpaceLift :
    Nonempty (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier := inferInstance

theorem isPoincareStandard_connectedSum_projectiveThreeSpaceLift :
    isPoincareStandard (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier :=
  isPoincareStandard_of_isProjectiveThreeSpaceConnectedSum
    isProjectiveThreeSpaceConnectedSum_self

def ClosedOrientedManifold.componentwiseStandardFactorOrProjectiveThreeSpaceSum
    (D : ClosedOrientedManifold.{u} 3) : Prop :=
  ∀ C : ConnectedComponents D.Carrier,
    isStandardFactor (D.component C) ∨
      isProjectiveThreeSpaceConnectedSum (D.component C)

theorem componentwise_isPoincareStandard_of_componentwiseStandardFactorOrProjectiveThreeSpaceSum
    (D : ClosedOrientedManifold.{u} 3)
    (h : D.componentwiseStandardFactorOrProjectiveThreeSpaceSum) :
    ∀ C : ConnectedComponents D.Carrier, isPoincareStandard (D.component C).Carrier := by
  intro C
  rcases h C with h | h
  · exact isPoincareStandard_of_standard_factor (D.component C) h
  · exact isPoincareStandard_of_isProjectiveThreeSpaceConnectedSum h

theorem componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactorOrProjectiveThreeSpaceSum
    (D : ClosedOrientedManifold.{u} 3)
    (h : D.componentwiseStandardFactorOrProjectiveThreeSpaceSum) :
    D.componentwiseConnectedSumStandardFactor := by
  intro C
  rcases h C with h | h
  · exact ⟨[D.component C], by simpa using h, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  · obtain ⟨ρ⟩ := h
    refine ⟨[projectiveThreeSpaceLift.{u}, projectiveThreeSpaceLift.{u}], ?_, ?_⟩
    · intro F hF
      rw [List.mem_cons, List.mem_cons, List.mem_nil_iff] at hF
      rcases hF with rfl | rfl | hF
      · exact isStandardFactor_projectiveThreeSpaceLift
      · exact isStandardFactor_projectiveThreeSpaceLift
      · exact absurd hF (by simp)
    · exact ⟨ρ⟩

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3}

theorem poincareControlled_of_componentwiseStandardFactorOrProjectiveThreeSpaceSum
    (E : SphericalCutCapTransition M Q)
    (h : E.discarded.componentwiseStandardFactorOrProjectiveThreeSpaceSum) :
    E.poincareControlled :=
  E.poincareControlled_of_componentwiseConnectedSumStandardFactor
    (componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactorOrProjectiveThreeSpaceSum
      E.discarded h)

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardDiscardedModels.lean ======
