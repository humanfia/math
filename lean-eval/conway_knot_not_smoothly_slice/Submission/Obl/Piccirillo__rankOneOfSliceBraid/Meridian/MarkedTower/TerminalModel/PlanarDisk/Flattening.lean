-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/Flattening.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/Flattening.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/Flattening.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/Flattening.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.AffinePieces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.ModelRealization
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.PlanarPieces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.IntrinsicCloseCellwiseExtension
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common

noncomputable section


section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.IntrinsicTwoComplex

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:15-22, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- A planar model with a finite affine parametrization of its image. -/
structure PlanarModel (D : Set E) where
  complex : PlaneComplex
  pure : complex.IsPure2
  equiv : complex.support ≃ₜ D
  param : Plane → E
  param_eq : ∀ x : complex.support, param x.1 = (equiv x).1
  piecewise : PiecewiseAffineOn 3 complex.support param

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace PlanarModel
variable {D : Set E} (M : PlanarModel D)
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.IntrinsicTwoComplex

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.injOn, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:28-33, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma injOn : InjOn M.param M.complex.support := by
  intro x hx y hy hxy
  have he : M.equiv ⟨x, hx⟩ = M.equiv ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa only [← M.param_eq] using hxy
  exact congrArg Subtype.val (M.equiv.injective he)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.image_eq, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:35-45, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma image_eq : M.param '' M.complex.support = D := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [M.param_eq ⟨x, hx⟩]
    exact (M.equiv ⟨x, hx⟩).2
  · intro hy
    let x := M.equiv.symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [M.param_eq x]
    exact congrArg Subtype.val (M.equiv.apply_symm_apply ⟨y, hy⟩)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:47-48, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
noncomputable def inverse (y : E) : Plane :=
  by classical exact if hy : y ∈ D then (M.equiv.symm ⟨y, hy⟩).1 else 0


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_apply, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:50-59, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_apply {x : Plane} (hx : x ∈ M.complex.support) :
    M.inverse (M.param x) = x := by
  classical
  have hp : M.param x ∈ D := by
    rw [M.param_eq ⟨x, hx⟩]
    exact (M.equiv ⟨x, hx⟩).2
  rw [inverse, dite_eq_left hp]
  have he : (⟨M.param x, hp⟩ : D) = M.equiv ⟨x, hx⟩ :=
    Subtype.ext (M.param_eq ⟨x, hx⟩)
  rw [he, M.equiv.symm_apply_apply]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.PlanarModel.inverse_piecewise, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:61-63, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] | namespace PlanarModel | variable {D : Set E} (M : PlanarModel D)
lemma inverse_piecewise : PiecewiseAffineOn 3 D M.inverse := by
  have h := M.piecewise.inverse M.injOn (fun x hx => M.inverse_apply hx)
  simpa only [M.image_eq] using h

end PlanarModel
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.IntrinsicTwoComplex

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.exists_planar_model, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Flattening.lean:67-119, lib 73afa41051ce.
--   where it stands there: open Set | open LeanEval.Topology.ClassificationOfSurfaces.Moise | open LeanEval.Topology.ClassificationOfSurfaces.Moise.IntrinsicTwoComplex | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Retain the affine certificates in the intrinsic planar filling construction. -/
theorem exists_planar_model {K : IntrinsicTwoComplex} (R : AffineRealization K E)
    {h : K.realization → Plane} (hcont : Continuous h) (hinj : Function.Injective h) :
    Nonempty (PlanarModel R.support) := by
  classical
  obtain ⟨r, hr, hsep⟩ := K.exists_uniform_vertex_face_separation hcont hinj
  obtain ⟨D⟩ := K.exists_vertexDiskControl hcont hinj
  obtain ⟨C⟩ := K.exists_centralTubeControl hcont hinj D
  obtain ⟨A⟩ := K.exists_closeGraphApproximation
    (hcont := hcont) (hinj := hinj) (D := D) (C := C) hr
  have hv : A.VerticesAvoidClosedRegions :=
    A.verticesAvoidClosedRegions_of_close hr hsep A.close
  have hi : Function.Injective A.closeCellwiseMap :=
    A.injective_closeCellwiseMap (A.graphAvoidsInteriors_of_verticesAvoid hv)
  let ef : K.realization ≃ₜ range A.closeCellwiseMap :=
    (A.closeCellwiseMap_isEmbedding hv).toHomeomorph
  obtain ⟨L, hL, hLp⟩ := A.exists_targetComplex
  let e : L.support ≃ₜ K.realization := (Homeomorph.setCongr hL).trans ef.symm
  have he (p : L.support) : A.closeCellwiseMap (e p) = p.1 := by
    exact congrArg Subtype.val (ef.apply_symm_apply ((Homeomorph.setCongr hL) p))
  let q : Plane → E := fun p => if hp : p ∈ L.support then R.eval (e ⟨p, hp⟩).1 else 0
  have hq (p : L.support) : q p.1 = R.eval (e p).1 := by simp only [q, dite_eq_left p.2]
  have hpiece (t : K.Face) : PiecewiseAffineOn 3 (A.imagePolygon t).closedRegion q := by
    let F := A.faceFilling t
    let cert := Classical.choice F.certificate
    let B : Plane →ᵃ[ℝ] E := R.eval.comp (K.facePlaneInverseAffine t)
    apply ((finitePL_inverse_piecewise cert).comp_affine B).congr
    intro p hp
    have hp0 : cert.inverseOn p ∈ standardFaceRegion := cert.inverseOn_mem hp
    let z := (K.facePlaneHomeomorph t).symm ⟨cert.inverseOn p, hp0⟩
    have hz : A.closeCellwiseMap z.1 = p := by
      rw [A.closeCellwiseMap_eqOn_face t z.1 z.2]
      change F.map (K.facePlaneHomeomorph t z).1 = p
      rw [show K.facePlaneHomeomorph t z = ⟨cert.inverseOn p, hp0⟩ from
        (K.facePlaneHomeomorph t).apply_symm_apply _]
      exact cert.apply_inverseOn hp
    have hpL : p ∈ L.support := by
      rw [hL]
      exact ⟨z.1, hz⟩
    have hez : e ⟨p, hpL⟩ = z.1 := hi ((he ⟨p, hpL⟩).trans hz.symm)
    rw [show q p = R.eval (e ⟨p, hpL⟩).1 from hq ⟨p, hpL⟩, hez]
    change R.eval z.1.1 = R.eval (K.facePlaneInverseAffine t (cert.inverseOn p))
    rw [K.facePlaneHomeomorph_symm_val t ⟨cert.inverseOn p, hp0⟩]
  have hqp : PiecewiseAffineOn 3 L.support q := by
    have hall := PiecewiseAffineOn.finite_union (fun t : K.Face => (A.imagePolygon t).closedRegion) hpiece
    simpa only [← A.range_closeCellwiseMap, ← hL] using hall
  exact ⟨{
    complex := L
    pure := hLp
    equiv := e.trans R.homeomorph
    param := q
    param_eq := hq
    piecewise := hqp }⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
