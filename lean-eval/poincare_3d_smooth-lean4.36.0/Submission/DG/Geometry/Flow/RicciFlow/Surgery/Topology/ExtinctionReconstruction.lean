-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/PoincareStandardComponentTransport.lean, DifferentialGeometry/Topology/ThreeManifold/CappedPoincareStandard.lean, DifferentialGeometry/Topology/ThreeManifold/UncappingCover.lean, DifferentialGeometry/Topology/ThreeManifold/UncappingSmoothStructure.lean, DifferentialGeometry/Topology/ThreeManifold/CapComponentDiffeomorph.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapConnectedSumSmooth.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapPoincareStandard.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionReconstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.CutCapCappedPresentationRealization
import Submission.DG.Topology.ThreeManifold.PoincareStandard
import Submission.DG.Topology.ThreeManifold.PoincareStandardSumClosure
import Submission.DG.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure
import Submission.DG.Topology.ThreeManifold.UncappingLocalMap
import Submission.DG.Topology.ThreeManifold.UncappingSeam
import Submission.DG.Topology.ThreeManifold.SmoothUncapping
import Submission.DG.Topology.Handle.Manifold
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Coordinates
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Topology.ThreeManifold.PairedBallAllSeam
import Submission.DG.Topology.ThreeManifold.CapComponentQuotient
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas.Interior
import Submission.DG.Topology.Manifold.Diffeomorph.Sigma
import Submission.DG.Topology.ThreeManifold.UncappingProjectionInterior
import Submission.DG.Topology.ThreeManifold.PairedBallFinite
import Submission.DG.Topology.ThreeManifold.PoincareStandardUnion
import Submission.DG.Topology.ThreeManifold.PoincareStandardComponentwise
import Submission.DG.Topology.ThreeManifold.PoincareStandardClassification
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardComponentTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ClosedOrientedManifold

universe u
variable {M N : ClosedOrientedManifold.{u} 3}

theorem componentwise_isPoincareStandard_iff_of_diffeomorph
    (e : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier) :
    (∀ C : ConnectedComponents M.Carrier, isPoincareStandard (M.component C).Carrier) ↔
      ∀ C : ConnectedComponents N.Carrier, isPoincareStandard (N.component C).Carrier := by
  constructor
  · intro h C
    exact isPoincareStandard_of_diffeomorph (diffeomorphComponent e.symm C) (h _)
  · intro h C
    exact isPoincareStandard_of_diffeomorph (diffeomorphComponent e C) (h _)

end DifferentialGeometry.Topology.ClosedOrientedManifold
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardComponentTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CappedPoincareStandard.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem isOrientedPoincareStandard_capComponent
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isOrientedPoincareStandard (Q.component K).toClosedOrientedManifold)
    (hdiscard : ∀ K : ConnectedComponents E.discarded.Carrier,
      isOrientedPoincareStandard (E.discarded.component K).toClosedOrientedManifold)
    (K : ConnectedComponents E.capped.Carrier) :
    isOrientedPoincareStandard (E.capped.component K).toClosedOrientedManifold := by
  let e : ClosedOrientedManifold.OrientedDiffeomorph E.capped
      (ClosedOrientedManifold.sum Q E.discarded) :=
    ⟨E.presentation, E.presentation_preservesOrientation⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  let F := e.component (ConnectedComponents.mk x)
  apply isOrientedPoincareStandard_of_orientedDiffeomorph F
  have hcomponent : e.val.continuous.connectedComponentsMap (ConnectedComponents.mk x) =
      ConnectedComponents.mk (E.presentation x) := Continuous.connectedComponentsMap_mk _ _
  rw [hcomponent]
  cases hy : E.presentation x with
  | inl q =>
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      (ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph (X := Q) (Y := E.discarded) q)
      (hnext (ConnectedComponents.mk q))
  | inr d =>
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      (ClosedOrientedManifold.sumComponentInrOrientedDiffeomorph (X := Q) (Y := E.discarded) d)
      (hdiscard (ConnectedComponents.mk d))

theorem isOrientedPoincareStandard_capComponent_of_poincareControlled
    (hctrl : E.poincareControlled)
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isPoincareStandard (Q.component K).Carrier)
    (K : ConnectedComponents E.capped.Carrier) :
    isOrientedPoincareStandard (E.capped.component K).toClosedOrientedManifold :=
  E.isOrientedPoincareStandard_capComponent
    (fun K => poincareStandardOrientationRefinement_holds (Q.component K) (hnext K))
    (fun K => poincareStandardOrientationRefinement_holds (E.discarded.component K) (hctrl K)) K

theorem isOrientedPoincareStandard_capComponent_finiteConnectedSum
    (hnext : ∀ K : ConnectedComponents Q.Carrier,
      isOrientedPoincareStandard (Q.component K).toClosedOrientedManifold)
    (hdiscard : ∀ K : ConnectedComponents E.discarded.Carrier,
      isOrientedPoincareStandard (E.discarded.component K).toClosedOrientedManifold)
    (L : List (ConnectedComponents E.capped.Carrier)) (k : ℕ) :
    isOrientedPoincareStandard
      (finiteConnectedSum (L.map E.capped.component ++
        List.replicate k (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold := by
  apply isOrientedPoincareStandardSumClosed_holds
  intro F hF
  rcases List.mem_append.mp hF with hF | hF
  · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hF
    exact E.isOrientedPoincareStandard_capComponent hnext hdiscard K
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hF
    apply isOrientedPoincareStandard_of_standard_factor
    apply isStandardFactor_of_isSphereTwoTimesCircleFactor
    obtain ⟨f, hf⟩ := isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift
    let U := (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, u}
      sphereTwoTimesCircleLift.toClosedOrientedManifold).symm
    exact ⟨U.val.trans f, Diffeomorph.preservesOrientation_trans U.property hf⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CappedPoincareStandard.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/UncappingCover.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem capAnnulusMap_mem_uncappingInterior (b : T.Boundary) (q : Annulus)
    (hq : 1 / 4 < q.2.val) : C.capAnnulusMap b q ∈ C.uncappingInterior := by
  let x : ClosedCell 3 := ⟨q.2.val • q.1.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
      norm_eq_of_mem_sphere, mul_one]
    exact q.2.property.2⟩
  have hx : 1 / 4 < ‖x.val‖ := by
    change 1 / 4 < ‖q.2.val • q.1.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
      norm_eq_of_mem_sphere, mul_one]
    exact hq
  exact C.cap_comp_homeomorph_notMem_iUnion_capBallChart_closedBall b
    (Homeomorph.refl (ClosedCell 3)) (fun _ _ => rfl) x hx

theorem uncappingQuotient_covered_by_interior_and_seam (q : C.UncappingQuotient) :
    (∃ y : C.uncappingInterior,
      C.uncappingProjection (C.uncappingInteriorInclusion y) = q) ∨
    ∃ (a : T.Index) (z : Sphere), C.uncappingSeam a
      (z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩) = q := by
  induction q using Quot.inductionOn with
  | h q =>
    induction q using Quot.inductionOn with
    | h q =>
      cases q with
      | inr x =>
        obtain ⟨x, hx⟩ := x.property
        left
        refine ⟨⟨C.coreInclusion x, C.coreInclusion_mem_uncappingInterior x⟩, ?_⟩
        rw [C.uncappingProjection_of_eq_coreInclusion x _ rfl]
        apply congrArg (Quot.mk C.innerCapRelation)
        apply congrArg (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
          C.capAnnuliAttachingMap)
        exact Subtype.ext hx
      | inl q =>
        obtain ⟨⟨a, side⟩, z, r⟩ := q
        by_cases hr : r.val = 1 / 4
        · right
          refine ⟨a, -z, ?_⟩
          have hr' : r = (⟨1 / 4, by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := Subtype.ext hr
          subst r
          cases side
          · simpa only [neg_neg, add_zero, adjunctionCell, adjunctionMk] using C.uncappingSeam_of_nonneg a
              (-z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩)
              (by norm_num)
          · simpa only [neg_neg, sub_zero, adjunctionCell, adjunctionMk] using C.uncappingSeam_of_nonpos a
              (-z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩)
              (by norm_num)
        · left
          have hlt : 1 / 4 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
          let y : C.uncappingInterior :=
            ⟨C.capAnnulusMap (a, side) (z, r), C.capAnnulusMap_mem_uncappingInterior (a, side) (z, r) hlt⟩
          exact ⟨y, C.uncappingProjection_annulus (a, side) (z, r) (C.uncappingInteriorInclusion y) rfl⟩

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/UncappingCover.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/UncappingSmoothStructure.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def uncappingInteriorProjection : C(C.uncappingInterior,C.UncappingQuotient) :=
  ⟨C.uncappingProjection ∘ C.uncappingInteriorInclusion,
    C.uncappingProjection.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem exists_uncapping_smooth_structure :
    ∃ charts : ChartedSpace E3 C.UncappingQuotient,
      let _ := charts
      ∃ _ : IsManifold (𝓡 3) ∞ C.UncappingQuotient,
        ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ M.Carrier,
          (∀ x : T.core, D (Quot.mk C.innerCapRelation
            (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
              (C.coreImageHomeomorph x))) = x.val) ∧
          IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection ∧
          ∀ (a : T.Index) (z : S2),
            IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
              (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)) := by
  obtain ⟨H,hcore,hinterior,hseam⟩ := C.exists_uncapping_homeomorph_localDiffeomorph
  let charts : ChartedSpace E3 C.UncappingQuotient := Handle.chartedSpaceOfHomeomorph H
  let _ := charts
  let smooth : IsManifold (𝓡 3) ∞ C.UncappingQuotient := Handle.isManifoldOfHomeomorph (𝓡 3) H
  let _ := smooth
  let D : C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ M.Carrier :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := Handle.contMDiff_homeomorph_of_chartedSpaceOfHomeomorph H (𝓡 3) ∞
      contMDiff_invFun := Handle.contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph H (𝓡 3) ∞ }
  refine ⟨charts,smooth,D,hcore,?_,?_⟩
  · intro y
    have h := (hinterior y).comp (𝓡 3) C.UncappingQuotient (D.symm.isLocalDiffeomorph (C.uncappingInteriorMap H y))
    have heq : D.symm ∘ C.uncappingInteriorMap H = C.uncappingInteriorProjection := by
      funext x
      change D.symm (D (C.uncappingInteriorProjection x)) = C.uncappingInteriorProjection x
      exact D.symm_apply_apply _
    exact heq ▸ h
  · intro a z
    have h := (hseam a z).comp (𝓡 3) C.UncappingQuotient
      (D.symm.isLocalDiffeomorph (H (C.uncappingSeam a (z,⟨0,by constructor <;> norm_num⟩))))
    have heq : D.symm ∘ (H ∘ C.uncappingSeam a) = C.uncappingSeam a := by
      funext x
      exact D.symm_apply_apply _
    exact heq ▸ h

section Uniqueness

variable [ChartedSpace E3 C.UncappingQuotient]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P]

theorem isLocalDiffeomorph_of_uncapping_generators
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (f : C.UncappingQuotient → P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (f ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
  intro q
  rcases C.uncappingQuotient_covered_by_interior_and_seam q with ⟨y,hy⟩ | ⟨a,z,hz⟩
  · change C.uncappingInteriorProjection y = q at hy
    rw [← hy]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hi y) (hinterior y)
  · rw [← hz]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hs a z) (hseam a z)

def uncappingDiffeomorphOfHomeomorph
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ P :=
  (C.isLocalDiffeomorph_of_uncapping_generators hinterior hseam H hi hs).diffeomorphOfBijective H.bijective

@[simp] theorem uncappingDiffeomorphOfHomeomorph_apply
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (q : C.UncappingQuotient) :
    C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs q = H q := rfl

theorem uncappingDiffeomorphOfHomeomorph_symm_apply
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (p : P) :
    (C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs).symm p = H.symm p := by
  apply H.injective
  exact (C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs).apply_symm_apply p |>.trans
    (H.apply_symm_apply p).symm

theorem exists_uncapping_diffeomorph
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      ∀ x : T.core, D (Quot.mk C.innerCapRelation
        (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x))) = x.val := by
  obtain ⟨H, hcore, hi, hs⟩ := C.exists_uncapping_homeomorph_localDiffeomorph
  exact ⟨C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs, hcore⟩

end Uniqueness

theorem contMDiff_id_of_uncapping_generators
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    @ContMDiff ℝ _ E3 _ _ E3 _ (𝓡 3) C.UncappingQuotient _ α
      E3 _ _ E3 _ (𝓡 3) C.UncappingQuotient _ β ∞ id := by
  let _ := β
  intro q
  rcases C.uncappingQuotient_covered_by_interior_and_seam q with ⟨y,hy⟩ | ⟨a,z,hz⟩
  · rw [← hy]
    exact @IsLocalDiffeomorphAt.contMDiffAt_of_comp ℝ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (𝓡 3) (𝓡 3) (𝓡 3) C.uncappingInterior _ _ _ _ _ α _ β
      ∞ _ y (hαi y) id ((hβi y).contMDiffAt)
  · rw [← hz]
    exact @IsLocalDiffeomorphAt.contMDiffAt_of_comp ℝ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (𝓡 3) _ _ _ _ _ _ α _ β
      ∞ _ _ (hαs a z) id ((hβs a z).contMDiffAt)

def uncappingStructureDiffeomorph
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 3) (𝓡 3)
      C.UncappingQuotient _ α C.UncappingQuotient _ β ∞ :=
  @Diffeomorph.mk ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 3) (𝓡 3)
    _ _ α _ _ β ∞ (Equiv.refl _)
    (C.contMDiff_id_of_uncapping_generators α β hαi hβi hαs hβs)
    (C.contMDiff_id_of_uncapping_generators β α hβi hαi hβs hαs)

@[simp] theorem uncappingStructureDiffeomorph_apply
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (q : C.UncappingQuotient) :
    C.uncappingStructureDiffeomorph α β hαi hβi hαs hβs q = q := rfl

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/UncappingSmoothStructure.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapComponentDiffeomorph.lean ======
section


noncomputable section
open Set Metric Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
private abbrev hd := E.pairwise_disjoint_capComponentBallChart_image
private abbrev N := E.capped.component
private abbrev ep := E.cutCapVertex
private abbrev ch := fun a t => E.capComponentBallChart (a,t)
private abbrev Raw := Quot (fun x y => ∃ a,
  PairedBallGluing.seamRel (N E) (ep E) (ch E) (hd E) a boundaryAttachment x y)

private def uncappingSeamCoordinates :
    Diffeomorph IC IC SelfAttachment.directSeamDomain ConnectedSumQuotient.CollarDomain ∞ where
  toFun p := (p.val.1, ⟨p.val.2, p.property.2⟩)
  invFun p := ⟨(p.1,p.2.val),mem_univ _,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    apply ContMDiff.prodMk (contMDiff_fst.comp contMDiff_subtype_val)
    intro p
    exact DifferentialGeometry.codRestr_contMDiffAt
      (V := ConnectedSumQuotient.collarInterval) (fun p => p.property.2)
      ((contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt)
  contMDiff_invFun := by
    intro p
    change ContMDiffAt IC IC ∞
      (fun p : ConnectedSumQuotient.CollarDomain =>
        (⟨(p.1,p.2.val),mem_univ _,p.2.property⟩ : SelfAttachment.directSeamDomain)) p
    exact DifferentialGeometry.codRestr_contMDiffAt
      (V := SelfAttachment.directSeamDomain) (fun p => ⟨mem_univ _,p.2.property⟩)
      ((contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffAt)

private theorem capComponent_radial_annulus (a : E.tubes.Index) (t : Bool) (z : S2)
    (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
    ((E.capComponentBallChart (a, t)).chart (r • z.val)).val =
      E.capping.capAnnulusMap (a, t)
        ((if t then z else -z), ⟨r / 4, by constructor <;> linarith [hr.1,hr.2]⟩) := by
  have hrad : r • z.val ∈ closedBall (0 : E3) 2 := by
    rw [mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2
  rw [E.capComponentBallChart_apply_closedBall (a,t) hrad]
  have hsmall : ‖(if t then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (r • z.val)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, BallChart.norm_radial z (by linarith [hr.1])]
    have ht : |if t then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by cases t <;> norm_num
    rw [ht]
    linarith [hr.2]
  rw [E.capping.capBallChart_apply (a,t) (r • z.val) hsmall]
  apply congrArg (E.capping.cap (a,t))
  apply Subtype.ext
  change (if t then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (r • z.val) =
    (r / 4) • ((if t then z else -z) : S2).val
  cases t with
  | false =>
    change (-(1 / 4 : ℝ)) • (r • z.val) = (r / 4) • (-z.val)
    rw [smul_smul, smul_neg, ← neg_smul]
    congr 1
    ring
  | true =>
    change (1 / 4 : ℝ) • (r • z.val) = (r / 4) • z.val
    rw [smul_smul]
    congr 1
    ring

theorem pairedBallUncappingHomeomorph_allSeam (a : E.tubes.Index)
    (p : SelfAttachment.directSeamDomain) :
    E.pairedBallUncappingHomeomorph
      (PairedBallGluing.allSeamChart E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a,t)) E.pairwise_disjoint_capComponentBallChart_image
        (fun _ => boundaryAttachment) a p) =
      E.capping.uncappingSeam a (p.val.1, ⟨p.val.2,p.property.2⟩) := by
  change _ = E.capping.uncappingSeam a (uncappingSeamCoordinates p)
  by_cases ht : 0 ≤ p.val.2
  · rw [PairedBallGluing.allSeamChart_nonneg _ _ _ _ _ a p ht,
      E.pairedBallUncappingHomeomorph_mk,
      E.capping.uncappingSeam_of_nonneg a (uncappingSeamCoordinates p) ht]
    apply E.capping.uncappingProjection_annulus (a,false)
    exact capComponent_radial_annulus E a false p.val.1 (1 + p.val.2)
      ⟨by linarith, by linarith [p.property.2.2]⟩
  · rw [PairedBallGluing.allSeamChart_neg _ _ _ _ _ a p (lt_of_not_ge ht),
      E.pairedBallUncappingHomeomorph_mk,
      E.capping.uncappingSeam_of_nonpos a (uncappingSeamCoordinates p) (le_of_not_ge ht)]
    apply E.capping.uncappingProjection_annulus (a,true)
    have h := capComponent_radial_annulus E a true (-p.val.1) (1 - p.val.2)
      ⟨by linarith, by linarith [p.property.2.1]⟩
    exact h

private theorem allCore_val_mem_uncappingInterior
    (x : PairedBallGluing.allCore (N E) (ep E) (ch E) (hd E)) :
    x.val.snd.val.val ∈ E.capping.uncappingInterior := by
  intro hx
  obtain ⟨⟨a,t⟩, z, hz, hzx⟩ := mem_iUnion.mp hx
  have hz2 : z ∈ closedBall (0 : E3) 2 :=
    closedBall_subset_closedBall (by norm_num) hz
  have hsig : PairedBallGluing.flagMap (N E) (ep E) (ch E) (a,t) z =
      (⟨x.val.fst,x.val.snd.val⟩ : Σ K, (E.capped.component K).Carrier) := by
    apply E.capped.componentUnionHomeomorph.injective
    exact (E.capComponentBallChart_apply_closedBall (a,t) hz2).trans hzx
  by_cases hb : z ∈ ball (0 : E3) 1
  · exact x.val.snd.property (mem_iUnion.mpr ⟨(a,t),z,hb,hsig⟩)
  · have hs : z ∈ sphere (0 : E3) 1 := by
      exact le_antisymm hz (not_lt.mp hb)
    apply x.property
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨t, ⟨⟨z,hs⟩, ?_⟩⟩⟩
    have hi : Function.Injective
        (fun y : Σ K, PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K =>
          (⟨y.fst,y.snd.val⟩ : Σ K, (E.capped.component K).Carrier)) :=
      by
        rintro ⟨i,v⟩ ⟨j,w⟩ h
        obtain rfl : i = j := congrArg Sigma.fst h
        have hv : v.val = w.val :=
          (@sigma_mk_injective (ConnectedComponents E.capped.Carrier)
            (fun K => (E.capped.component K).Carrier) i) h
        obtain rfl : v = w := Subtype.ext hv
        rfl
    exact hi hsig

def capAllCoreMap : PairedBallGluing.allCore (N E) (ep E) (ch E) (hd E) →
    E.capping.uncappingInterior :=
  fun x => ⟨x.val.snd.val.val, allCore_val_mem_uncappingInterior E x⟩

@[simp] theorem capAllCoreMap_val
    (x : PairedBallGluing.allCore (N E) (ep E) (ch E) (hd E)) :
    (E.capAllCoreMap x).val = x.val.snd.val.val := rfl

theorem pairedBallUncappingHomeomorph_allCore
    (x : PairedBallGluing.allCore (N E) (ep E) (ch E) (hd E)) :
    E.pairedBallUncappingHomeomorph
      (PairedBallGluing.allCoreInclusion (N E) (ep E) (ch E) (hd E)
        (fun _ => boundaryAttachment) x) =
      E.capping.uncappingInteriorProjection (E.capAllCoreMap x) := by
  change E.pairedBallUncappingHomeomorph (Quot.mk _ x.val) = _
  rw [E.pairedBallUncappingHomeomorph_mk]
  apply congrArg E.capping.uncappingProjection
  apply Subtype.ext
  rfl

variable (C : ∀ K, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (E.capped.component K).Carrier | (⟨K,x⟩ : Σ K, (E.capped.component K).Carrier) ∉
      ⋃ p, PairedBallGluing.flagMap (N E) (ep E) (ch E) p '' ball (0 : E3) 1})

private theorem componentInterior_mem
    (K : ConnectedComponents E.capped.Carrier) (y : (E.capped.component K).Carrier)
    (hy : y.val ∈ E.capping.uncappingInterior) :
    y ∈ interior {x : (E.capped.component K).Carrier |
      (⟨K,x⟩ : Σ K, (E.capped.component K).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (N E) (ep E) (ch E) p '' ball (0 : E3) 1} := by
  let U : Set (E.capped.component K).Carrier :=
    (Subtype.val : (E.capped.component K).Carrier → E.capped.Carrier) ⁻¹'
      E.capping.uncappingInterior
  have ho : IsOpen U := E.capping.uncappingInterior.isOpen.preimage continuous_subtype_val
  refine interior_maximal ?_ ho hy
  intro x hx hbad
  obtain ⟨p,z,hz,hzx⟩ := mem_iUnion.mp hbad
  have hz2 : z ∈ closedBall (0 : E3) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hz
  have heq := congrArg E.capped.componentUnionHomeomorph hzx
  have hval : (E.capping.capBallChart p).chart z = x.val :=
    (E.capComponentBallChart_apply_closedBall p hz2).symm.trans heq
  exact hx (mem_iUnion.mpr ⟨p,z,ball_subset_closedBall hz,hval⟩)

include C in
theorem isLocalDiffeomorph_capAllCoreMap :
    let _ : ∀ K, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).toChartedSpace
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞ (E.capAllCoreMap) := by
  let _ : ∀ K, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).toChartedSpace
  let _ : ∀ K, IsManifold (𝓡∂ 3) ∞
    (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).isManifold
  let g : (Σ K, PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) → E.capped.Carrier :=
    fun x => x.snd.val.val
  change IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞ (E.capAllCoreMap)
  intro x
  have hfirst : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞
      (Subtype.val : PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) x.val.fst →
        (E.capped.component x.val.fst).Carrier) x.val.snd :=
    (C x.val.fst).isLocalDiffeomorphAt_subtype_val
      (componentInterior_mem E x.val.fst x.val.snd.val (allCore_val_mem_uncappingInterior E x))
  have hcomp : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞
      (g ∘ Sigma.mk x.val.fst) x.val.snd :=
    hfirst.comp (𝓡 3) E.capped.Carrier
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val
        (E.capped.componentOpen x.val.fst) x.val.snd.val)
  have hg : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ g x.val :=
    DifferentialGeometry.isLocalDiffeomorphAt_of_comp
      (f := Sigma.mk x.val.fst) (g := g) (x := x.val.snd) hcomp
      (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3) x.val.fst x.val.snd)
  apply DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
    (V := E.capping.uncappingInterior) (allCore_val_mem_uncappingInterior E)
  exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val
    (PairedBallGluing.allCore (N E) (ep E) (ch E) (hd E)) x).comp
      (𝓡 3) E.capped.Carrier hg

private theorem capRaw_homeomorph_local
    (charts : ChartedSpace E3 (Raw E))
    (hcore :
      let _ : ∀ K, ChartedSpace (EuclideanHalfSpace 3)
        (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).toChartedSpace
      let _ := charts
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
        (PairedBallGluing.allCoreInclusion (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment)))
    (hseam :
      let _ := charts
      ∀ a z, IsLocalDiffeomorphAt IC (𝓡 3) ∞
        (PairedBallGluing.allSeamChart (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment) a)
        ⟨(z,0),mem_univ _,by norm_num [SelfAttachment.directSeamDomain]⟩) :
    let _ := charts
    ∃ H : (Raw E) ≃ₜ M.Carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
  let _ := charts
  let _ : ∀ K, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).toChartedSpace
  obtain ⟨U, hUcore, hUi, hUs⟩ := E.capping.exists_uncapping_homeomorph_localDiffeomorph
  let H := E.pairedBallUncappingHomeomorph.trans U
  change ∃ H : (Raw E) ≃ₜ M.Carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H
  refine ⟨H, ?_⟩
  intro q
  rcases PairedBallGluing.all_local_maps_cover (N E) (ep E) (ch E) (hd E)
      (fun _ => boundaryAttachment) q with ⟨x,hx⟩ | ⟨a,z,hz⟩
  · subst q
    have heq : H ∘ PairedBallGluing.allCoreInclusion (N E) (ep E) (ch E) (hd E)
        (fun _ => boundaryAttachment) = E.capping.uncappingInteriorMap U ∘ E.capAllCoreMap := by
      funext x
      exact congrArg U (E.pairedBallUncappingHomeomorph_allCore x)
    have hg := (E.isLocalDiffeomorph_capAllCoreMap C x).comp (𝓡 3) M.Carrier
      (hUi (E.capAllCoreMap x))
    have hh : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞
        (H ∘ PairedBallGluing.allCoreInclusion (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment)) x := heq.symm ▸ hg
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp hh (hcore x)
  · subst q
    let p : SelfAttachment.directSeamDomain :=
      ⟨(z,0),mem_univ _,by norm_num [SelfAttachment.directSeamDomain]⟩
    have heq : H ∘ PairedBallGluing.allSeamChart (N E) (ep E) (ch E) (hd E)
        (fun _ => boundaryAttachment) a =
          (U ∘ E.capping.uncappingSeam a) ∘ uncappingSeamCoordinates := by
      funext x
      exact congrArg U (E.pairedBallUncappingHomeomorph_allSeam a x)
    have hg := (uncappingSeamCoordinates.isLocalDiffeomorph p).comp (𝓡 3) M.Carrier (hUs a z)
    have hh : IsLocalDiffeomorphAt IC (𝓡 3) ∞
        (H ∘ PairedBallGluing.allSeamChart (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment) a) p := heq.symm ▸ hg
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp hh (hseam a z)

theorem exists_pairedBallQuotient_diffeomorph
    (charts : ChartedSpace E3 (Raw E))
    (hcore :
      let _ : ∀ K, ChartedSpace (EuclideanHalfSpace 3)
        (PairedBallGluing.PuncturedFactor (N E) (ep E) (ch E) K) := fun K => (C K).toChartedSpace
      let _ := charts
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
        (PairedBallGluing.allCoreInclusion (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment)))
    (hseam :
      let _ := charts
      ∀ a z, IsLocalDiffeomorphAt IC (𝓡 3) ∞
        (PairedBallGluing.allSeamChart (N E) (ep E) (ch E) (hd E)
          (fun _ => boundaryAttachment) a)
        ⟨(z,0),mem_univ _,by norm_num [SelfAttachment.directSeamDomain]⟩) :
    let _ := charts
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (Raw E) M.Carrier ∞) := by
  let _ := charts
  obtain ⟨H,hH⟩ := capRaw_homeomorph_local E C charts hcore hseam
  exact ⟨hH.diffeomorphOfBijective H.bijective⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapComponentDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapConnectedSumSmooth.lean ======
section


noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_diffeomorph_finiteConnectedSum_capComponents :
    ∃ (W : Type u) (_ : Finite W)
      (assign : ConnectedComponents E.capped.Carrier → W)
      (L : W → List (ConnectedComponents E.capped.Carrier)) (k : W → ℕ),
      (∀ w K, K ∈ L w ↔ assign K = w) ∧ (∀ w, (L w).Nodup) ∧ (∀ w, L w ≠ []) ∧
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M.Carrier
        (Σ w, (finiteConnectedSum ((L w).map E.capped.component ++
          List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))).Carrier) ∞) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a,t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  let := E.capped.finite_components
  choose C _ using fun K => PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K
  obtain ⟨W,hW,assign,L,k,hm,hn,hne,Qcharts,hman,hcore,hseam,⟨D⟩⟩ :=
    PairedBallGluing.exists_finite_connectedSum_diffeomorph N ep ch hd C
  let _ := Qcharts
  obtain ⟨U⟩ := E.exists_pairedBallQuotient_diffeomorph C Qcharts hcore
    (fun a z => hseam a ⟨(z,0),Set.mem_univ _,by
      norm_num [SelfAttachment.directSeamDomain]⟩)
  exact ⟨W,hW,assign,L,k,hm,hn,hne,⟨U.symm.trans D⟩⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapConnectedSumSmooth.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapPoincareStandard.lean ======
section


noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem componentwise_isPoincareStandard_of_poincareControlled
    (hctrl : E.poincareControlled)
    (hnext : ∀ C : ConnectedComponents Q.Carrier, isPoincareStandard (Q.component C).Carrier) :
    ∀ C : ConnectedComponents M.Carrier, isPoincareStandard (M.component C).Carrier := by
  classical
  obtain ⟨W,hW,assign,L,k,hm,hn,hne,⟨D⟩⟩ := E.exists_diffeomorph_finiteConnectedSum_capComponents
  let := hW
  let := Fintype.ofFinite W
  let N := fun w => (finiteConnectedSum ((L w).map E.capped.component ++
    List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold
  have hN (w : W) : isOrientedPoincareStandard (N w) :=
    E.isOrientedPoincareStandard_capComponent_finiteConnectedSum
      (fun K => poincareStandardOrientationRefinement_holds (Q.component K) (hnext K))
      (fun K => poincareStandardOrientationRefinement_holds (E.discarded.component K) (hctrl K))
      (L w) (k w)
  have hcomponents : ∀ C : ConnectedComponents (closedOrientedUnion N).Carrier,
      isPoincareStandard ((closedOrientedUnion N).component C).Carrier := by
    intro C
    apply isPoincareStandard_of_isOrientedPoincareStandard
    apply componentwise_isOrientedPoincareStandard_closedOrientedUnion N _ C
    intro w K
    exact isOrientedPoincareStandard_of_orientedDiffeomorph
      ((N w).componentOrientedDiffeomorph K) (hN w)
  exact (ClosedOrientedManifold.componentwise_isPoincareStandard_iff_of_diffeomorph
    (M := M) (N := closedOrientedUnion N) D).mpr hcomponents

end DifferentialGeometry.Topology.SphericalCutCapTransition

namespace DifferentialGeometry.Topology.FiniteCutCapTrace

universe u

theorem componentwise_isPoincareStandard_of_poincareControlled_extinct
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct) :
    ∀ i : Fin (T.eventCount + 1), ∀ C : ConnectedComponents (T.stage i).Carrier,
      isPoincareStandard ((T.stage i).component C).Carrier := by
  have hbase : ∀ C : ConnectedComponents (T.stage (Fin.last T.eventCount)).Carrier,
      isPoincareStandard ((T.stage (Fin.last T.eventCount)).component C).Carrier := by
    have hEmpty : IsEmpty (ConnectedComponents (T.stage (Fin.last T.eventCount)).Carrier) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr hext
    intro C
    exact hEmpty.elim C
  refine Fin.reverseInduction (motive := fun j => ∀ C : ConnectedComponents (T.stage j).Carrier,
    isPoincareStandard ((T.stage j).component C).Carrier) hbase ?_
  intro j ih
  exact (T.transition j).componentwise_isPoincareStandard_of_poincareControlled (hctrl j) ih

theorem isPoincareStandard_of_initialIdentification_of_poincareControlled_extinct
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct)
    (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (Φ : T.InitialIdentification M) : isPoincareStandard M.Carrier := by
  have hcomp := T.componentwise_isPoincareStandard_of_poincareControlled_extinct hctrl hext 0
  have : ConnectedSpace (T.stage 0).Carrier :=
    Φ.val.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C := ConnectedComponents.mk (Φ.val (Classical.choice (inferInstance : Nonempty M.Carrier)))
  exact isPoincareStandard_of_diffeomorph Φ.val
    ((T.stage 0).isPoincareStandard_of_component C (hcomp C))

end DifferentialGeometry.Topology.FiniteCutCapTrace
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapPoincareStandard.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionReconstruction.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.PoincareControlledExtinction

universe u

variable {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
  {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}

theorem isPoincareStandard [ConnectedSpace M.Carrier]
    (W : PoincareControlledExtinction M g) :
    DifferentialGeometry.Topology.isPoincareStandard M.Carrier :=
  W.history.cutCapTrace.isPoincareStandard_of_initialIdentification_of_poincareControlled_extinct
    W.controlled_extinct_trace.1 W.controlled_extinct_trace.2 M W.initialCutCapIdentification

theorem nonempty_diffeomorph_sphere
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    (W : PoincareControlledExtinction M g) [SimplyConnectedSpace M.Carrier] :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨f⟩ :=
    DifferentialGeometry.Topology.exists_diffeomorph_standardThreeSphere_of_isPoincareStandard
      W.isPoincareStandard
  exact ⟨f.trans DifferentialGeometry.Topology.standardThreeSphereLiftDiffeomorph.symm⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.PoincareControlledExtinction
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionReconstruction.lean ======
