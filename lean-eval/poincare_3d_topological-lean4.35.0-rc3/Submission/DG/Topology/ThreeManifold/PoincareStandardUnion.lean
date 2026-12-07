-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/DisjointUnion.lean, DifferentialGeometry/Topology/Manifold/SigmaOrientation.lean, DifferentialGeometry/Topology/Manifold/SigmaComponent.lean, DifferentialGeometry/Topology/Manifold/DisjointUnionComponent.lean, DifferentialGeometry/Topology/ThreeManifold/PoincareStandardUnion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Topology.Manifold.Sigma
import Submission.DG.Topology.Manifold.Components
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OrientationComposition
import Mathlib.Topology.LocallyConstant.Basic
import Submission.DG.Topology.Manifold.ConnectedComponent
import Submission.DG.Topology.Manifold.Diffeomorph.Sigma
import Submission.DG.Topology.ThreeManifold.PoincareStandardOriented

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/DisjointUnion.lean ======
section


noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

section Union

variable {ι : Type u} [Fintype ι]

def closedOrientedUnion (M : ι → ClosedOrientedManifold.{u} 3) : ClosedOrientedManifold.{u} 3 where
  Carrier := Σ i, (M i).Carrier
  orientation := manifoldOrientationUnion (M := fun i => (M i).Carrier) (I := 𝓡 3)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 by norm_num)
    (fun i => (M i).orientation)

theorem closedOrientedUnion_carrier (M : ι → ClosedOrientedManifold.{u} 3) :
    (closedOrientedUnion M).Carrier = (Σ i, (M i).Carrier) := rfl

theorem closedOrientedUnion_orientation (M : ι → ClosedOrientedManifold.{u} 3) (i : ι)
    (y : (M i).Carrier) :
    (closedOrientedUnion M).orientation.orientation (⟨i, y⟩ : Σ j, (M j).Carrier) =
      (M i).orientation.orientation y := rfl


end Union

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/DisjointUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SigmaOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
  {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E H}

private theorem writtenInExtChartAt_sigmaMk_eventuallyEq_id (i : ι) (q : M i) :
    writtenInExtChartAt I I q (Sigma.mk i : M i → Σ j, M j) =ᶠ[𝓝[range I] (extChartAt I q q)] id := by
  have hmem : I.symm ⁻¹' (chartAt H q).target ∩ range I ∈ 𝓝[range I] (extChartAt I q q) := by
    rw [← I.image_eq (chartAt H q).target]
    exact (chartAt H q).extend_image_target_mem_nhds (mem_chart_source H q)
  filter_upwards [hmem] with y hy
  rcases hy with ⟨hyT, ⟨z, rfl⟩⟩
  simp [writtenInExtChartAt, extChartAt, sigmaChartedSpace_chartAt,
    sigma_mk_injective.extend_apply (chartAt H q),
    (chartAt H q).right_inv (by simpa [Set.mem_preimage, I.left_inv] using hyT)]

theorem hasMFDerivAt_sigmaMk (i : ι) (q : M i) :
    HasMFDerivAt I I (Sigma.mk i : M i → Σ j, M j) q (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
  exact (hasFDerivWithinAt_id _ (range I)).congr_of_eventuallyEq
    (writtenInExtChartAt_sigmaMk_eventuallyEq_id i q)
    (by simp [writtenInExtChartAt, extChartAt, sigmaChartedSpace_chartAt, sigma_mk_injective.extend_apply (chartAt H q)])

theorem mfderiv_sigmaMk (i : ι) (q : M i) :
    mfderiv I I (Sigma.mk i : M i → Σ j, M j) q = ContinuousLinearMap.id ℝ E :=
  (hasMFDerivAt_sigmaMk i q).mfderiv

variable [FiniteDimensional ℝ E] [∀ i, IsManifold I ∞ (M i)] {n : ℕ}

theorem sigmaMk_preserves_orientation (hdim : Module.finrank ℝ E = n)
    (o : ∀ i, ManifoldOrientation I (M i) n) (i : ι) (q : M i) :
    Orientation.map (Fin n) ((isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i q).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv ((o i).orientation q) =
        (manifoldOrientationUnion hdim o).orientation (⟨i, q⟩ : Σ j, M j) := by
  have he : ((isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i q).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv = LinearEquiv.refl ℝ E := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun L : E →L[ℝ] E => L v) (mfderiv_sigmaMk i q)
  rw [he]
  change (Orientation.map (Fin n) (LinearEquiv.refl ℝ E)) ((o i).orientation q) = (o i).orientation q
  simp only [Orientation.map_refl]
  rfl

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u v
variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
  {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N]

theorem mfderiv_comp_sigmaMk (f : (Σ i, M i) → N) (i : ι) (x : M i)
    (hf : MDifferentiableAt I J f ⟨i, x⟩) :
    mfderiv I J (f ∘ Sigma.mk i) x = mfderiv I J f ⟨i, x⟩ := by
  rw [mfderiv_comp x hf (hasMFDerivAt_sigmaMk i x).mdifferentiableAt, mfderiv_sigmaMk]
  exact ContinuousLinearMap.comp_id _

theorem mfderiv_sigmaMk_comp (i : ι) (f : N → M i) (x : N)
    (hf : MDifferentiableAt J I f x) :
    mfderiv J I (Sigma.mk i ∘ f) x = mfderiv J I f x := by
  rw [mfderiv_comp x (hasMFDerivAt_sigmaMk i (f x)).mdifferentiableAt hf, mfderiv_sigmaMk]
  exact ContinuousLinearMap.id_comp _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SigmaOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SigmaComponent.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u v
variable {ι : Type v} {H : Type*} [TopologicalSpace H] [Nonempty H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (M : ι → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]

omit [Nonempty H] [∀ i, IsManifold I ∞ (M i)] in
private theorem sigmaMk_mem_component (i : ι) (x : M i)
    (y : DifferentialGeometry.connectedComponentOpen (I := I) x) :
    (⟨i, y.val⟩ : Σ j, M j) ∈ connectedComponent (⟨i, x⟩ : Σ j, M j) := by
  have h : ConnectedComponents.mk y.val = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.mpr y.property
  exact ConnectedComponents.coe_eq_coe'.mp (by
    simpa only [Continuous.connectedComponentsMap_mk] using
      congrArg (continuous_sigmaMk (i := i) (σ := M)).connectedComponentsMap h)

omit [∀ i, IsManifold I ∞ (M i)] in
private theorem sigma_fst_eq_of_mem_component (i : ι) (x : M i)
    (y : DifferentialGeometry.connectedComponentOpen (I := I) (⟨i, x⟩ : Σ j, M j)) :
    y.val.fst = i := by
  have hf : IsLocallyConstant (Sigma.fst : (Σ j, M j) → ι) := isOpen_sigma_fst_preimage
  exact hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    y.property mem_connectedComponent

omit [∀ i, IsManifold I ∞ (M i)] in
private theorem sigmaMk_component_surjective (i : ι) (x : M i) :
    Surjective (fun y : DifferentialGeometry.connectedComponentOpen (I := I) x =>
      (⟨⟨i, y.val⟩, sigmaMk_mem_component M i x y⟩ :
        DifferentialGeometry.connectedComponentOpen (I := I) (⟨i, x⟩ : Σ j, M j))) := by
  classical
  intro y
  have hi := sigma_fst_eq_of_mem_component M i x y
  obtain ⟨⟨j, z⟩, hz⟩ := y
  dsimp at hi
  subst j
  let r : (Σ j, M j) → M i := fun p => if h : p.fst = i then h ▸ p.snd else x
  have hr : Continuous r := by
    apply continuous_sigma
    intro j
    by_cases h : j = i
    · subst j
      simp only [r, dite_eq_left rfl]
      exact continuous_id
    · simp only [r, dite_eq_right h]
      exact continuous_const
  have hrmk (w : M i) : r ⟨i, w⟩ = w := by simp [r]
  have hz' : z ∈ connectedComponent x := by
    have h := ConnectedComponents.coe_eq_coe'.mpr hz
    have h' := congrArg hr.connectedComponentsMap h
    simp only [Continuous.connectedComponentsMap_mk, hrmk] at h'
    exact ConnectedComponents.coe_eq_coe'.mp h'
  exact ⟨⟨z, hz'⟩, rfl⟩

def sigmaComponentDiffeomorph (i : ι) (x : M i) :
    Diffeomorph I I (DifferentialGeometry.connectedComponentOpen (I := I) x)
      (DifferentialGeometry.connectedComponentOpen (I := I) (⟨i, x⟩ : Σ j, M j)) ∞ := by
  let f := fun y : DifferentialGeometry.connectedComponentOpen (I := I) x =>
    (⟨⟨i, y.val⟩, sigmaMk_mem_component M i x y⟩ :
      DifferentialGeometry.connectedComponentOpen (I := I) (⟨i, x⟩ : Σ j, M j))
  have hf : IsLocalDiffeomorph I I ∞ f := by
    intro y
    apply DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
    exact ((DifferentialGeometry.isLocalDiffeomorph_subtype_val _ y).comp I (Σ j, M j)
      (isLocalDiffeomorph_sigmaMk (I := I) (M := M) i y.val))
  have hi : Injective f := by
    intro y z h
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  exact hf.diffeomorphOfBijective ⟨hi, sigmaMk_component_surjective M i x⟩

@[simp] theorem sigmaComponentDiffeomorph_apply (i : ι) (x : M i)
    (y : DifferentialGeometry.connectedComponentOpen (I := I) x) :
    (sigmaComponentDiffeomorph M i x y).val = ⟨i, y.val⟩ := rfl

variable [FiniteDimensional ℝ E] {n : ℕ}

theorem sigmaComponentDiffeomorph_preservesOrientation
    (hdim : Module.finrank ℝ E = n) (o : ∀ i, ManifoldOrientation I (M i) n)
    (i : ι) (x : M i) :
    (sigmaComponentDiffeomorph M i x).preservesOrientation
      ((o i).restrictOpen (DifferentialGeometry.connectedComponentOpen (I := I) x))
      ((manifoldOrientationUnion hdim o).restrictOpen
        (DifferentialGeometry.connectedComponentOpen (I := I) (⟨i, x⟩ : Σ j, M j))) := by
  intro y
  have hder : mfderiv I I (sigmaComponentDiffeomorph M i x) y = ContinuousLinearMap.id ℝ E := by
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)]
    change mfderiv I I (fun z : DifferentialGeometry.connectedComponentOpen (I := I) x =>
      (⟨i, z.val⟩ : Σ j, M j)) y = _
    rw [DifferentialGeometry.mfderiv_restrict_open (I := I) (J := I)]
    exact mfderiv_sigmaMk i y.val
  have he : ((sigmaComponentDiffeomorph M i x).mfderivToContinuousLinearEquiv
      (by simp) y).toLinearEquiv = LinearEquiv.refl ℝ E := by
    ext v
    exact congrArg (fun L : E →L[ℝ] E => L v) hder
  rw [he]
  change Orientation.map (Fin n) (LinearEquiv.refl ℝ E) ((o i).orientation y.val) =
    (o i).orientation y.val
  simp only [Orientation.map_refl]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SigmaComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/DisjointUnionComponent.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u
variable {ι : Type u} [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3)

def closedOrientedUnionComponent (i : ι) (x : (M i).Carrier) :
    ClosedOrientedManifold.OrientedDiffeomorph
      ((M i).component (ConnectedComponents.mk x)).toClosedOrientedManifold
      ((closedOrientedUnion M).component
        (ConnectedComponents.mk (⟨i, x⟩ : (closedOrientedUnion
            M).Carrier))).toClosedOrientedManifold := by
  let U := closedOrientedUnion M
  let A := (M i).componentOpen (ConnectedComponents.mk x)
  let B := U.componentOpen (ConnectedComponents.mk (⟨i, x⟩ : U.Carrier))
  have hA : A = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3) x := by
    apply TopologicalSpace.Opens.ext
    exact (M i).componentSet_mk x
  have hB : B = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3)
      (⟨i, x⟩ : U.Carrier) := by
    apply TopologicalSpace.Opens.ext
    exact U.componentSet_mk _
  let F₀ := sigmaComponentDiffeomorph (I := 𝓡 3) (fun j => (M j).Carrier) i x
  let F : Diffeomorph (𝓡 3) (𝓡 3) A B ∞ := hA.symm ▸ (hB.symm ▸ F₀)
  refine ⟨F, ?_⟩
  have hsrc : (M i).componentOrientation (ConnectedComponents.mk x) =
      (M i).orientation.restrictOpen A := by
    apply ManifoldOrientation.ext
    intro y
    exact (M i).componentTangentOrientation_apply (ConnectedComponents.mk x) y
  have htgt : U.componentOrientation (ConnectedComponents.mk (⟨i, x⟩ : U.Carrier)) =
      U.orientation.restrictOpen B := by
    apply ManifoldOrientation.ext
    intro y
    exact U.componentTangentOrientation_apply (ConnectedComponents.mk (⟨i, x⟩ : U.Carrier)) y
  change F.preservesOrientation ((M i).componentOrientation (ConnectedComponents.mk x))
    (U.componentOrientation (ConnectedComponents.mk (⟨i, x⟩ : U.Carrier)))
  rw [hsrc, htgt]
  have hF₀ := sigmaComponentDiffeomorph_preservesOrientation
    (I := 𝓡 3) (fun j => (M j).Carrier) (by simp)
    (fun j => (M j).orientation) i x
  have htransport : ∀ (A' : TopologicalSpace.Opens (M i).Carrier)
      (B' : TopologicalSpace.Opens U.Carrier)
      (ha : A' = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3) x)
      (hb : B' = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3)
        (⟨i, x⟩ : U.Carrier)),
      (ha.symm ▸ (hb.symm ▸ F₀) : Diffeomorph (𝓡 3) (𝓡 3) A' B' ∞).preservesOrientation
        ((M i).orientation.restrictOpen A') (U.orientation.restrictOpen B') := by
    intro A' B' ha hb
    subst A'
    subst B'
    exact hF₀
  exact htransport A B hA hB

theorem closedOrientedUnionComponent_apply (i : ι) (x : (M i).Carrier)
    (y : ((M i).component (ConnectedComponents.mk x)).Carrier) :
    ((closedOrientedUnionComponent M i x).val y).val =
      (⟨i, y.val⟩ : (closedOrientedUnion M).Carrier) := by
  unfold closedOrientedUnionComponent
  dsimp only
  have htransport : ∀ (A : TopologicalSpace.Opens (M i).Carrier)
      (B : TopologicalSpace.Opens (closedOrientedUnion M).Carrier)
      (ha : A = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3) x)
      (hb : B = DifferentialGeometry.connectedComponentOpen (I := 𝓡 3)
        (⟨i, x⟩ : (closedOrientedUnion M).Carrier)) (y : A),
      ((ha.symm ▸ (hb.symm ▸ sigmaComponentDiffeomorph (I := 𝓡 3)
        (fun j => (M j).Carrier) i x) : Diffeomorph (𝓡 3) (𝓡 3) A B ∞) y).val =
          (⟨i, y.val⟩ : (closedOrientedUnion M).Carrier) := by
    intro A B ha hb y
    subst A
    subst B
    rfl
  exact htransport _ _
    (TopologicalSpace.Opens.ext ((M i).componentSet_mk x))
    (TopologicalSpace.Opens.ext ((closedOrientedUnion M).componentSet_mk
      (⟨i, x⟩ : (closedOrientedUnion M).Carrier))) y

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/DisjointUnionComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardUnion.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology
universe u
variable {ι : Type u} [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3)

theorem componentwise_isOrientedPoincareStandard_closedOrientedUnion
    (hM : ∀ i, ∀ C : ConnectedComponents (M i).Carrier,
      isOrientedPoincareStandard ((M i).component C).toClosedOrientedManifold)
    (C : ConnectedComponents (closedOrientedUnion M).Carrier) :
    isOrientedPoincareStandard ((closedOrientedUnion M).component C).toClosedOrientedManifold := by
  obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe C
  exact isOrientedPoincareStandard_of_orientedDiffeomorph
    (closedOrientedUnionComponent M i x).symm (hM i (ConnectedComponents.mk x))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardUnion.lean ======
