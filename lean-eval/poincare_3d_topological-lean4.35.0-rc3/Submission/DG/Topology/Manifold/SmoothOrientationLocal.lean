-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/OrientationLinearVariation.lean, DifferentialGeometry/Topology/Manifold/SmoothOrientation.lean, DifferentialGeometry/Topology/Manifold/OrientationChartTransition.lean, DifferentialGeometry/Topology/Manifold/SmoothOrientationLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientationLinearVariation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Topology
namespace DifferentialGeometry.Topology.Manifold
variable {X E : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem orientation_map_eventually_eq (e : X → E ≃L[ℝ] E) (x : X)
    (he : ContinuousAt (fun y => (e y : E →L[ℝ] E)) x)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ∀ᶠ y in 𝓝 x, Orientation.map _ (e y).toLinearEquiv o =
      Orientation.map _ (e x).toLinearEquiv o := by
  let d : X → ℝ := fun y => (e y : E →L[ℝ] E).det
  have hd : ContinuousAt d x := ContinuousLinearMap.continuous_det.continuousAt.comp he
  have hn : d x ≠ 0 := (e x).toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hx := (Orientation.map_eq_neg_iff_det_neg o (e x).toLinearEquiv (by simp)).2 hneg
    filter_upwards [hd.eventually (gt_mem_nhds hneg)] with y hy
    exact ((Orientation.map_eq_neg_iff_det_neg o (e y).toLinearEquiv (by simp)).2 hy).trans hx.symm
  · have hx := (Orientation.map_eq_iff_det_pos o (e x).toLinearEquiv (by simp)).2 hpos
    filter_upwards [hd.eventually (lt_mem_nhds hpos)] with y hy
    exact ((Orientation.map_eq_iff_det_pos o (e y).toLinearEquiv (by simp)).2 hy).trans hx.symm

theorem orientation_map_isLocallyConstant (e : X → E ≃L[ℝ] E)
    (he : Continuous (fun y => (e y : E →L[ℝ] E)))
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    IsLocallyConstant (fun y => Orientation.map _ (e y).toLinearEquiv o) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    orientation_map_eventually_eq e x he.continuousAt o

theorem orientation_map_locallyConstant_field (e : X → E ≃L[ℝ] E)
    (he : Continuous (fun y => (e y : E →L[ℝ] E)))
    (o : X → Orientation ℝ E (Fin (Module.finrank ℝ E))) (ho : IsLocallyConstant o) :
    IsLocallyConstant (fun y => Orientation.map _ (e y).toLinearEquiv (o y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [ho.eventually_eq x,
    orientation_map_eventually_eq e x he.continuousAt (o x)] with y hy heq
  rw [hy]
  exact heq
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientationLinearVariation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
section Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def preferredChartTangentEquiv (p x : M) (hx : x ∈ (chartAt H p).source) : E ≃L[ℝ] E := by
  let D : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x
  have hD : Injective D :=
    (isInvertible_mfderiv_extChartAt (I := I) (by simpa only [extChartAt_source] using hx)).injective
  exact (D.toLinearMap.linearEquivOfInjective hD rfl).toContinuousLinearEquiv

theorem preferredChartTangentEquiv_apply (p x : M) (hx : x ∈ (chartAt H p).source) (v : E) :
    preferredChartTangentEquiv I p x hx v = mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v := rfl

def SmoothOrientation (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  {o : M → Orientation ℝ E (Fin (Module.finrank ℝ E)) //
    ∀ p : M, IsLocallyConstant (fun x : (chartAt H p).source =>
      Orientation.map (Fin (Module.finrank ℝ E))
        (preferredChartTangentEquiv I p x.val x.property).toLinearEquiv (o x.val))}
end Manifold

section Euclidean
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem preferredChartTangentEquiv_model (p x : E) (hx : x ∈ (chartAt E p).source) :
    preferredChartTangentEquiv 𝓘(ℝ, E) p x hx = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  rw [preferredChartTangentEquiv_apply]
  rw [extChartAt_model_space_eq_id]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : E → E) x v = v
  rw [mfderiv_id]
  rfl

def euclideanSmoothOrientation (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    SmoothOrientation 𝓘(ℝ, E) E := by
  refine ⟨fun _ => o, ?_⟩
  intro p
  have he : (fun x : (chartAt E p).source =>
      Orientation.map (Fin (Module.finrank ℝ E))
        (preferredChartTangentEquiv 𝓘(ℝ, E) p x.val x.property).toLinearEquiv o) =
      Function.const (chartAt E p).source o := by
    funext x
    rw [preferredChartTangentEquiv_model]
    change Orientation.map (Fin (Module.finrank ℝ E)) (LinearEquiv.refl ℝ E) o = o
    rw [Orientation.map_refl]
    rfl
  rw [he]
  exact IsLocallyConstant.const o

theorem euclideanSmoothOrientation_apply (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) (p : E) :
    (euclideanSmoothOrientation E o).val p = o := rfl
end Euclidean
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientationChartTransition.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem preferredChartTangentEquiv_eq_coordChange (p x : M)
    (hx : x ∈ (chartAt H p).source) :
    (preferredChartTangentEquiv I p x hx : E →L[ℝ] E) = tangentCoordChange I x p x := by
  have h₁ := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx
  have h₂ := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) hx
  exact h₁.symm.trans h₂

def preferredChartTransitionEquiv (p q : M)
    (x : ↥((chartAt H p).source ∩ (chartAt H q).source)) : E ≃L[ℝ] E :=
  (preferredChartTangentEquiv I p x.val x.property.1).symm.trans
    (preferredChartTangentEquiv I q x.val x.property.2)

theorem preferredChartTransitionEquiv_apply (p q : M)
    (x : ↥((chartAt H p).source ∩ (chartAt H q).source)) (v : E) :
    preferredChartTransitionEquiv I p q x v = tangentCoordChange I p q x.val v := by
  let e := preferredChartTangentEquiv I p x.val x.property.1
  have hcomp := tangentCoordChange_comp (I := I) (w := x.val) (x := p) (y := q)
    (z := x.val) (v := e.symm v)
    (show x.val ∈ (extChartAt I x.val).source ∩ (extChartAt I p).source ∩
      (extChartAt I q).source from
      ⟨⟨by simp, by simpa only [extChartAt_source] using x.property.1⟩,
        by simpa only [extChartAt_source] using x.property.2⟩)
  have hp := congrArg (fun A : E →L[ℝ] E => A (e.symm v))
    (preferredChartTangentEquiv_eq_coordChange I p x.val x.property.1)
  have hq := congrArg (fun A : E →L[ℝ] E => A (e.symm v))
    (preferredChartTangentEquiv_eq_coordChange I q x.val x.property.2)
  have hp' : tangentCoordChange I x.val p x.val (e.symm v) = v :=
    hp.symm.trans (e.apply_symm_apply v)
  rw [hp'] at hcomp
  exact hq.trans hcomp.symm

theorem continuous_preferredChartTransition (p q : M) :
    Continuous (fun x : ↥((chartAt H p).source ∩ (chartAt H q).source) =>
      (preferredChartTransitionEquiv I p q x : E →L[ℝ] E)) := by
  have h : Continuous (fun x : ↥((chartAt H p).source ∩ (chartAt H q).source) =>
      tangentCoordChange I p q x.val) := by
    apply ContinuousOn.comp_continuous (continuousOn_tangentCoordChange (I := I) p q)
      continuous_subtype_val
    intro x
    simpa only [extChartAt_source] using x.property
  apply h.congr
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact (preferredChartTransitionEquiv_apply I p q x v).symm

theorem preferredChartTransition_orientation_locallyConstant (p q : M)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    IsLocallyConstant (fun x : ↥((chartAt H p).source ∩ (chartAt H q).source) =>
      Orientation.map _ (preferredChartTransitionEquiv I p q x).toLinearEquiv o) :=
  orientation_map_isLocallyConstant _ (continuous_preferredChartTransition I p q) o

omit [FiniteDimensional ℝ E] in
theorem orientation_map_trans (e f : E ≃ₗ[ℝ] E)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    Orientation.map _ (e.trans f) o = Orientation.map _ f (Orientation.map _ e o) := by
  induction o using Module.Ray.ind with
  | h o ho => rfl

theorem preferredChartTransition_orientation (p q : M)
    (x : ↥((chartAt H p).source ∩ (chartAt H q).source))
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    Orientation.map _ (preferredChartTransitionEquiv I p q x).toLinearEquiv
        (Orientation.map _
          (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv o) =
      Orientation.map _ (preferredChartTangentEquiv I q x.val x.property.2).toLinearEquiv o := by
  change Orientation.map _
    ((preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv.symm.trans
      (preferredChartTangentEquiv I q x.val x.property.2).toLinearEquiv)
    (Orientation.map _ (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv o) = _
  rw [orientation_map_trans]
  rw [← Orientation.map_symm, Equiv.symm_apply_apply]
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientationChartTransition.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothOrientationLocal.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold

theorem isLocallyConstant_of_open_neighborhoods {X Y : Type*} [TopologicalSpace X]
    (f : X → Y)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ IsLocallyConstant (fun y : U => f y.val)) :
    IsLocallyConstant f := by
  intro s
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨U, hxU, hU⟩ := h x
  let V : Set U := (fun y : U => f y.val) ⁻¹' s
  have hV : IsOpen (Subtype.val '' V : Set X) := U.isOpen.isOpenMap_subtype_val V (hU s)
  have hxV : x ∈ (Subtype.val '' V : Set X) := ⟨⟨x, hxU⟩, hx, rfl⟩
  apply mem_of_superset (hV.mem_nhds hxV)
  rintro y ⟨z, hz, rfl⟩
  exact hz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def smoothOrientationOfLocalRepresentations
    (o : M → Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (ho : ∀ p : M, ∃ U : Opens M, ∃ hU : (U : Set M) ⊆ (chartAt H p).source,
      p ∈ U ∧ IsLocallyConstant (fun y : U =>
        Orientation.map _ (preferredChartTangentEquiv I p y.val (hU y.property)).toLinearEquiv
          (o y.val))) : SmoothOrientation I M := by
  refine ⟨o, ?_⟩
  intro q
  apply isLocallyConstant_of_open_neighborhoods
  intro x
  obtain ⟨U, hU, hxU, hoU⟩ := ho x.val
  let V : Opens (chartAt H q).source :=
    ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩
  have hxV : x ∈ V := hxU
  let a : V → U := fun y => ⟨y.val.val, y.property⟩
  let b : V → ↥((chartAt H x.val).source ∩ (chartAt H q).source) :=
    fun y => ⟨y.val.val, hU y.property, y.val.property⟩
  have ha : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hb : Continuous b := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hrep : IsLocallyConstant (fun y : V =>
      Orientation.map _ (preferredChartTangentEquiv I x.val (a y).val
        (hU (a y).property)).toLinearEquiv (o (a y).val)) := hoU.comp_continuous ha
  have he : Continuous (fun y : V =>
      (preferredChartTransitionEquiv I x.val q (b y) : E →L[ℝ] E)) :=
    (continuous_preferredChartTransition I x.val q).comp hb
  have hnew := orientation_map_locallyConstant_field
    (fun y : V => preferredChartTransitionEquiv I x.val q (b y)) he _ hrep
  refine ⟨V, hxV, ?_⟩
  have heq : (fun y : V =>
      Orientation.map _ (preferredChartTransitionEquiv I x.val q (b y)).toLinearEquiv
        (Orientation.map _ (preferredChartTangentEquiv I x.val (a y).val
          (hU (a y).property)).toLinearEquiv (o (a y).val))) =
      (fun y : V => Orientation.map _
        (preferredChartTangentEquiv I q y.val.val y.val.property).toLinearEquiv
          (o y.val.val)) := by
    funext y
    exact preferredChartTransition_orientation I x.val q (b y) (o y.val.val)
  rw [heq] at hnew
  exact hnew

theorem smoothOrientationOfLocalRepresentations_apply
    (o : M → Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (ho : ∀ p : M, ∃ U : Opens M, ∃ hU : (U : Set M) ⊆ (chartAt H p).source,
      p ∈ U ∧ IsLocallyConstant (fun y : U =>
        Orientation.map _ (preferredChartTangentEquiv I p y.val (hU y.property)).toLinearEquiv
          (o y.val))) (p : M) :
    (smoothOrientationOfLocalRepresentations I o ho).val p = o p := rfl

def smoothOrientationOfPointwiseChartConstancy
    (o : M → Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (ho : ∀ p : M, ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ (chartAt H p).source,
      Orientation.map _ (preferredChartTangentEquiv I p y hy).toLinearEquiv (o y) = o p) :
    SmoothOrientation I M := by
  apply smoothOrientationOfLocalRepresentations I o
  intro p
  have hn := inter_mem ((chartAt H p).open_source.mem_nhds (mem_chart_source H p)) (ho p)
  obtain ⟨V, hV, hVopen, hpV⟩ := mem_nhds_iff.mp hn
  let U : Opens M := ⟨V, hVopen⟩
  have hU : (U : Set M) ⊆ (chartAt H p).source := fun y hy => (hV hy).1
  refine ⟨U, hU, hpV, ?_⟩
  have he : (fun y : U => Orientation.map _
      (preferredChartTangentEquiv I p y.val (hU y.property)).toLinearEquiv (o y.val)) =
      Function.const U (o p) := by
    funext y
    exact (hV y.property).2 (hU y.property)
  rw [he]
  exact IsLocallyConstant.const (o p)

theorem smoothOrientationOfPointwiseChartConstancy_apply
    (o : M → Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (ho : ∀ p : M, ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ (chartAt H p).source,
      Orientation.map _ (preferredChartTangentEquiv I p y hy).toLinearEquiv (o y) = o p)
    (p : M) : (smoothOrientationOfPointwiseChartConstancy I o ho).val p = o p := rfl
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothOrientationLocal.lean ======
