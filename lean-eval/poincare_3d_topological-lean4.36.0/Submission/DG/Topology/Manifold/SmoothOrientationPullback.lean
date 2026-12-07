-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SmoothMapDifferentialCoordinates.lean, DifferentialGeometry/Topology/Manifold/OrientationTransport.lean, DifferentialGeometry/Topology/Manifold/OrientationTransportVariation.lean, DifferentialGeometry/Topology/Manifold/SmoothOrientationPullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Topology.Manifold.SmoothOrientationLocal
import Submission.DG.Tensor.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothMapDifferentialCoordinates.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E H M F K N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
variable [TopologicalSpace N] [ChartedSpace K N]

def differentialEquivOfBijective (f : M → N)
    (hf : ∀ x : M, Bijective (mfderiv I J f x)) (x : M) : E ≃L[ℝ] F := by
  let D : E →L[ℝ] F := mfderiv I J f x
  exact (LinearEquiv.ofBijective D.toLinearMap (hf x)).toContinuousLinearEquiv

omit [FiniteDimensional ℝ F] in
theorem differentialEquivOfBijective_apply (f : M → N)
    (hf : ∀ x : M, Bijective (mfderiv I J f x)) (x : M) (v : E) :
    differentialEquivOfBijective I J f hf x v = mfderiv I J f x v := rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem preferredChartTangentEquiv_symm_apply (p x : M)
    (hx : x ∈ (chartAt H p).source) (v : E) :
    (preferredChartTangentEquiv I p x hx).symm v =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p x) v := by
  apply (preferredChartTangentEquiv I p x hx).injective
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I)
    (by simpa only [extChartAt_source] using hx)
  have hv : preferredChartTangentEquiv I p x hx
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p x) v) = v :=
    congrArg (fun A : E →L[ℝ] E => A v) h
  exact ((preferredChartTangentEquiv I p x hx).apply_symm_apply v).trans hv.symm

def coordinateDifferentialEquiv (f : M → N)
    (hf : ∀ x : M, Bijective (mfderiv I J f x)) (p : M)
    (x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source)) : E ≃L[ℝ] F :=
  ((preferredChartTangentEquiv I p x.val x.property.1).symm.trans
    (differentialEquivOfBijective I J f hf x.val)).trans
    (preferredChartTangentEquiv J (f p) (f x.val) x.property.2)

theorem coordinateDifferentialEquiv_eq (f : M → N)
    (hf : ∀ x : M, Bijective (mfderiv I J f x)) (p : M)
    (x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source)) :
    (coordinateDifferentialEquiv I J f hf p x : E →L[ℝ] F) =
      inTangentCoordinates I J id f (mfderiv I J f) p x.val := by
  rw [inTangentCoordinates_eq_mfderiv_comp x.property.1 x.property.2]
  apply ContinuousLinearMap.ext
  intro v
  change preferredChartTangentEquiv J (f p) (f x.val) x.property.2
    (differentialEquivOfBijective I J f hf x.val
      ((preferredChartTangentEquiv I p x.val x.property.1).symm v)) = _
  rw [preferredChartTangentEquiv_apply, differentialEquivOfBijective_apply,
    preferredChartTangentEquiv_symm_apply]
  rfl

theorem continuousAt_coordinateDifferentialEquiv (f : M → N)
    (hf : ContMDiff I J ∞ f) (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (p : M) :
    ContinuousAt (fun x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source) =>
      (coordinateDifferentialEquiv I J f hbij p x : E →L[ℝ] F))
        ⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩ := by
  have h : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) p) p :=
    (hf.contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
  have h' := h.comp (continuous_subtype_val.continuousAt (x :=
    (⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩ :
      ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source))))
  have he : (fun x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source) =>
      (coordinateDifferentialEquiv I J f hbij p x : E →L[ℝ] F)) =
      (fun x => inTangentCoordinates I J id f (mfderiv I J f) p x.val) := by
    funext x
    exact coordinateDifferentialEquiv_eq I J f hbij p x
  rw [he]
  exact h'
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothMapDifferentialCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientationTransport.lean ======
section


section

set_option autoImplicit false
noncomputable section
open Set Function
namespace DifferentialGeometry.Topology.Manifold
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

def tangentOrientationEquiv (e : E ≃ₗ[ℝ] F) :
    Orientation ℝ E (Fin (Module.finrank ℝ E)) ≃
      Orientation ℝ F (Fin (Module.finrank ℝ F)) :=
  (Orientation.map _ e).trans
    (Orientation.reindex ℝ F (finCongr e.finrank_eq))

theorem tangentOrientationEquiv_self (e : E ≃ₗ[ℝ] E)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    tangentOrientationEquiv e o = Orientation.map _ e o := by
  change Orientation.reindex ℝ E (Equiv.refl _) (Orientation.map _ e o) = _
  rw [Orientation.reindex_refl]
  rfl

theorem tangentOrientationEquiv_refl
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    tangentOrientationEquiv (LinearEquiv.refl ℝ E) o = o := by
  rw [tangentOrientationEquiv_self, Orientation.map_refl]
  rfl

theorem tangentOrientationEquiv_trans (e : E ≃ₗ[ℝ] F) (f : F ≃ₗ[ℝ] G)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    tangentOrientationEquiv (e.trans f) o = tangentOrientationEquiv f (tangentOrientationEquiv e o) := by
  induction o using Module.Ray.ind with
  | h o ho => rfl

theorem tangentOrientationEquiv_symm (e : E ≃ₗ[ℝ] F)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    tangentOrientationEquiv e.symm (tangentOrientationEquiv e o) = o := by
  rw [← tangentOrientationEquiv_trans]
  have he : e.trans e.symm = LinearEquiv.refl ℝ E := by
    apply LinearEquiv.ext
    intro x
    exact e.symm_apply_apply x
  rw [he, tangentOrientationEquiv_refl]

theorem tangentOrientationEquiv_neg (e : E ≃ₗ[ℝ] F)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    tangentOrientationEquiv e (-o) = -tangentOrientationEquiv e o := by
  change Orientation.reindex ℝ F _ (Orientation.map _ e (-o)) = _
  rw [Orientation.map_neg, Orientation.reindex_neg]
  rfl
end DifferentialGeometry.Topology.Manifold

end

end

section

noncomputable section

namespace DifferentialGeometry

private theorem orientation_map_reindex_comm
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι κ : Type*} (e : V ≃ₗ[ℝ] W) (i : ι ≃ κ) (o : Orientation ℝ V ι) :
    Orientation.map κ e (Orientation.reindex ℝ V i o) =
      Orientation.reindex ℝ W i (Orientation.map ι e o) := by
  induction o using Module.Ray.ind with
  | h v hv =>
    simp only [Orientation.map_apply, Orientation.reindex_apply]
    have heq : (v.domDomCongr i).compLinearMap (e.symm : W →ₗ[ℝ] V) =
        (v.compLinearMap (e.symm : W →ₗ[ℝ] V)).domDomCongr i := by
      ext x
      rfl
    simp only [heq]

theorem orientation_map_inverse_trans_of_tangentOrientationEquiv
    {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (A B : V ≃ₗ[ℝ] E)
    (o : Orientation ℝ V (Fin (Module.finrank ℝ V)))
    {oA oB : Orientation ℝ E (Fin (Module.finrank ℝ E))}
    (hA : Topology.Manifold.tangentOrientationEquiv A o = oA)
    (hB : Topology.Manifold.tangentOrientationEquiv B o = oB) :
    Orientation.map (Fin n) (A.symm.trans B)
      (Orientation.reindex ℝ E (finCongr hn) oA) =
        Orientation.reindex ℝ E (finCongr hn) oB := by
  rw [orientation_map_reindex_comm]
  congr 1
  rw [← Topology.Manifold.tangentOrientationEquiv_self,
    Topology.Manifold.tangentOrientationEquiv_trans, ← hA,
    Topology.Manifold.tangentOrientationEquiv_symm, hB]

end DifferentialGeometry

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientationTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OrientationTransportVariation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Topology
namespace DifferentialGeometry.Topology.Manifold
variable {X E F : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tangentOrientationEquiv_eventually_eq (e : X → E ≃L[ℝ] F) (x : X)
    (he : ContinuousAt (fun y => (e y : E →L[ℝ] F)) x)
    (o : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    ∀ᶠ y in 𝓝 x, tangentOrientationEquiv (e y).toLinearEquiv o =
      tangentOrientationEquiv (e x).toLinearEquiv o := by
  let c : X → E ≃L[ℝ] E := fun y => (e y).trans (e x).symm
  have hc : ContinuousAt (fun y => (c y : E →L[ℝ] E)) x := by
    change ContinuousAt (fun y => ((e x).symm : F →L[ℝ] E).comp (e y : E →L[ℝ] F)) x
    exact continuousAt_const.clm_comp he
  have h := orientation_map_eventually_eq c x hc o
  filter_upwards [h] with y hy
  have h' : tangentOrientationEquiv (c y).toLinearEquiv o =
      tangentOrientationEquiv (c x).toLinearEquiv o := by
    simpa only [tangentOrientationEquiv_self] using hy
  have h'' := congrArg (tangentOrientationEquiv (e x).toLinearEquiv) h'
  have hcancel : ∀ z : X, (c z).toLinearEquiv.trans (e x).toLinearEquiv = (e z).toLinearEquiv := by
    intro z
    apply LinearEquiv.ext
    intro v
    exact (e x).apply_symm_apply ((e z) v)
  rw [← tangentOrientationEquiv_trans, ← tangentOrientationEquiv_trans,
    hcancel y, hcancel x] at h''
  exact h''

theorem tangentOrientationEquiv_symm_eventually_eq (e : X → E ≃L[ℝ] F) (x : X)
    (he : ContinuousAt (fun y => (e y : E →L[ℝ] F)) x)
    (o : Orientation ℝ F (Fin (Module.finrank ℝ F))) :
    ∀ᶠ y in 𝓝 x, tangentOrientationEquiv (e y).symm.toLinearEquiv o =
      tangentOrientationEquiv (e x).symm.toLinearEquiv o := by
  have h := tangentOrientationEquiv_eventually_eq e x he
    (tangentOrientationEquiv (e x).symm.toLinearEquiv o)
  filter_upwards [h] with y hy
  have hx : tangentOrientationEquiv (e x).toLinearEquiv
      (tangentOrientationEquiv (e x).symm.toLinearEquiv o) = o :=
    tangentOrientationEquiv_symm (e x).symm.toLinearEquiv o
  rw [hx] at hy
  have h' := congrArg (tangentOrientationEquiv (e y).symm.toLinearEquiv) hy
  have hc := tangentOrientationEquiv_symm (e y).toLinearEquiv
    (tangentOrientationEquiv (e x).symm.toLinearEquiv o)
  exact (h'.symm.trans hc)

theorem tangentOrientationEquiv_symm_locallyConstant_field (e : X → E ≃L[ℝ] F)
    (he : Continuous (fun y => (e y : E →L[ℝ] F)))
    (o : X → Orientation ℝ F (Fin (Module.finrank ℝ F))) (ho : IsLocallyConstant o) :
    IsLocallyConstant (fun y => tangentOrientationEquiv (e y).symm.toLinearEquiv (o y)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [ho.eventually_eq x,
    tangentOrientationEquiv_symm_eventually_eq e x he.continuousAt (o x)] with y hy heq
  rw [hy]
  exact heq
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OrientationTransportVariation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothOrientationPullback.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
variable {E H M F K N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
variable [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

theorem coordinateDifferentialEquiv_orientation_pullback (f : M → N)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (p : M)
    (x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source))
    (o : Orientation ℝ F (Fin (Module.finrank ℝ F))) :
    tangentOrientationEquiv (coordinateDifferentialEquiv I J f hbij p x).symm.toLinearEquiv
        (Orientation.map _ (preferredChartTangentEquiv J (f p) (f x.val) x.property.2).toLinearEquiv o) =
      Orientation.map _ (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv
        (tangentOrientationEquiv (differentialEquivOfBijective I J f hbij x.val).symm.toLinearEquiv o) := by
  rw [← tangentOrientationEquiv_self]
  rw [← tangentOrientationEquiv_trans]
  have he : (preferredChartTangentEquiv J (f p) (f x.val) x.property.2).toLinearEquiv.trans
      (coordinateDifferentialEquiv I J f hbij p x).symm.toLinearEquiv =
      (differentialEquivOfBijective I J f hbij x.val).symm.toLinearEquiv.trans
        (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change preferredChartTangentEquiv I p x.val x.property.1
      ((differentialEquivOfBijective I J f hbij x.val).symm
        ((preferredChartTangentEquiv J (f p) (f x.val) x.property.2).symm
          (preferredChartTangentEquiv J (f p) (f x.val) x.property.2 v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [he, tangentOrientationEquiv_trans, tangentOrientationEquiv_self]

def pullbackTangentOrientation (f : M → N)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x))
    (o : N → Orientation ℝ F (Fin (Module.finrank ℝ F))) (x : M) :
    Orientation ℝ E (Fin (Module.finrank ℝ E)) :=
  tangentOrientationEquiv (differentialEquivOfBijective I J f hbij x).symm.toLinearEquiv (o (f x))

theorem locallyConstant_neighborhood_of_eventually_eq {X Y : Type*} [TopologicalSpace X]
    (S : Opens X) (x : S) (g : S → Y) (h : ∀ᶠ y in 𝓝 x, g y = g x) :
    ∃ U : Opens X, ∃ hU : (U : Set X) ⊆ S,
      x.val ∈ U ∧ IsLocallyConstant (fun y : U => g ⟨y.val, hU y.property⟩) := by
  obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp h
  let U : Opens X := ⟨Subtype.val '' W, S.isOpen.isOpenMap_subtype_val W hWopen⟩
  have hU : (U : Set X) ⊆ S := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  refine ⟨U, hU, ⟨x, hxW, rfl⟩, ?_⟩
  have he : (fun y : U => g ⟨y.val, hU y.property⟩) = Function.const U (g x) := by
    funext y
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨z, hz, rfl⟩
    exact hW hz
  rw [he]
  exact IsLocallyConstant.const _

def orientationPullbackChartDomain (f : M → N) (hf : ContMDiff I J ∞ f) (p : M) : Opens M :=
  ⟨(chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source,
    (chartAt H p).open_source.inter ((chartAt K (f p)).open_source.preimage hf.continuous)⟩

def orientationPullbackChartPoint (f : M → N) (hf : ContMDiff I J ∞ f) (p : M) :
    orientationPullbackChartDomain I J f hf p :=
  ⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩

def orientationPullbackTargetRepresentation (f : M → N) (hf : ContMDiff I J ∞ f)
    (o : SmoothOrientation J N) (p : M)
    (x : orientationPullbackChartDomain I J f hf p) :
    Orientation ℝ F (Fin (Module.finrank ℝ F)) :=
  Orientation.map _ (preferredChartTangentEquiv J (f p) (f x.val) x.property.2).toLinearEquiv
    (o.val (f x.val))

private def orientationPullbackTargetPoint (f : M → N) (hf : ContMDiff I J ∞ f) (p : M) :
    orientationPullbackChartDomain I J f hf p → (chartAt K (f p)).source :=
  fun x => ⟨f x.val, x.property.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem orientationPullbackTargetPoint_continuous (f : M → N)
    (hf : ContMDiff I J ∞ f) (p : M) :
    Continuous (orientationPullbackTargetPoint I J f hf p) :=
  (hf.continuous.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem orientationPullbackTargetRepresentation_eq (f : M → N)
    (hf : ContMDiff I J ∞ f) (o : SmoothOrientation J N) (p : M) :
    orientationPullbackTargetRepresentation I J f hf o p =
      (fun y : (chartAt K (f p)).source =>
        Orientation.map _ (preferredChartTangentEquiv J (f p) y.val y.property).toLinearEquiv
          (o.val y.val)) ∘ orientationPullbackTargetPoint I J f hf p := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem orientationPullbackTargetRepresentation_locallyConstant (f : M → N)
    (hf : ContMDiff I J ∞ f) (o : SmoothOrientation J N) (p : M) :
    IsLocallyConstant (orientationPullbackTargetRepresentation I J f hf o p) := by
  rw [orientationPullbackTargetRepresentation_eq]
  exact (o.property (f p)).comp_continuous (orientationPullbackTargetPoint_continuous I J f hf p)

omit [FiniteDimensional ℝ F] in
theorem inverseOrientationField_eventually_eq {X : Type*} [TopologicalSpace X]
    (e : X → E ≃L[ℝ] F) (x : X)
    (he : ContinuousAt (fun y => (e y : E →L[ℝ] F)) x)
    (o : X → Orientation ℝ F (Fin (Module.finrank ℝ F))) (ho : IsLocallyConstant o) :
    ∀ᶠ y in 𝓝 x, tangentOrientationEquiv (e y).symm.toLinearEquiv (o y) =
      tangentOrientationEquiv (e x).symm.toLinearEquiv (o x) := by
  filter_upwards [ho.eventually_eq x,
    tangentOrientationEquiv_symm_eventually_eq e x he (o x)] with y hy heq
  rw [hy]
  exact heq

theorem pullbackTangentOrientation_eventually_eq (f : M → N)
    (hf : ContMDiff I J ∞ f) (hbij : ∀ x : M, Bijective (mfderiv I J f x))
    (o : SmoothOrientation J N) (p : M) :
    let S := orientationPullbackChartDomain I J f hf p
    let pS := orientationPullbackChartPoint I J f hf p
    let g : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun x =>
      Orientation.map _ (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv
        (pullbackTangentOrientation I J f hbij o.val x.val)
    ∀ᶠ x in 𝓝 pS, g x = g pS := by
  intro S pS g
  let C : S → E ≃L[ℝ] F := coordinateDifferentialEquiv I J f hbij p
  have hc : ContinuousAt (fun x : S => (C x : E →L[ℝ] F)) pS :=
    continuousAt_coordinateDifferentialEquiv I J f hf hbij p
  have hevent := inverseOrientationField_eventually_eq C pS hc
    (orientationPullbackTargetRepresentation I J f hf o p)
    (orientationPullbackTargetRepresentation_locallyConstant I J f hf o p)
  filter_upwards [hevent] with x hx
  exact (coordinateDifferentialEquiv_orientation_pullback I J f hbij p x (o.val (f x.val))).symm.trans
    (hx.trans (coordinateDifferentialEquiv_orientation_pullback I J f hbij p pS (o.val (f p))))

theorem pullbackTangentOrientation_localRepresentations (f : M → N)
    (hf : ContMDiff I J ∞ f) (hbij : ∀ x : M, Bijective (mfderiv I J f x))
    (o : SmoothOrientation J N) (p : M) :
    ∃ U : Opens M, ∃ hU : (U : Set M) ⊆ (chartAt H p).source,
      p ∈ U ∧ IsLocallyConstant (fun y : U =>
        Orientation.map _ (preferredChartTangentEquiv I p y.val (hU y.property)).toLinearEquiv
          (pullbackTangentOrientation I J f hbij o.val y.val)) := by
  let S : Opens M := ⟨(chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source,
    (chartAt H p).open_source.inter ((chartAt K (f p)).open_source.preimage hf.continuous)⟩
  let pS : S := ⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩
  let g : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun x =>
    Orientation.map _ (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv
      (pullbackTangentOrientation I J f hbij o.val x.val)
  have h : ∀ᶠ x in 𝓝 pS, g x = g pS := pullbackTangentOrientation_eventually_eq I J f hf hbij o p
  obtain ⟨U, hU, hpU, hg⟩ := locallyConstant_neighborhood_of_eventually_eq S pS g h
  exact ⟨U, fun y hy => (hU hy).1, hpU, hg⟩

def pullbackSmoothOrientation (f : M → N) (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (o : SmoothOrientation J N) :
    SmoothOrientation I M :=
  smoothOrientationOfLocalRepresentations I (pullbackTangentOrientation I J f hbij o.val)
    (pullbackTangentOrientation_localRepresentations I J f hf hbij o)

theorem pullbackSmoothOrientation_apply (f : M → N) (hf : ContMDiff I J ∞ f)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (o : SmoothOrientation J N) (x : M) :
    (pullbackSmoothOrientation I J f hf hbij o).val x =
      tangentOrientationEquiv (differentialEquivOfBijective I J f hbij x).symm.toLinearEquiv
        (o.val (f x)) := rfl
end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothOrientationPullback.lean ======
