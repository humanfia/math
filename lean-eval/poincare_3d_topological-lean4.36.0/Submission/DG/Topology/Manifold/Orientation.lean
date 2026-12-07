-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/Orientation/Basic.lean, DifferentialGeometry/Bundle/Orientation/Transport.lean, DifferentialGeometry/Bundle/Orientation/Cover.lean, DifferentialGeometry/Bundle/Orientation/Map.lean, DifferentialGeometry/Topology/Covering/Sections.lean, DifferentialGeometry/Bundle/Orientation/Section.lean, DifferentialGeometry/Topology/Manifold/CountableAtlas.lean, DifferentialGeometry/Topology/Manifold/Paths.lean, DifferentialGeometry/Topology/Manifold/Orientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Basic.Real.Sign
import Submission.DG.Bundle.Orientation.Classes
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Manifold.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/Orientation/Basic.lean ======
section


open Set Bundle
open scoped Topology
set_option autoImplicit false

namespace DifferentialGeometry.VectorBundle

variable {m : ℕ} {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : B → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

def IsCompatibleOrientation (o : ∀ x, Orientation ℝ (V x) (Fin m)) : Prop :=
  ∀ x : B, ∃ t : Trivialization F (π F V), ∃ _ht : MemTrivializationAtlas t,
    ∃ U ∈ 𝓝 x, ∃ hU : U ⊆ t.baseSet, ∃ p : Orientation ℝ F (Fin m),
      ∀ y (hy : y ∈ U),
        Orientation.map (Fin m) (t.continuousLinearEquivAt ℝ y (hU hy)).toLinearEquiv (o y) = p

theorem IsCompatibleOrientation.neg {o : ∀ x, Orientation ℝ (V x) (Fin m)}
    (ho : IsCompatibleOrientation (F := F) V o) :
    IsCompatibleOrientation (F := F) V (fun x => -o x) := by
  intro x
  obtain ⟨t, ht, U, hUx, hU, p, hp⟩ := ho x
  refine ⟨t, ht, U, hUx, hU, -p, ?_⟩
  intro y hy
  rw [Orientation.map_neg, hp y hy]

theorem isCompatibleOrientation_trivial (B : Type*) [TopologicalSpace B]
    (p : Orientation ℝ F (Fin m)) :
    IsCompatibleOrientation (F := F) (Bundle.Trivial B F) (fun _ => p) := by
  intro x
  refine ⟨Bundle.Trivial.trivialization B F, ⟨mem_singleton _⟩, univ, Filter.univ_mem,
    (fun _ _ => mem_univ _), p, ?_⟩
  intro y hy
  rw [Bundle.Trivial.continuousLinearEquivAt_trivialization]
  exact congrArg (fun q => q p) (Orientation.map_refl (Fin m))

end DifferentialGeometry.VectorBundle
end
-- ====== end DifferentialGeometry/Bundle/Orientation/Basic.lean ======

-- ====== begin DifferentialGeometry/Bundle/Orientation/Transport.lean ======
section




noncomputable section
open scoped Topology
namespace DifferentialGeometry.VectorBundle

variable {n : ℕ}

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace X]


@[instance_reducible]
def orientationTopology : TopologicalSpace (Orientation ℝ V (Fin n)) := ⊥

attribute [local instance] orientationTopology
local instance : DiscreteTopology (Orientation ℝ V (Fin n)) := ⟨rfl⟩

omit [FiniteDimensional ℝ V] in
theorem isLocallyConstant_det_sign (A : X → V ≃L[ℝ] V)
    (hA : Continuous (fun x => (A x : V →L[ℝ] V))) :
    IsLocallyConstant (fun x => Real.sign (A x : V →L[ℝ] V).det) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hd := (ContinuousLinearMap.continuous_det.comp hA).continuousAt (x := x)
  rcases lt_or_gt_of_ne ((A x).toLinearEquiv.isUnit_det'.ne_zero) with hn | hp
  · exact (hd.eventually_lt_const hn).mono
      (fun y hy => (Real.sign_of_neg hy).trans (Real.sign_of_neg hn).symm)
  · exact (hd.eventually_const_lt hp).mono
      (fun y hy => (Real.sign_of_pos hy).trans (Real.sign_of_pos hp).symm)

theorem continuous_orientation_transport (hdim : Module.finrank ℝ V = n)
    (A : X → V ≃L[ℝ] V) (hA : Continuous (fun x => (A x : V →L[ℝ] V))) :
    Continuous (fun z : X × Orientation ℝ V (Fin n) =>
      Orientation.map (Fin n) (A z.1).toLinearEquiv z.2) := by
  have hdet : Continuous (fun z : X × Orientation ℝ V (Fin n) =>
      (A z.1 : V →L[ℝ] V).det) :=
    (ContinuousLinearMap.continuous_det.comp hA).comp continuous_fst
  rw [continuous_iff_continuousAt]
  intro z
  have hne : (A z.1 : V →L[ℝ] V).det ≠ 0 :=
    (A z.1).toLinearEquiv.isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hn : ∀ᶠ w in 𝓝 z, (A w.1 : V →L[ℝ] V).det < 0 :=
      hdet.continuousAt.eventually_lt_const hneg
    apply ((continuous_of_discreteTopology : Continuous (fun o : Orientation ℝ V (Fin n) => -o)).comp continuous_snd).continuousAt.congr_of_eventuallyEq
    exact hn.mono (fun w hw =>
      ((w.2).map_eq_neg_iff_det_neg (A w.1).toLinearEquiv (by simpa using hdim.symm)).mpr hw)
  · have hp : ∀ᶠ w in 𝓝 z, 0 < (A w.1 : V →L[ℝ] V).det :=
      hdet.continuousAt.eventually_const_lt hpos
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    exact hp.mono (fun w hw => (map_orientation_eq_iff hdim w.2 (A w.1).toLinearEquiv).mpr hw)


theorem continuousOn_orientation_transport (hdim : Module.finrank ℝ V = n)
    (A : X → V ≃L[ℝ] V) {s : Set X}
    (hA : ContinuousOn (fun x => (A x : V →L[ℝ] V)) s) :
    ContinuousOn (fun z : X × Orientation ℝ V (Fin n) =>
      Orientation.map (Fin n) (A z.1).toLinearEquiv z.2) (s ×ˢ Set.univ) := by
  have hA' := continuousOn_iff_continuous_domRestrict.mp hA
  have h := continuous_orientation_transport hdim (fun x : s => A x) hA'
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun z : s ×ˢ (Set.univ : Set (Orientation ℝ V (Fin n))) =>
      (⟨z.val.1, z.property.1⟩, z.val.2) :
        s ×ˢ (Set.univ : Set (Orientation ℝ V (Fin n))) → s × Orientation ℝ V (Fin n)) :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  convert h.comp hc using 1
  rfl

end DifferentialGeometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Orientation/Transport.lean ======

-- ====== begin DifferentialGeometry/Bundle/Orientation/Cover.lean ======
section




noncomputable section
open Set Bundle
open scoped Topology
namespace DifferentialGeometry.VectorBundle

variable {n : ℕ}

variable {B F J : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

attribute [local instance] orientationTopology
local instance : DiscreteTopology (Orientation ℝ F (Fin n)) := ⟨rfl⟩

omit [FiniteDimensional ℝ F] in
theorem map_orientation_trans (A B : F ≃ₗ[ℝ] F) (o : Orientation ℝ F (Fin n)) :
    Orientation.map (Fin n) B (Orientation.map (Fin n) A o) =
      Orientation.map (Fin n) (A.trans B) o := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

def orientationChange (Z : VectorBundleCore ℝ B F J) (i j : J) (x : B) :
    Orientation ℝ F (Fin n) ≃ Orientation ℝ F (Fin n) :=
  Orientation.map (Fin n) ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x).toLinearEquiv


def orientationCore (Z : VectorBundleCore ℝ B F J) (hdim : Module.finrank ℝ F = n) :
    FiberBundleCore J B (Orientation ℝ F (Fin n)) where
  baseSet := Z.baseSet
  isOpen_baseSet := Z.isOpen_baseSet
  indexAt := Z.indexAt
  mem_baseSet_at := Z.mem_baseSet_at
  coordChange i j x := orientationChange Z i j x
  coordChange_self i x hx o := by
    have hid : ((Z.localTriv i).coordChangeL ℝ (Z.localTriv i) x).toLinearEquiv =
        LinearEquiv.refl ℝ F := by
      ext v
      change (Z.localTriv i).coordChangeL ℝ (Z.localTriv i) x v = v
      rw [Z.localTriv_coordChange_eq i i ⟨hx, hx⟩, Z.coordChange_self i x hx]
    simp [orientationChange, hid]
  coordChange_comp i j k x hx o := by
    have hcomp :
        ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x).toLinearEquiv.trans
          ((Z.localTriv j).coordChangeL ℝ (Z.localTriv k) x).toLinearEquiv =
        ((Z.localTriv i).coordChangeL ℝ (Z.localTriv k) x).toLinearEquiv := by
      ext v
      change (Z.localTriv j).coordChangeL ℝ (Z.localTriv k) x
        ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x v) =
        (Z.localTriv i).coordChangeL ℝ (Z.localTriv k) x v
      rw [Z.localTriv_coordChange_eq i j ⟨hx.1.1, hx.1.2⟩,
        Z.localTriv_coordChange_eq j k ⟨hx.1.2, hx.2⟩,
        Z.localTriv_coordChange_eq i k ⟨hx.1.1, hx.2⟩]
      exact Z.coordChange_comp i j k x hx v
    change Orientation.map (Fin n) _ (Orientation.map (Fin n) _ o) = _
    rw [map_orientation_trans, hcomp]
    rfl
  continuousOn_coordChange i j := by
    apply continuousOn_orientation_transport hdim
    apply (Z.continuousOn_coordChange i j).congr
    intro x hx
    exact ContinuousLinearMap.ext (fun v => Z.localTriv_coordChange_eq i j hx v)


theorem orientationCore_isCoveringMap (Z : VectorBundleCore ℝ B F J)
    (hdim : Module.finrank ℝ F = n) : IsCoveringMap (orientationCore Z hdim).proj :=
  FiberBundle.isCoveringMap


theorem orientationChange_locallyConstant (Z : VectorBundleCore ℝ B F J)
    (hdim : Module.finrank ℝ F = n) (i j : J) (o : Orientation ℝ F (Fin n)) :
    IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => orientationChange Z i j x o) := by
  have hAon : ContinuousOn (fun x =>
      ((Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x : F →L[ℝ] F))
      (Z.baseSet i ∩ Z.baseSet j) := by
    apply (Z.continuousOn_coordChange i j).congr
    intro x hx
    exact ContinuousLinearMap.ext (fun v => Z.localTriv_coordChange_eq i j hx v)
  apply (IsLocallyConstant.iff_continuous _).mpr
  have hA := continuousOn_iff_continuous_domRestrict.mp hAon
  convert (continuous_orientation_transport hdim
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => (Z.localTriv i).coordChangeL ℝ (Z.localTriv j) x)
    hA).comp (continuous_id.prodMk (continuous_const (y := o))) using 1
  rfl

theorem orientationChange_isLocallyConstant (Z : VectorBundleCore ℝ B F J)
    (hdim : Module.finrank ℝ F = n) (i j : J) (o : Orientation ℝ F (Fin n)) :
    IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => orientationChange Z i j x o) :=
  orientationChange_locallyConstant Z hdim i j o

end DifferentialGeometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Orientation/Cover.lean ======

-- ====== begin DifferentialGeometry/Bundle/Orientation/Map.lean ======
section




namespace DifferentialGeometry.VectorBundle

theorem map_orientation_trans_between {n : ℕ} {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (f : A ≃ₗ[ℝ] B) (g : B ≃ₗ[ℝ] C)
    (o : Orientation ℝ A (Fin n)) :
    Orientation.map (Fin n) g (Orientation.map (Fin n) f o) =
      Orientation.map (Fin n) (f.trans g) o := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

end DifferentialGeometry.VectorBundle
end
-- ====== end DifferentialGeometry/Bundle/Orientation/Map.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/Sections.lean ======
section


namespace DifferentialGeometry.Topology.Covering

theorem exists_unique_section {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) (b : B) (e : E) (he : p e = b) :
    ∃! s : C(B, E), s b = e ∧ Function.RightInverse s p := by
  obtain ⟨s, ⟨hs, hproj⟩, huniq⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id B) b e he
  refine ⟨s, ⟨hs, congrFun hproj⟩, ?_⟩
  intro t ht
  exact huniq t ⟨ht.1, funext ht.2⟩

end DifferentialGeometry.Topology.Covering
end
-- ====== end DifferentialGeometry/Topology/Covering/Sections.lean ======

-- ====== begin DifferentialGeometry/Bundle/Orientation/Section.lean ======
section




noncomputable section
open Set Bundle
open scoped Topology
namespace DifferentialGeometry.VectorBundle

variable {n : ℕ}

variable {B F J : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

attribute [local instance] orientationTopology
local instance : DiscreteTopology (Orientation ℝ F (Fin n)) := ⟨rfl⟩

theorem orientationCore_localTriv (Z : VectorBundleCore ℝ B F J)
    (hdim : Module.finrank ℝ F = n) (i : J) (x : B) (hx : x ∈ Z.baseSet i)
    (o : Orientation ℝ (Z.Fiber x) (Fin n)) :
    ((orientationCore Z hdim).localTriv i ⟨x, o⟩).2 =
      Orientation.map (Fin n) ((Z.localTriv i).continuousLinearEquivAt ℝ x hx).toLinearEquiv o := by
  change Orientation.map (Fin n)
    ((Z.localTriv (Z.indexAt x)).coordChangeL ℝ (Z.localTriv i) x).toLinearEquiv o = _
  congr 2
  apply LinearEquiv.ext
  intro v
  change (Z.localTriv (Z.indexAt x)).coordChangeL ℝ (Z.localTriv i) x v =
    (Z.localTriv i).continuousLinearEquivAt ℝ x hx v
  rw [Z.localTriv_coordChange_eq (Z.indexAt x) i ⟨Z.mem_baseSet_at x, hx⟩]
  rw [(Z.localTriv i).coe_continuousLinearEquivAt_eq (R := ℝ) hx,
    Z.localTriv_continuousLinearMapAt hx]
  rfl


theorem compatibleOrientation_of_section (Z : VectorBundleCore ℝ B F J)
    (hdim : Module.finrank ℝ F = n) (s : C(B, (orientationCore Z hdim).TotalSpace))
    (hs : Function.RightInverse s (orientationCore Z hdim).proj) :
    IsCompatibleOrientation (F := F) Z.Fiber (fun x => (s x).2) := by
  intro x
  let t := (orientationCore Z hdim).localTrivAt x
  have hxsource : s x ∈ t.source := by
    change (s x).1 ∈ Z.baseSet (Z.indexAt x)
    have hsp : (s x).1 = x := hs x
    rw [hsp]
    exact Z.mem_baseSet_at x
  have hcont : ContinuousAt (fun y => (t (s y)).2) x :=
    (t.continuousAt hxsource).snd.comp s.continuous.continuousAt
  have heq : ∀ᶠ y in 𝓝 x, (t (s y)).2 = (t (s x)).2 :=
    hcont.eventually (isOpen_discrete {((t (s x)).2)} |>.mem_nhds rfl)
  let U := Z.baseSet (Z.indexAt x) ∩ {y | (t (s y)).2 = (t (s x)).2}
  have hUx : U ∈ 𝓝 x :=
    Filter.inter_mem ((Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x)) heq
  refine ⟨trivializationAt F Z.Fiber x, inferInstance, U, hUx,
    (fun y hy => hy.1), (t (s x)).2, ?_⟩
  intro y hy
  have hsy : s y = ⟨y, (s y).2⟩ := by
    cases h : s y with
    | mk b o =>
      have hb : b = y := by simpa [h] using hs y
      subst b
      rfl
  have hybase : y ∈ Z.baseSet (Z.indexAt x) := hy.1
  exact (orientationCore_localTriv Z hdim (Z.indexAt x) y hybase (s y).2).symm.trans
    (by change (t ⟨y, (s y).2⟩).2 = _; rw [← hsy]; exact hy.2)

theorem exists_compatible_orientation_of_simply_connected
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (Z : VectorBundleCore ℝ B F J) (hdim : Module.finrank ℝ F = n) :
    ∃ o : ∀ x, Orientation ℝ (Z.Fiber x) (Fin n), IsCompatibleOrientation (F := F) Z.Fiber o := by
  let b : B := Classical.choice inferInstance
  let basis : Module.Basis (Fin n) ℝ F :=
    (Module.finBasis ℝ F).reindex (finCongr hdim)
  obtain ⟨s, ⟨_, hs⟩, _⟩ := DifferentialGeometry.Topology.Covering.exists_unique_section
    (orientationCore_isCoveringMap Z hdim) b ⟨b, basis.orientation⟩ rfl
  exact ⟨fun x => (s x).2, compatibleOrientation_of_section Z hdim s hs⟩

end DifferentialGeometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Orientation/Section.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CountableAtlas.lean ======
section


namespace DifferentialGeometry.Topology.Manifold


theorem secondCountableTopology_of_compact {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [SecondCountableTopology E] [CompactSpace M] :
    SecondCountableTopology M := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt E x).source) (fun x => (chartAt E x).open_source)
    (show (Set.univ : Set M) ⊆ ⋃ x, (chartAt E x).source from
      fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  exact ChartedSpace.secondCountable_of_countable_cover E
    (Set.eq_univ_of_subset hs rfl) s.countable_toSet

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/CountableAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Paths.lean ======
section


namespace DifferentialGeometry.Topology.Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

include E in
theorem pathConnectedSpace_of_connected [ConnectedSpace M] : PathConnectedSpace M := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

theorem paths_homotopicRel [SimplyConnectedSpace M] {x y : M} (γ δ : Path x y) :
    γ.toContinuousMap.HomotopicRel δ.toContinuousMap {0, 1} :=
  SimplyConnectedSpace.paths_homotopic γ δ

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/Paths.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Orientation.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

def tangentChartEquiv (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    TangentSpace I x ≃ₗ[ℝ] E :=
  (trivializationAt E (TangentSpace I) p).linearEquivAt ℝ x hx

structure ManifoldOrientation (n : ℕ) [FiniteDimensional ℝ E] where
  dimension_eq : Module.finrank ℝ E = n
  orientation : (x : M) → Orientation ℝ (TangentSpace I x) (Fin n)
  locally_constant : ∀ p x : M,
    ∀ hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet,
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ hU : U ⊆ (trivializationAt E (TangentSpace I) p).baseSet,
      ∀ y : M, ∀ hy : y ∈ U,
        Orientation.map (Fin n) (tangentChartEquiv I M p y (hU hy)) (orientation y) =
          Orientation.map (Fin n) (tangentChartEquiv I M p x hx) (orientation x)

namespace ManifoldOrientation

variable {I M} {n : ℕ} [FiniteDimensional ℝ E]

@[ext]
theorem ext {o₁ o₂ : ManifoldOrientation I M n}
    (h : ∀ x, o₁.orientation x = o₂.orientation x) : o₁ = o₂ := by
  cases o₁
  cases o₂
  congr
  exact funext h

def inChart (o : ManifoldOrientation I M n) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    Orientation ℝ E (Fin n) :=
  Orientation.map (Fin n) (tangentChartEquiv I M p x hx) (o.orientation x)

def opposite (o : ManifoldOrientation I M n) : ManifoldOrientation I M n where
  dimension_eq := o.dimension_eq
  orientation x := -o.orientation x
  locally_constant p x hx := by
    obtain ⟨U, hUopen, hxU, hU, h⟩ := o.locally_constant p x hx
    refine ⟨U, hUopen, hxU, hU, fun y hy ↦ ?_⟩
    simpa only [Orientation.map_neg] using congrArg Neg.neg (h y hy)

@[simp]
theorem opposite_orientation (o : ManifoldOrientation I M n) (x : M) :
    o.opposite.orientation x = -o.orientation x := rfl

@[simp]
theorem opposite_opposite (o : ManifoldOrientation I M n) :
    o.opposite.opposite = o := by
  apply ManifoldOrientation.ext
  intro x
  exact neg_neg (o.orientation x)

theorem eq_of_eq_at [PreconnectedSpace M] {n : ℕ}
    (o₁ o₂ : ManifoldOrientation I M n) (x₀ : M)
    (h₀ : o₁.orientation x₀ = o₂.orientation x₀) : o₁ = o₂ := by
  have hbase : ∀ x : M, x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    intro x
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H x
  have hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      (o₁.orientation y = o₂.orientation y ↔ o₁.orientation x = o₂.orientation x) := by
    intro x
    obtain ⟨U₁, hU₁o, hx₁, hU₁s, h₁⟩ := o₁.locally_constant x x (hbase x)
    obtain ⟨U₂, hU₂o, hx₂, hU₂s, h₂⟩ := o₂.locally_constant x x (hbase x)
    refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₁, hx₂⟩, fun y hy => ?_⟩
    obtain ⟨hy₁, hy₂⟩ := hy
    have hcc : tangentChartEquiv I M x y (hU₁s hy₁) =
        tangentChartEquiv I M x y (hU₂s hy₂) := by
      rw [Subsingleton.elim (hU₁s hy₁) (hU₂s hy₂)]
    have e₁ : Orientation.map (Fin n) (tangentChartEquiv I M x y (hU₂s hy₂)) (o₁.orientation y)
        = Orientation.map (Fin n) (tangentChartEquiv I M x x (hbase x)) (o₁.orientation x) := by
      rw [← hcc]
      exact h₁ y hy₁
    have e₂ := h₂ y hy₂
    constructor
    · intro hyy
      have h1 : Orientation.map (Fin n) (tangentChartEquiv I M x y (hU₂s hy₂))
            (o₁.orientation y)
          = Orientation.map (Fin n) (tangentChartEquiv I M x y (hU₂s hy₂)) (o₂.orientation y) := by
        rw [hyy]
      exact (Orientation.map (Fin n) (tangentChartEquiv I M x x (hbase x))).injective
        (e₁.symm.trans (h1.trans e₂))
    · intro hxx
      have h1 : Orientation.map (Fin n) (tangentChartEquiv I M x x (hbase x)) (o₁.orientation x)
          = Orientation.map (Fin n) (tangentChartEquiv I M x x (hbase x)) (o₂.orientation x) := by
        rw [hxx]
      exact (Orientation.map (Fin n) (tangentChartEquiv I M x y (hU₂s hy₂))).injective
        (e₁.trans (h1.trans e₂.symm))
  have hSopen : IsOpen {x : M | o₁.orientation x = o₂.orientation x} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hUo, hxU, hU⟩ := hlocal x
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) (fun y hy => (hU y hy).mpr hx)
  have hScompl : IsOpen {x : M | o₁.orientation x = o₂.orientation x}ᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hUo, hxU, hU⟩ := hlocal x
    exact Filter.mem_of_superset (hUo.mem_nhds hxU) (fun y hy hys => hx ((hU y hy).mp hys))
  have hSc : IsClopen {x : M | o₁.orientation x = o₂.orientation x} :=
    ⟨isOpen_compl_iff.mp hScompl, hSopen⟩
  have hx₀ : x₀ ∈ ({x : M | o₁.orientation x = o₂.orientation x} : Set M) := h₀
  rcases isClopen_iff.mp hSc with hE | hU
  · rw [hE] at hx₀
    exact absurd hx₀ (Set.notMem_empty x₀)
  · apply ManifoldOrientation.ext
    intro x
    have hx : x ∈ ({x : M | o₁.orientation x = o₂.orientation x} : Set M) := by
      rw [hU]
      exact Set.mem_univ x
    exact hx


end ManifoldOrientation

section RestrictOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem tangentChartEquiv_restrictOpen (U : TopologicalSpace.Opens M) (p x : U)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (hxM : x.1 ∈ (trivializationAt E (TangentSpace I) p.1).baseSet) :
    tangentChartEquiv I U p x hx = tangentChartEquiv I M p.1 x.1 hxM := by
  have hu : x ∈ (chartAt H p).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hm : x.1 ∈ (chartAt H p.1).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxM
  have hd : mfderiv I 𝓘(ℝ, E) (extChartAt I p : U → E) x =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p.1 : M → E) x.1 :=
    DifferentialGeometry.mfderiv_restrict_open (extChartAt I p.1 : M → E) U x
  have hc : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x =
      (trivializationAt E (TangentSpace I) p.1).continuousLinearMapAt ℝ x.1 := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hu,
      TangentBundle.continuousLinearMapAt_trivializationAt hm]
    exact hd
  apply LinearEquiv.ext
  intro v
  calc
    tangentChartEquiv I U p x hx v =
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt E (TangentSpace I) p) hx v).symm
    _ = (trivializationAt E (TangentSpace I) p.1).continuousLinearMapAt ℝ x.1 v :=
      congrArg (fun A : E →L[ℝ] E => A v) hc
    _ = tangentChartEquiv I M p.1 x.1 hxM v :=
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ
        (trivializationAt E (TangentSpace I) p.1) hxM v

namespace ManifoldOrientation

def restrictOpen (o : ManifoldOrientation I M n) (U : TopologicalSpace.Opens M) :
    ManifoldOrientation I U n where
  dimension_eq := o.dimension_eq
  orientation x := o.orientation x.1
  locally_constant := by
    intro p x hx
    have hxM : x.1 ∈ (trivializationAt E (TangentSpace I) p.1).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
    obtain ⟨V, hVo, hxV, hVm, hV⟩ := o.locally_constant p.1 x.1 hxM
    let W : Set U := Subtype.val ⁻¹' V
    have hWm : W ⊆ (trivializationAt E (TangentSpace I) p).baseSet := by
      intro y hy
      simpa only [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
        OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hVm hy
    refine ⟨W, hVo.preimage continuous_subtype_val, hxV, hWm, fun y hy => ?_⟩
    rw [tangentChartEquiv_restrictOpen U p y (hWm hy) (hVm hy),
      tangentChartEquiv_restrictOpen U p x hx hxM]
    exact hV y.1 hy

@[simp]
theorem restrictOpen_orientation (o : ManifoldOrientation I M n) (U : TopologicalSpace.Opens M)
    (x : U) : (o.restrictOpen U).orientation x = o.orientation x.1 := rfl

end ManifoldOrientation

end RestrictOpen

private theorem orientation_map_trans
    {A F G : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {n : ℕ} (e : A ≃ₗ[ℝ] F) (f : F ≃ₗ[ℝ] G) (o : Orientation ℝ A (Fin n)) :
    Orientation.map (Fin n) (e.trans f) o =
      Orientation.map (Fin n) f (Orientation.map (Fin n) e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

end DifferentialGeometry

namespace Diffeomorph

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ G H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold K ∞ P]
  {n : ℕ}

def preservesOrientation (f : M ≃ₘ⟮I, J⟯ N)
    (oM : ManifoldOrientation I M n) (oN : ManifoldOrientation J N n) : Prop :=
  ∀ x, Orientation.map (Fin n)
    (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    (oM.orientation x) = oN.orientation (f x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mfderivLinearEquiv_refl (x : M) :
    ((Diffeomorph.refl I M ∞).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.refl ℝ (TangentSpace I x) := by
  ext v
  change mfderiv I I id x v = v
  simp only [mfderiv_id, ContinuousLinearMap.id_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [FiniteDimensional ℝ G] [IsManifold K ∞ P] in
private theorem mfderivLinearEquiv_trans (f : M ≃ₘ⟮I, J⟯ N)
    (g : N ≃ₘ⟮J, K⟯ P) (x : M) :
    ((f.trans g).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans
        (g.mfderivToContinuousLinearEquiv (by simp) (f x)).toLinearEquiv := by
  ext v
  exact mfderiv_comp_apply x (g.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x) v

theorem preservesOrientation_refl (o : ManifoldOrientation I M n) :
    (Diffeomorph.refl I M ∞).preservesOrientation o o := by
  intro x
  erw [mfderivLinearEquiv_refl, Orientation.map_refl]
  rfl

theorem preservesOrientation_trans {f : M ≃ₘ⟮I, J⟯ N} {g : N ≃ₘ⟮J, K⟯ P}
    {oM : ManifoldOrientation I M n} {oN : ManifoldOrientation J N n}
    {oP : ManifoldOrientation K P n}
    (hf : f.preservesOrientation oM oN) (hg : g.preservesOrientation oN oP) :
    (f.trans g).preservesOrientation oM oP := by
  intro x
  erw [mfderivLinearEquiv_trans, orientation_map_trans, hf x, hg (f x)]
  rfl

theorem preservesOrientation_symm {f : M ≃ₘ⟮I, J⟯ N}
    {oM : ManifoldOrientation I M n} {oN : ManifoldOrientation J N n}
    (hf : f.preservesOrientation oM oN) : f.symm.preservesOrientation oN oM := by
  intro y
  apply (Orientation.map (Fin n)
    (f.mfderivToContinuousLinearEquiv (by simp) (f.symm y)).toLinearEquiv).injective
  rw [hf (f.symm y)]
  have h := congrArg (fun e ↦ Orientation.map (Fin n) e (oN.orientation y))
    (mfderivLinearEquiv_trans f.symm f y)
  erw [f.symm_trans_self, mfderivLinearEquiv_refl, Orientation.map_refl,
    orientation_map_trans] at h
  convert! h.symm using 1
  congr 1
  exact f.apply_symm_apply y

theorem preservesOrientation_opposite {f : M ≃ₘ⟮I, J⟯ N}
    {oM : ManifoldOrientation I M n} {oN : ManifoldOrientation J N n}
    (hf : f.preservesOrientation oM oN) :
    f.preservesOrientation oM.opposite oN.opposite := by
  intro x
  simpa only [ManifoldOrientation.opposite_orientation, Orientation.map_neg] using
    congrArg Neg.neg (hf x)

end Diffeomorph

namespace DifferentialGeometry.Topology.Manifold

open Bundle Manifold
open scoped Manifold ContDiff

theorem exists_tangent_orientation_of_simply_connected
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [SimplyConnectedSpace M] (hdim : Module.finrank ℝ E = 3) :
    ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 3),
      DifferentialGeometry.VectorBundle.IsCompatibleOrientation
        (F := E) (TangentSpace 𝓘(ℝ, E)) o := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact DifferentialGeometry.VectorBundle.exists_compatible_orientation_of_simply_connected
    (tangentBundleCore 𝓘(ℝ, E) M) hdim

theorem exists_manifoldOrientation_of_compatibleOrientation
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin n))
    (ho : DifferentialGeometry.VectorBundle.IsCompatibleOrientation
      (F := E) (TangentSpace 𝓘(ℝ, E)) o) :
    Nonempty (ManifoldOrientation (𝓘(ℝ, E)) M n) := by
  classical
  refine ⟨{ dimension_eq := hdim, orientation := o, locally_constant := ?_ }⟩
  intro p x hx
  obtain ⟨t, ht, U, hUx, hU, q, hq⟩ := ho x
  have ht_mem : MemTrivializationAtlas t := ht
  let S : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace 𝓘(ℝ, E)) → M) :=
    trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hSinst : MemTrivializationAtlas S := by
    change MemTrivializationAtlas (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)
    infer_instance
  let C : M → E ≃L[ℝ] E := fun y => Trivialization.coordChangeL ℝ t S y
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := by simpa using hdim.symm
  have hxS : x ∈ S.baseSet := hx
  have hxT : x ∈ t.baseSet := hU (mem_of_mem_nhds hUx)
  have hcont : ContinuousOn (fun y : M =>
      (Trivialization.coordChangeL ℝ t S y : E →L[ℝ] E)) (t.baseSet ∩ S.baseSet) :=
    continuousOn_coordChange (R := ℝ) (B := M) (F := E)
      (E := TangentSpace 𝓘(ℝ, E)) t S
  have hC : ContinuousAt (fun y => (C y : E →L[ℝ] E)) x :=
    hcont.continuousAt ((t.open_baseSet.inter S.open_baseSet).mem_nhds ⟨hxT, hxS⟩)
  have hqL : ∀ y (hy : y ∈ U),
      Orientation.map (Fin n) (t.linearEquivAt ℝ y (hU hy)) (o y) = q := by
    intro y hy
    have h := hq y hy
    rwa [show (t.continuousLinearEquivAt ℝ y (hU hy)).toLinearEquiv =
      t.linearEquivAt ℝ y (hU hy) from LinearEquiv.ext fun v => rfl] at h
  have hdet : ContinuousAt
      (fun y => LinearMap.det (((C y).toLinearEquiv) : E →ₗ[ℝ] E)) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hC
  have hxC : LinearMap.det (((C x).toLinearEquiv) : E →ₗ[ℝ] E) ≠ 0 :=
    (C x).toLinearEquiv.isUnit_det'.ne_zero
  have htrans (y : M) (hyT : y ∈ t.baseSet) (hyS : y ∈ S.baseSet) :
      (S.linearEquivAt ℝ y hyS) =
        (t.linearEquivAt ℝ y hyT).trans ((C y).toLinearEquiv) := by
    have hC' : (C y).toLinearEquiv =
        (t.linearEquivAt ℝ y hyT).symm.trans (S.linearEquivAt ℝ y hyS) :=
      LinearEquiv.coe_injective (Trivialization.coe_coordChangeL (R := ℝ) t S ⟨hyT, hyS⟩)
    calc (S.linearEquivAt ℝ y hyS)
        = (t.linearEquivAt ℝ y hyT).trans
            ((t.linearEquivAt ℝ y hyT).symm.trans (S.linearEquivAt ℝ y hyS)) := by
          rw [← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
      _ = (t.linearEquivAt ℝ y hyT).trans ((C y).toLinearEquiv) := by rw [← hC']
  rcases lt_or_gt_of_ne hxC with hneg | hpos
  · have hmem : {y : M | y ∈ U ∧ y ∈ S.baseSet ∧
        LinearMap.det (((C y).toLinearEquiv) : E →ₗ[ℝ] E) < 0} ∈ 𝓝 x :=
      Filter.inter_mem hUx
        (Filter.inter_mem (S.open_baseSet.mem_nhds hxS)
          (hdet.eventually (isOpen_Iio.mem_nhds hneg)))
    obtain ⟨U', hU'sub, hU'open, hxU'⟩ := mem_nhds_iff.mp hmem
    refine ⟨U', hU'open, hxU', fun y hy => (hU'sub hy).2.1, fun y hy => ?_⟩
    obtain ⟨hyU, hyS, hyneg⟩ := hU'sub hy
    have hyT : y ∈ t.baseSet := hU hyU
    have hmapy : Orientation.map (Fin n) (S.linearEquivAt ℝ y hyS) (o y) = -q := by
      rw [htrans y hyT hyS, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between,
        hqL y hyU, (Orientation.map_eq_neg_iff_det_neg q (C y).toLinearEquiv hcard).2 hyneg]
    have hmapx : Orientation.map (Fin n) (S.linearEquivAt ℝ x hxS) (o x) = -q := by
      rw [htrans x hxT hxS, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between,
        hqL x (mem_of_mem_nhds hUx),
        (Orientation.map_eq_neg_iff_det_neg q (C x).toLinearEquiv hcard).2 hneg]
    simp only [tangentChartEquiv]
    rw [hmapy, hmapx]
  · have hmem : {y : M | y ∈ U ∧ y ∈ S.baseSet ∧
        0 < LinearMap.det (((C y).toLinearEquiv) : E →ₗ[ℝ] E)} ∈ 𝓝 x :=
      Filter.inter_mem hUx
        (Filter.inter_mem (S.open_baseSet.mem_nhds hxS)
          (hdet.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos))))
    obtain ⟨U', hU'sub, hU'open, hxU'⟩ := mem_nhds_iff.mp hmem
    refine ⟨U', hU'open, hxU', fun y hy => (hU'sub hy).2.1, fun y hy => ?_⟩
    obtain ⟨hyU, hyS, hypos⟩ := hU'sub hy
    have hyT : y ∈ t.baseSet := hU hyU
    have hmapy : Orientation.map (Fin n) (S.linearEquivAt ℝ y hyS) (o y) = q := by
      rw [htrans y hyT hyS, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between,
        hqL y hyU, (Orientation.map_eq_iff_det_pos q (C y).toLinearEquiv hcard).2 hypos]
    have hmapx : Orientation.map (Fin n) (S.linearEquivAt ℝ x hxS) (o x) = q := by
      rw [htrans x hxT hxS, ← DifferentialGeometry.VectorBundle.map_orientation_trans_between,
        hqL x (mem_of_mem_nhds hUx),
        (Orientation.map_eq_iff_det_pos q (C x).toLinearEquiv hcard).2 hpos]
    simp only [tangentChartEquiv]
    rw [hmapy, hmapx]

theorem isCompatibleOrientation_of_manifoldOrientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (o : ManifoldOrientation I M n) :
    DifferentialGeometry.VectorBundle.IsCompatibleOrientation (F := E) (TangentSpace I)
      o.orientation := by
  intro x
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ..
  obtain ⟨U, hUopen, hxU, hUsub, hconst⟩ := o.locally_constant x x hx
  refine ⟨trivializationAt E (TangentSpace I) x, inferInstance, U, hUopen.mem_nhds hxU, hUsub,
    Orientation.map (Fin n) (tangentChartEquiv I M x x hx) (o.orientation x), ?_⟩
  intro y hy
  have hL : ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ y (hUsub hy)).toLinearEquiv =
      tangentChartEquiv I M x y (hUsub hy) :=
    LinearEquiv.ext fun _ => rfl
  rw [hL]
  exact hconst y hy

theorem nonempty_manifoldOrientation_iff_exists_compatibleOrientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) :
    Nonempty (ManifoldOrientation 𝓘(ℝ, E) M n) ↔
      ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin n),
        DifferentialGeometry.VectorBundle.IsCompatibleOrientation (F := E)
          (TangentSpace 𝓘(ℝ, E)) o := by
  constructor
  · rintro ⟨o⟩
    exact ⟨o.orientation,
      isCompatibleOrientation_of_manifoldOrientation (I := 𝓘(ℝ, E)) (M := M) (o := o)⟩
  · rintro ⟨o, ho⟩
    exact exists_manifoldOrientation_of_compatibleOrientation hdim o ho

theorem exists_manifoldOrientation_of_simply_connected
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [SimplyConnectedSpace M] {n : ℕ} (hdim : Module.finrank ℝ E = n) :
    Nonempty (ManifoldOrientation (𝓘(ℝ, E)) M n) := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨o, ho⟩ :=
    DifferentialGeometry.VectorBundle.exists_compatible_orientation_of_simply_connected
      (tangentBundleCore 𝓘(ℝ, E) M) hdim
  exact exists_manifoldOrientation_of_compatibleOrientation hdim o ho

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Orientation.lean ======
