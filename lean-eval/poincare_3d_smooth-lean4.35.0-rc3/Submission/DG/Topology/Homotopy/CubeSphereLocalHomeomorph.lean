-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/OpenCollapseLocalHomeomorph.lean, DifferentialGeometry/Topology/Homotopy/CubeSphereLocalHomeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Submission.DG.Topology.Homotopy.CubeCompactification
import Submission.DG.Topology.Homotopy.CubeSphereProjection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/OpenCollapseLocalHomeomorph.lean ======
section


noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

variable {Y : Type u}

theorem openCollapse_eq_of_mem {U : Set Y} {x y : Y} (hx : x ∈ U)
    (h : openCollapse U y = openCollapse U x) : y = x := by
  classical
  rw [show openCollapse U x = (⟨x, hx⟩ : U) from openCollapse_of_mem U ⟨x, hx⟩] at h
  by_cases hy : y ∈ U
  · rw [show openCollapse U y = (⟨y, hy⟩ : U) from openCollapse_of_mem U ⟨y, hy⟩] at h
    exact congrArg Subtype.val (OnePoint.coe_injective h)
  · rw [openCollapse_of_notMem U hy] at h
    exact False.elim (OnePoint.coe_ne_infty (⟨x, hx⟩ : U) h.symm)

theorem openCollapse_injOn (U : Set Y) : InjOn (openCollapse U) U :=
  fun _ hx _ _ h => (openCollapse_eq_of_mem hx h.symm).symm

def openCollapseOpenPartialHomeomorph [TopologicalSpace Y] [Nonempty Y]
    (U : Set Y) (hU : IsOpen U) : OpenPartialHomeomorph Y (OnePoint U) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((openCollapse_injOn U).toPartialEquiv (openCollapse U) U)
    (by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun y : U => openCollapse U y)
      have heq : (fun y : U => openCollapse U y) = fun y : U => (y : OnePoint U) :=
        funext (openCollapse_of_mem U)
      rw [heq]
      exact OnePoint.continuous_coe)
    (by
      change IsOpenMap (fun y : U => openCollapse U y)
      have heq : (fun y : U => openCollapse U y) = fun y : U => (y : OnePoint U) :=
        funext (openCollapse_of_mem U)
      rw [heq]
      exact OnePoint.isOpenMap_coe)
    hU

theorem openCollapseOpenPartialHomeomorph_apply [TopologicalSpace Y] [Nonempty Y]
    (U : Set Y) (hU : IsOpen U) (y : Y) :
    openCollapseOpenPartialHomeomorph U hU y = openCollapse U y := rfl

theorem openCollapseOpenPartialHomeomorph_source [TopologicalSpace Y] [Nonempty Y]
    (U : Set Y) (hU : IsOpen U) : (openCollapseOpenPartialHomeomorph U hU).source = U := rfl

theorem openCollapseOpenPartialHomeomorph_target [TopologicalSpace Y] [Nonempty Y]
    (U : Set Y) (hU : IsOpen U) :
    (openCollapseOpenPartialHomeomorph U hU).target = {OnePoint.infty}ᶜ := by
  change openCollapse U '' U = {OnePoint.infty}ᶜ
  rw [OnePoint.compl_infty]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, (openCollapse_of_mem U ⟨y, hy⟩).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, y.property, openCollapse_of_mem U y⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/OpenCollapseLocalHomeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubeSphereLocalHomeomorph.lean ======
section


noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

def cubeSphereProjectionOpenPartialHomeomorph (n : ℕ) :
    OpenPartialHomeomorph (Fin (n + 1) → unitInterval)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  (openCollapseOpenPartialHomeomorph (cubeInterior (Fin (n + 1))) (isOpen_cubeInterior _)).transHomeomorph
    (cubeInteriorSphereHomeomorph n)

theorem cubeSphereProjectionOpenPartialHomeomorph_apply (n : ℕ) (x : Fin (n + 1) → unitInterval) :
    cubeSphereProjectionOpenPartialHomeomorph n x = cubeSphereProjection n x := rfl

theorem cubeSphereProjectionOpenPartialHomeomorph_source (n : ℕ) :
    (cubeSphereProjectionOpenPartialHomeomorph n).source = cubeInterior (Fin (n + 1)) := rfl

theorem cubeSphereProjection_eq_of_mem (n : ℕ) {x y : Fin (n + 1) → unitInterval}
    (hx : x ∈ cubeInterior (Fin (n + 1)))
    (h : cubeSphereProjection n y = cubeSphereProjection n x) : y = x :=
  openCollapse_eq_of_mem hx ((cubeInteriorSphereHomeomorph n).injective h)

theorem cubeSphereProjectionOpenPartialHomeomorph_target (n : ℕ) :
    (cubeSphereProjectionOpenPartialHomeomorph n).target = {cubeSphereBasepoint n}ᶜ := by
  change (cubeInteriorSphereHomeomorph n).symm ⁻¹'
    (openCollapseOpenPartialHomeomorph (cubeInterior (Fin (n + 1))) (isOpen_cubeInterior _)).target = _
  rw [openCollapseOpenPartialHomeomorph_target]
  ext z
  change (cubeInteriorSphereHomeomorph n).symm z ≠ OnePoint.infty ↔ z ≠ cubeSphereBasepoint n
  exact not_congr (Homeomorph.symm_apply_eq (cubeInteriorSphereHomeomorph n))

def liftedCubeSphereProjectionOpenPartialHomeomorph (n : ℕ) :
    OpenPartialHomeomorph (ULift.{u} (Fin (n + 1) → unitInterval)) (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
  (Homeomorph.ulift.transOpenPartialHomeomorph
    (cubeSphereProjectionOpenPartialHomeomorph n)).transHomeomorph Homeomorph.ulift.symm

theorem liftedCubeSphereProjectionOpenPartialHomeomorph_apply (n : ℕ)
    (x : ULift.{u} (Fin (n + 1) → unitInterval)) :
    liftedCubeSphereProjectionOpenPartialHomeomorph n x = ULift.up (cubeSphereProjection n x.down) := rfl

theorem liftedCubeSphereProjectionOpenPartialHomeomorph_source (n : ℕ) :
    (liftedCubeSphereProjectionOpenPartialHomeomorph.{u} n).source =
      {x | x.down ∈ cubeInterior (Fin (n + 1))} := rfl

theorem liftedCubeSphereProjectionOpenPartialHomeomorph_target (n : ℕ) :
    (liftedCubeSphereProjectionOpenPartialHomeomorph.{u} n).target = {ULift.up (cubeSphereBasepoint n)}ᶜ := by
  change (Homeomorph.ulift : ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ≃ₜ _) ⁻¹'
    (cubeSphereProjectionOpenPartialHomeomorph n).target = _
  rw [cubeSphereProjectionOpenPartialHomeomorph_target]
  ext z
  change z.down ≠ cubeSphereBasepoint n ↔ z ≠ ULift.up (cubeSphereBasepoint n)
  exact not_congr ⟨fun h => ULift.ext h, congrArg ULift.down⟩

def liftedCubeSphereProjection (n : ℕ) :
    C(ULift.{u} (Fin (n + 1) → unitInterval),
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
  ⟨fun y => ULift.up (cubeSphereProjection n y.down),
    continuous_uliftUp.comp ((cubeSphereProjection n).continuous.comp continuous_uliftDown)⟩

theorem liftedCubeSphereProjection_eq_of_mem (n : ℕ)
    {x y : ULift.{u} (Fin (n + 1) → unitInterval)}
    (hx : x.down ∈ cubeInterior (Fin (n + 1)))
    (h : liftedCubeSphereProjection n y = liftedCubeSphereProjection n x) : y = x := by
  apply ULift.ext
  exact cubeSphereProjection_eq_of_mem n hx (congrArg ULift.down h)

theorem liftedCubeSphereProjection_mapsTo (n : ℕ)
    (x : ULift.{u} (Fin (n + 1) → unitInterval))
    (hx : x.down ∈ cubeInterior (Fin (n + 1))) :
    MapsTo (liftedCubeSphereProjection n) ({x}ᶜ : Set _)
      ({liftedCubeSphereProjection n x}ᶜ : Set _) :=
  fun _ hy h => hy (liftedCubeSphereProjection_eq_of_mem n hx h)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubeSphereLocalHomeomorph.lean ======
