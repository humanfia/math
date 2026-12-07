-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/BasedMappingSpace.lean, DifferentialGeometry/Topology/Homotopy/OpenCollapse.lean, DifferentialGeometry/Topology/Homotopy/CollapseMaps.lean, DifferentialGeometry/Topology/Homotopy/CubeInterior.lean, DifferentialGeometry/Topology/Homotopy/CubeCompactification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.LoopTopology
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Compactification.OnePoint.Sphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/BasedMappingSpace.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {D E X : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X]


abbrev basedMappingSpace (d : D) (x : X) := {f : C(D, X) // f d = x}


def basedMappingSpaceDomainHomeomorph (e : D ≃ₜ E) (d : D) (b : E) (he : e d = b) (x : X) :
    basedMappingSpace b x ≃ₜ basedMappingSpace d x := by
  subst b
  refine {
    toFun := fun f => ⟨f.val.comp ⟨e, e.continuous⟩, f.property⟩
    invFun := fun f => ⟨f.val.comp ⟨e.symm, e.symm.continuous⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · change f.val (e.symm (e d)) = x
    rw [e.symm_apply_apply, f.property]
  · intro f
    apply Subtype.ext
    ext t
    exact congrArg f.val (e.apply_symm_apply t)
  · intro f
    apply Subtype.ext
    ext t
    exact congrArg f.val (e.symm_apply_apply t)
  · exact ((continuous_precomp (⟨e, e.continuous⟩ : C(D, E))).comp
      continuous_subtype_val).subtype_mk _
  · exact ((continuous_precomp (⟨e.symm, e.symm.continuous⟩ : C(E, D))).comp
      continuous_subtype_val).subtype_mk _


theorem basedMappingSpaceDomainHomeomorph_apply (e : D ≃ₜ E) (d : D) (b : E)
    (he : e d = b) (x : X) (f : basedMappingSpace b x) (t : D) :
    (basedMappingSpaceDomainHomeomorph e d b he x f).val t = f.val (e t) := by
  subst b
  rfl



theorem basedMappingSpace_joined_iff [LocallyCompactSpace D] (d : D) (x : X)
    (f g : basedMappingSpace d x) : Joined f g ↔ f.val.HomotopicRel g.val {d} := by
  constructor
  · rintro ⟨P⟩
    let F : C(unitInterval, C(D, X)) :=
      ⟨fun t => (P t).val, continuous_subtype_val.comp P.continuous⟩
    refine ⟨⟨⟨F.uncurry, ?_, ?_⟩, ?_⟩⟩
    · intro y
      change (P 0).val y = f.val y
      rw [P.source]
    · intro y
      change (P 1).val y = g.val y
      rw [P.target]
    · intro t y hy
      obtain rfl := mem_singleton_iff.mp hy
      exact (P t).property.trans f.property.symm
  · rintro ⟨H⟩
    let F : C(unitInterval, basedMappingSpace d x) :=
      ⟨fun t => ⟨H.toHomotopy.curry t,
        (H.eq_fst t (mem_singleton d)).trans f.property⟩,
        H.toHomotopy.curry.continuous.subtype_mk _⟩
    refine ⟨⟨F, ?_, ?_⟩⟩
    · apply Subtype.ext
      ext y
      exact H.apply_zero y
    · apply Subtype.ext
      ext y
      exact H.apply_one y

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BasedMappingSpace.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/OpenCollapse.lean ======
section








noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Y : Type*}


def openCollapse (U : Set Y) (y : Y) : OnePoint U :=
  by
    classical
    exact if h : y ∈ U then (⟨y, h⟩ : U) else OnePoint.infty

theorem openCollapse_of_mem (U : Set Y) (y : U) : openCollapse U y = (y : OnePoint U) := by
  simp only [openCollapse, dite_eq_left y.property]

theorem openCollapse_of_notMem (U : Set Y) {y : Y} (hy : y ∉ U) :
    openCollapse U y = OnePoint.infty := by
  simp only [openCollapse, dite_eq_right hy]



theorem continuous_openCollapse [TopologicalSpace Y] [T2Space Y] (U : Set Y) (hU : IsOpen U) :
    Continuous (openCollapse U) := by
  classical
  rw [continuous_def]
  intro V hV
  by_cases hinf : OnePoint.infty ∈ V
  · have hc : IsCompact ((fun u : U => (u : OnePoint U)) ⁻¹' V)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem' hinf).mp hV).1
    have heq : (openCollapse U ⁻¹' V)ᶜ =
        Subtype.val '' ((fun u : U => (u : OnePoint U)) ⁻¹' V)ᶜ := by
      ext y
      by_cases hy : y ∈ U
      · simp only [mem_compl_iff, mem_preimage, openCollapse, dite_eq_left hy, mem_image]
        constructor
        · intro h
          exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact hu
      · simp only [mem_compl_iff, mem_preimage, openCollapse, dite_eq_right hy, hinf, not_true_eq_false,
          mem_image]
        refine ⟨False.elim, ?_⟩
        rintro ⟨u, _, hu⟩
        exact hy (hu ▸ u.property)
    rw [← isClosed_compl_iff, heq]
    exact (hc.image continuous_subtype_val).isClosed
  · have heq : openCollapse U ⁻¹' V =
        Subtype.val '' ((fun u : U => (u : OnePoint U)) ⁻¹' V) := by
      ext y
      by_cases hy : y ∈ U
      · simp only [mem_preimage, openCollapse, dite_eq_left hy, mem_image]
        constructor
        · intro h
          exact ⟨⟨y, hy⟩, h, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact hu
      · simp only [mem_preimage, openCollapse, dite_eq_right hy, hinf, mem_image]
        refine ⟨False.elim, ?_⟩
        rintro ⟨u, _, hu⟩
        exact hy (hu ▸ u.property)
    rw [heq]
    exact hU.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem hinf).mp hV)


theorem openCollapse_surjective (U : Set Y) (hU : Uᶜ.Nonempty) : Surjective (openCollapse U) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨y, hy⟩ := hU
    exact ⟨y, openCollapse_of_notMem U hy⟩
  | coe y => exact ⟨y, openCollapse_of_mem U y⟩



theorem openCollapse_prod_quotient [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (hne : Uᶜ.Nonempty)
    (K : Type*) [TopologicalSpace K] :
    _root_.Topology.IsQuotientMap (Prod.map (id : K → K) (openCollapse U)) := by
  let := hU.locallyCompactSpace
  have hp : IsProperMap (Prod.map (id : K → K) (openCollapse U)) :=
    isProperMap_id.prodMap (continuous_openCollapse U hU).isProperMap
  exact hp.isClosedMap.isQuotientMap hp.continuous
    ((surjective_id : Surjective (id : K → K)).prodMap (openCollapse_surjective U hne))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/OpenCollapse.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CollapseMaps.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]


abbrev collapseConstantMaps (U : Set Y) (x : X) :=
  {f : C(Y, X) // ∀ y ∉ U, f y = x}


abbrev basedOnePointMaps (U : Set Y) (x : X) :=
  {f : C(OnePoint U, X) // f OnePoint.infty = x}


def collapseDescendValue (U : Set Y) (x : X) (f : collapseConstantMaps U x) (z : OnePoint U) : X :=
  z.elim x (fun u => f.val u)



theorem collapseDescendValue_comp (U : Set Y) (x : X) (f : collapseConstantMaps U x) (y : Y) :
    collapseDescendValue U x f (openCollapse U y) = f.val y := by
  classical
  by_cases hy : y ∈ U
  · simp only [openCollapse, dite_eq_left hy, collapseDescendValue, OnePoint.elim_some]
  · rw [openCollapse_of_notMem U hy]
    exact (f.property y hy).symm



theorem continuous_collapseDescendValue [CompactSpace Y] [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (hne : Uᶜ.Nonempty) (x : X) :
    Continuous (fun z : collapseConstantMaps U x × OnePoint U =>
      collapseDescendValue U x z.1 z.2) := by
  apply (openCollapse_prod_quotient U hU hne (collapseConstantMaps U x)).continuous_iff.mpr
  have hc : Continuous (fun z : collapseConstantMaps U x × Y => z.1.val z.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  apply hc.congr
  intro z
  exact (collapseDescendValue_comp U x z.1 z.2).symm


def collapseDescend [CompactSpace Y] [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (hne : Uᶜ.Nonempty) (x : X)
    (f : collapseConstantMaps U x) : basedOnePointMaps U x :=
  ⟨⟨collapseDescendValue U x f,
    (continuous_collapseDescendValue U hU hne x).comp (continuous_const.prodMk continuous_id)⟩, rfl⟩




def collapseMapsHomeomorph [CompactSpace Y] [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (hne : Uᶜ.Nonempty) (x : X) :
    collapseConstantMaps U x ≃ₜ basedOnePointMaps U x where
  toFun := collapseDescend U hU hne x
  invFun f := ⟨f.val.comp ⟨openCollapse U, continuous_openCollapse U hU⟩,
    fun y hy => by
      change f.val (openCollapse U y) = x
      rw [openCollapse_of_notMem U hy, f.property]⟩
  left_inv f := by
    apply Subtype.ext
    ext y
    exact collapseDescendValue_comp U x f y
  right_inv f := by
    apply Subtype.ext
    ext z
    induction z using OnePoint.rec with
    | infty => exact f.property.symm
    | coe u =>
      change f.val (openCollapse U u) = f.val (u : OnePoint U)
      rw [openCollapse_of_mem]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_of_continuous_uncurry
    exact continuous_collapseDescendValue U hU hne x
  continuous_invFun := ((continuous_precomp
    (⟨openCollapse U, continuous_openCollapse U hU⟩ : C(Y, OnePoint U))).comp
      continuous_subtype_val).subtype_mk _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CollapseMaps.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubeInterior.lean ======
section




noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology


def cubeInterior (N : Type*) : Set (N → unitInterval) :=
  {t | ∀ i, 0 < (t i).val ∧ (t i).val < 1}


theorem cubeInterior_eq_compl_boundary (N : Type*) : cubeInterior N = (Cube.boundary N)ᶜ := by
  ext t
  constructor
  · intro ht ⟨i, hi⟩
    rcases hi with hi | hi
    · have h := (ht i).1
      rw [hi] at h
      exact (lt_irrefl (0 : ℝ)) h
    · have h := (ht i).2
      rw [hi] at h
      exact (lt_irrefl (1 : ℝ)) h
  · intro ht i
    have h0 : (t i).val ≠ 0 := fun h => ht ⟨i, Or.inl (Subtype.ext h)⟩
    have h1 : (t i).val ≠ 1 := fun h => ht ⟨i, Or.inr (Subtype.ext h)⟩
    exact ⟨lt_of_le_of_ne (t i).property.1 h0.symm, lt_of_le_of_ne (t i).property.2 h1⟩


theorem isOpen_cubeInterior (N : Type*) [Finite N] : IsOpen (cubeInterior N) := by
  have heq : cubeInterior N = ⋂ i : N,
      (fun t : N → unitInterval => (t i).val) ⁻¹' Ioo (0 : ℝ) 1 := by
    ext t
    simp only [cubeInterior, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (continuous_subtype_val.comp (continuous_apply i))


theorem cubeInterior_compl_nonempty (N : Type*) [Nonempty N] : (cubeInterior N)ᶜ.Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  rw [cubeInterior_eq_compl_boundary, compl_compl]
  exact ⟨Classical.arbitrary N, Or.inl rfl⟩


def realOpenUnitIntervalHomeomorph : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  (StrictMono.orderIsoOfSurjective
    (fun r : ℝ => (⟨Real.sigmoid r, Real.sigmoid_pos r, Real.sigmoid_lt_one r⟩ : Ioo (0 : ℝ) 1))
    (fun a b hab => Real.sigmoid_strictMono hab)
    (by
      intro t
      have ht : t.val ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact t.property
      obtain ⟨r, hr⟩ := ht
      exact ⟨r, Subtype.ext hr⟩)).toHomeomorph



def euclideanCubeInteriorHomeomorph (N : Type*) : (N → ℝ) ≃ₜ cubeInterior N where
  toFun v := ⟨fun i => ⟨(realOpenUnitIntervalHomeomorph (v i)).val,
      (realOpenUnitIntervalHomeomorph (v i)).property.1.le,
      (realOpenUnitIntervalHomeomorph (v i)).property.2.le⟩,
    fun i => (realOpenUnitIntervalHomeomorph (v i)).property⟩
  invFun t i := realOpenUnitIntervalHomeomorph.symm ⟨(t.val i).val, t.property i⟩
  left_inv v := by
    funext i
    exact realOpenUnitIntervalHomeomorph.symm_apply_apply (v i)
  right_inv t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change (realOpenUnitIntervalHomeomorph
      (realOpenUnitIntervalHomeomorph.symm ⟨(t.val i).val, t.property i⟩)).val = (t.val i).val
    exact congrArg (fun z : Ioo (0 : ℝ) 1 => z.val) (realOpenUnitIntervalHomeomorph.apply_symm_apply
      ⟨(t.val i).val, t.property i⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_subtype_val.comp
      (realOpenUnitIntervalHomeomorph.continuous.comp (continuous_apply i))).subtype_mk _
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact realOpenUnitIntervalHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubeInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubeCompactification.lean ======
section








noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X]



def genLoopCollapseConstantHomeomorph (x : X) :
    GenLoop N X x ≃ₜ collapseConstantMaps (cubeInterior N) x where
  toFun p := ⟨p.val, fun t ht => GenLoop.boundary p t (by
    simpa only [cubeInterior_eq_compl_boundary, mem_compl_iff, not_not] using ht)⟩
  invFun f := ⟨f.val, fun t ht => f.property t (by
    simpa only [cubeInterior_eq_compl_boundary, mem_compl_iff, not_not] using ht)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _



def genLoopCompactificationHomeomorph [Finite N] [Nonempty N] (x : X) :
    GenLoop N X x ≃ₜ basedOnePointMaps (cubeInterior N) x :=
  (genLoopCollapseConstantHomeomorph x).trans
    (collapseMapsHomeomorph (cubeInterior N) (isOpen_cubeInterior N)
      (cubeInterior_compl_nonempty N) x)



def cubeInteriorSphereHomeomorph (n : ℕ) :
    OnePoint (cubeInterior (Fin (n + 1))) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  (euclideanCubeInteriorHomeomorph (Fin (n + 1))).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (V := Fin (n + 1) → ℝ) (ι := Fin (n + 2)) (by simp))


def cubeSphereBasepoint (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  cubeInteriorSphereHomeomorph n OnePoint.infty



def genLoopSphereHomeomorph (n : ℕ) (x : X) :
    GenLoop (Fin (n + 1)) X x ≃ₜ basedMappingSpace (cubeSphereBasepoint n) x :=
  (genLoopCompactificationHomeomorph x).trans
    (basedMappingSpaceDomainHomeomorph (cubeInteriorSphereHomeomorph n).symm
      (cubeSphereBasepoint n) OnePoint.infty
      ((cubeInteriorSphereHomeomorph n).symm_apply_apply OnePoint.infty) x)



theorem genLoopSphereHomeomorph_homotopic_iff (n : ℕ) (x : X)
    (p q : GenLoop (Fin (n + 1)) X x) :
    (genLoopSphereHomeomorph n x p).val.HomotopicRel
      (genLoopSphereHomeomorph n x q).val {cubeSphereBasepoint n} ↔ GenLoop.Homotopic p q := by
  rw [← basedMappingSpace_joined_iff, genLoop_homotopic_iff_joined]
  constructor
  · intro h
    simpa only [Homeomorph.symm_apply_apply] using
      h.map (genLoopSphereHomeomorph n x).symm.continuous
  · exact fun h => h.map (genLoopSphereHomeomorph n x).continuous

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubeCompactification.lean ======
