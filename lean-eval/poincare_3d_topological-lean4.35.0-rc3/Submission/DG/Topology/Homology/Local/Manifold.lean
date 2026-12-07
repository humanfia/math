-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Local/Neighborhood.lean, DifferentialGeometry/Topology/Homology/Local/Chart.lean, DifferentialGeometry/Topology/Homology/Local/Euclidean.lean, DifferentialGeometry/Topology/Homology/Local/HalfSpace.lean, DifferentialGeometry/Topology/Homology/Local/Manifold.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homology.Relative.Excision
import Submission.DG.Topology.Homology.Algebra.FiniteTypeMap
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.Topology.Homology.SphereEuler
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Topology.Manifold.InteriorChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Neighborhood.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
namespace DifferentialGeometry.Homology
universe u
variable (X : TopCat.{u}) (U : Set X) (x : X) (hx : x ∈ U)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem puncturedNeighborhood_mapsTo :
    Set.MapsTo (Subtype.val : U → X) ({(⟨x, hx⟩ : U)}ᶜ : Set U) ({x}ᶜ : Set X) := by
  intro y hy
  change y ≠ ⟨x, hx⟩ at hy
  change y.val ≠ x
  exact fun he => hy (Subtype.ext he)


def puncturedNeighborhoodChainMap :
    relativeChainComplex (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) R ⟶
      relativeChainComplex X ({x}ᶜ : Set X) R :=
  relativeChainMap R (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))
    (puncturedNeighborhood_mapsTo X U x hx)

theorem quasiIso_puncturedNeighborhoodChainMap [T1Space X] (hU : IsOpen U) :
    QuasiIso (puncturedNeighborhoodChainMap X U x hx R) := by
  have hcover : U ∪ ({x}ᶜ : Set X) = Set.univ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      by_cases hy : y = x
      · exact Or.inl (hy.symm ▸ hx)
      · exact Or.inr hy
  have he : {y : U | (y : X) ∈ ({x}ᶜ : Set X)} = ({(⟨x, hx⟩ : U)}ᶜ : Set U) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have hq := quasiIso_relativeChainMap_of_openCover X U ({x}ᶜ : Set X) R hU
    isClosed_singleton.isOpen_compl hcover
  let e := relativeChainIso (X := TopCat.of U) (Y := TopCat.of U) R (Homeomorph.refl (↥U))
    (s := ({(⟨x, hx⟩ : U)}ᶜ : Set U))
    (t := {y : U | (y : X) ∈ ({x}ᶜ : Set X)}) (fun y => by rw [he]; rfl)
  have hm : puncturedNeighborhoodChainMap X U x hx R = e.hom ≫
      relativeChainMap R (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))
        (show Set.MapsTo Subtype.val {y : U | (y : X) ∈ ({x}ᶜ : Set X)} ({x}ᶜ : Set X)
          from fun _ hy => hy) := by
    unfold puncturedNeighborhoodChainMap
    dsimp only [e, relativeChainIso]
    erw [← relativeChainMap_comp]
    apply relativeChainMap_congr
    rfl
  rw [hm]
  exact quasiIso_comp e.hom _

def puncturedNeighborhoodHomologyIso [T1Space X] (hU : IsOpen U) (n : ℕ) :
    relativeHomology (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) R n ≅
      relativeHomology X ({x}ᶜ : Set X) R n := by
  let := quasiIso_puncturedNeighborhoodChainMap X U x hx R hU
  exact isoOfQuasiIsoAt (puncturedNeighborhoodChainMap X U x hx R) n

@[simp]
theorem puncturedNeighborhoodHomologyIso_hom [T1Space X] (hU : IsOpen U) (n : ℕ) :
    (puncturedNeighborhoodHomologyIso X U x hx R hU n).hom =
      relativeHomologyMap R (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))
        (puncturedNeighborhood_mapsTo X U x hx) n := rfl

section Field
variable (k : Type u) [Field k]

theorem finiteHomologyType_puncturedNeighborhood_iff [T1Space X] (hU : IsOpen U) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
        (relativeChainComplex (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) (ModuleCat.of k k)) ↔
      DifferentialGeometry.HomologicalComplex.finiteHomologyType
        (relativeChainComplex X ({x}ᶜ : Set X) (ModuleCat.of k k)) := by
  let :=  quasiIso_puncturedNeighborhoodChainMap X U x hx (ModuleCat.of k k) hU
  exact DifferentialGeometry.HomologicalComplex.finiteHomologyType_iff_of_quasiIso
    (puncturedNeighborhoodChainMap X U x hx (ModuleCat.of k k))

theorem relativeEulerChar_puncturedNeighborhood [T1Space X] (hU : IsOpen U) :
    relativeEulerChar (TopCat.of U) ({(⟨x, hx⟩ : U)}ᶜ : Set U) k =
      relativeEulerChar X ({x}ᶜ : Set X) k := by
  let :=  quasiIso_puncturedNeighborhoodChainMap X U x hx (ModuleCat.of k k) hU
  exact DifferentialGeometry.HomologicalComplex.homologyEulerChar_eq_of_quasiIso
    (puncturedNeighborhoodChainMap X U x hx (ModuleCat.of k k))

end Field

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Neighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Chart.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
namespace DifferentialGeometry.Homology
universe u
variable {X Y : TopCat.{u}} (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem chart_puncture_iff (y : e.source) :
    y ∈ ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ↔
      e.toHomeomorphSourceTarget y ∈
        ({(⟨e x, e.map_source hx⟩ : e.target)}ᶜ : Set e.target) := by
  change y ≠ ⟨x, hx⟩ ↔ e.toHomeomorphSourceTarget y ≠ ⟨e x, e.map_source hx⟩
  exact not_congr e.toHomeomorphSourceTarget.injective.eq_iff.symm


def chartSourceTargetHomologyIso (n : ℕ) :
    relativeHomology (TopCat.of e.source) ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) R n ≅
      relativeHomology (TopCat.of e.target)
        ({(⟨e x, e.map_source hx⟩ : e.target)}ᶜ : Set e.target) R n :=
  relativeHomologyIso R e.toHomeomorphSourceTarget (chart_puncture_iff e x hx) n

def chartLocalHomologyIso [T1Space X] [T1Space Y] (n : ℕ) :
    relativeHomology X ({x}ᶜ : Set X) R n ≅
      relativeHomology Y ({e x}ᶜ : Set Y) R n :=
  (puncturedNeighborhoodHomologyIso X e.source x hx R e.open_source n).symm ≪≫
    chartSourceTargetHomologyIso e x hx R n ≪≫
      puncturedNeighborhoodHomologyIso Y e.target (e x) (e.map_source hx) R e.open_target n

@[reassoc]
theorem chartLocalHomologyIso_inclusion [T1Space X] [T1Space Y] (n : ℕ) :
    (puncturedNeighborhoodHomologyIso X e.source x hx R e.open_source n).hom ≫
        (chartLocalHomologyIso e x hx R n).hom =
      (chartSourceTargetHomologyIso e x hx R n).hom ≫
        (puncturedNeighborhoodHomologyIso Y e.target (e x) (e.map_source hx)
          R e.open_target n).hom := by
  simp only [chartLocalHomologyIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

section Field
variable (k : Type u) [Field k]
include hx


theorem relativeEulerChar_chart [T1Space X] [T1Space Y] :
    relativeEulerChar X ({x}ᶜ : Set X) k = relativeEulerChar Y ({e x}ᶜ : Set Y) k := by
  apply finsum_congr
  intro n
  exact congrArg (fun d : ℕ => ((ComplexShape.down ℕ).χ n : ℤ) * (d : ℤ))
    (chartLocalHomologyIso e x hx (ModuleCat.of k k) n).toLinearEquiv.finrank_eq


theorem finiteHomologyType_chart_iff [T1Space X] [T1Space Y] :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
        (relativeChainComplex X ({x}ᶜ : Set X) (ModuleCat.of k k)) ↔
      DifferentialGeometry.HomologicalComplex.finiteHomologyType
        (relativeChainComplex Y ({e x}ᶜ : Set Y) (ModuleCat.of k k)) := by
  have transfer {A B : ChainComplex (ModuleCat.{u} k) ℕ}
      (h : ∀ n, A.homology n ≅ B.homology n)
      (hA : DifferentialGeometry.HomologicalComplex.finiteHomologyType A) :
      DifferentialGeometry.HomologicalComplex.finiteHomologyType B := by
    constructor
    · intro n
      let :=  hA.1 n
      exact (h n).toLinearEquiv.finiteDimensional
    · obtain ⟨N, hN⟩ := hA.2
      exact ⟨N, fun n hn => (hN n hn).of_iso (h n).symm⟩
  exact ⟨transfer (fun n => chartLocalHomologyIso e x hx (ModuleCat.of k k) n),
    transfer (fun n => (chartLocalHomologyIso e x hx (ModuleCat.of k k) n).symm)⟩

end Field
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Chart.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Euclidean.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric ContinuousMap
namespace DifferentialGeometry.Homology

def puncturedSpaceSphereHomotopyEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 := by
  let := (convex_Ioi (0 : ℝ)).contractibleSpace (show (Ioi (0 : ℝ)).Nonempty from ⟨(1 : ℝ), by norm_num⟩)
  let e := Classical.choice (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ)))
  exact (homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
      (Homeomorph.prodUnique (sphere (0 : E) 1) Unit).toHomotopyEquiv)


theorem puncturedSpaceSphereHomotopyEquiv_apply (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ({0}ᶜ : Set E)) :
    ((puncturedSpaceSphereHomotopyEquiv E) x : E) = ‖x.val‖⁻¹ • x.val := by
  change ((homeomorphUnitSphereProd E x).1 : E) = _
  exact homeomorphUnitSphereProd_apply_fst_coe E x

variable (k : Type) [Field k]


theorem finiteHomologyType_puncturedEuclidean (n : ℕ) :
    finiteHomologyType k
      (TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (finiteHomologyType_iff_of_homotopyEquiv k
    (X := TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (puncturedSpaceSphereHomotopyEquiv _)).mpr (finiteHomologyType_euclideanSphere k n)


theorem eulerChar_puncturedEuclidean (n : ℕ) :
    eulerChar k (TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      1 + (-1 : ℤ) ^ n :=
  (eulerChar_eq_of_homotopyEquiv k
    (X := TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (puncturedSpaceSphereHomotopyEquiv _)).trans (eulerChar_euclideanSphere k n)


theorem finiteHomologyType_localEuclidean (n : ℕ) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of (EuclideanSpace ℝ (Fin n)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (ModuleCat.of k k)) := by
  apply finiteHomologyType_relativeChainComplex
  · cases n with
    | zero => exact finiteHomologyType_of_subsingleton k
    | succ n => exact finiteHomologyType_puncturedEuclidean k n
  · exact finiteHomologyType_of_contractible k


theorem relativeEulerChar_localEuclidean (n : ℕ) :
    relativeEulerChar (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) k = (-1 : ℤ) ^ n := by
  cases n with
  | zero =>
    have : IsEmpty ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) :=
      ⟨fun x => x.property (Subsingleton.elim x.val 0)⟩
    rw [relativeEulerChar_eq_sub (TopCat.of (EuclideanSpace ℝ (Fin 0)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) k (finiteHomologyType_of_subsingleton k)
      (finiteHomologyType_of_contractible k), eulerChar_of_contractible,
      eulerChar_of_isEmpty, pow_zero, sub_zero]
  | succ n =>
    rw [relativeEulerChar_eq_sub (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) k (finiteHomologyType_puncturedEuclidean k n)
      (finiteHomologyType_of_contractible k), eulerChar_of_contractible,
      eulerChar_puncturedEuclidean, pow_succ]
    ring


theorem finiteHomologyType_localEuclidean_at (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of (EuclideanSpace ℝ (Fin n)))
        ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (ModuleCat.of k k)) := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have h := finiteHomologyType_chart_iff
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e p (mem_univ p) k
  have he : e p = 0 := sub_self p
  rw [he] at h
  exact h.mpr (finiteHomologyType_localEuclidean k n)


theorem relativeEulerChar_localEuclidean_at (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    relativeEulerChar (TopCat.of (EuclideanSpace ℝ (Fin n)))
      ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) k = (-1 : ℤ) ^ n := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  have h := relativeEulerChar_chart
    (X := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e p (mem_univ p) k
  have he : e p = 0 := sub_self p
  rw [h, he]
  exact relativeEulerChar_localEuclidean k n

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Euclidean.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/HalfSpace.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
namespace DifferentialGeometry.Homology
variable {n : ℕ} [NeZero n] (p : EuclideanHalfSpace n)


def puncturedHalfSpaceHomeomorph :
    ({p}ᶜ : Set (EuclideanHalfSpace n)) ≃ₜ
      {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0 ∧ v ≠ p.val} where
  toFun x := ⟨x.val.val, x.val.property, fun h => x.property (Subtype.ext h)⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, fun h => x.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _


theorem contractibleSpace_euclideanHalfSpace : ContractibleSpace (EuclideanHalfSpace n) :=
  EuclideanHalfSpace.convex.contractibleSpace ⟨0, by simp⟩


theorem contractibleSpace_puncturedHalfSpace (hp : p.val 0 = 0) :
    ContractibleSpace ({p}ᶜ : Set (EuclideanHalfSpace n)) := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hc : c 0 = 1 := rfl
  have hcS : c ∈ {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0 ∧ v ≠ p.val} := by
    refine ⟨by rw [hc]; norm_num, ?_⟩
    intro h
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h
    rw [hc, hp] at he
    norm_num at he
  have hs : StarConvex ℝ c {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0 ∧ v ≠ p.val} := by
    intro y hy a b ha hb hab
    have he : (a • c + b • y) 0 = a + b * y 0 := by
      simp [hc]
    refine ⟨by rw [he]; exact add_nonneg ha (mul_nonneg hb hy.1), ?_⟩
    by_cases haz : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [haz, hb1, zero_smul, one_smul, zero_add] using hy.2
    · intro h
      have hh := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h
      rw [he, hp] at hh
      have : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      have : 0 ≤ b * y 0 := mul_nonneg hb hy.1
      linarith
  let := hs.contractibleSpace ⟨c, hcS⟩
  exact (puncturedHalfSpaceHomeomorph p).contractibleSpace

variable (k : Type) [Field k]


theorem finiteHomologyType_localHalfSpace (hp : p.val 0 = 0) :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of (EuclideanHalfSpace n))
        ({p}ᶜ : Set (EuclideanHalfSpace n)) (ModuleCat.of k k)) := by
  let := contractibleSpace_euclideanHalfSpace (n := n)
  let := contractibleSpace_puncturedHalfSpace p hp
  exact finiteHomologyType_relativeChainComplex _ _ k
    (finiteHomologyType_of_contractible k) (finiteHomologyType_of_contractible k)


theorem relativeEulerChar_localHalfSpace (hp : p.val 0 = 0) :
    relativeEulerChar (TopCat.of (EuclideanHalfSpace n))
      ({p}ᶜ : Set (EuclideanHalfSpace n)) k = 0 := by
  let := contractibleSpace_euclideanHalfSpace (n := n)
  let := contractibleSpace_puncturedHalfSpace p hp
  rw [relativeEulerChar_eq_sub _ _ k (finiteHomologyType_of_contractible k)
    (finiteHomologyType_of_contractible k), eulerChar_of_contractible,
    eulerChar_of_contractible, sub_self]

end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/HalfSpace.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Local/Manifold.lean ======
section


set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Homology
variable (k : Type) [Field k]

section Interior
variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T1Space M] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  (x : M) (hx : I.IsInteriorPoint x)
include hx


theorem finiteHomologyType_localManifold_interior :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of M) ({x}ᶜ : Set M) (ModuleCat.of k k)) := by
  let e := (DifferentialGeometry.Manifold.interiorChart I 0 x).toOpenPartialHomeomorph
  have he : x ∈ e.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I 0 x).mpr hx
  exact (finiteHomologyType_chart_iff (X := TopCat.of M)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e x he k).mpr
      (finiteHomologyType_localEuclidean_at k n (e x))


theorem relativeEulerChar_localManifold_interior :
    relativeEulerChar (TopCat.of M) ({x}ᶜ : Set M) k = (-1 : ℤ) ^ n := by
  let e := (DifferentialGeometry.Manifold.interiorChart I 0 x).toOpenPartialHomeomorph
  have he : x ∈ e.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I 0 x).mpr hx
  exact (relativeEulerChar_chart (X := TopCat.of M)
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n))) e x he k).trans
      (relativeEulerChar_localEuclidean_at k n (e x))

end Interior
section Boundary
variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [T1Space M]
  (x : M) (hx : (𝓡∂ n).IsBoundaryPoint x)
include hx

omit [T1Space M] in
theorem chartAt_boundary_normal_eq_zero :
    ((chartAt (EuclideanHalfSpace n) x) x).val 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace] at hx
  exact hx.symm


theorem finiteHomologyType_localManifold_boundary :
    DifferentialGeometry.HomologicalComplex.finiteHomologyType
      (relativeChainComplex (TopCat.of M) ({x}ᶜ : Set M) (ModuleCat.of k k)) := by
  let : T1Space (EuclideanHalfSpace n) := inferInstanceAs
    (T1Space {v : EuclideanSpace ℝ (Fin n) // 0 ≤ v 0})
  exact (finiteHomologyType_chart_iff (X := TopCat.of M)
    (Y := TopCat.of (EuclideanHalfSpace n)) (chartAt (EuclideanHalfSpace n) x) x
      (mem_chart_source _ x) k).mpr
    (finiteHomologyType_localHalfSpace _ k (chartAt_boundary_normal_eq_zero x hx))


theorem relativeEulerChar_localManifold_boundary :
    relativeEulerChar (TopCat.of M) ({x}ᶜ : Set M) k = 0 := by
  let : T1Space (EuclideanHalfSpace n) := inferInstanceAs
    (T1Space {v : EuclideanSpace ℝ (Fin n) // 0 ≤ v 0})
  exact (relativeEulerChar_chart (X := TopCat.of M)
    (Y := TopCat.of (EuclideanHalfSpace n)) (chartAt (EuclideanHalfSpace n) x) x
      (mem_chart_source _ x) k).trans
    (relativeEulerChar_localHalfSpace _ k (chartAt_boundary_normal_eq_zero x hx))

end Boundary
end DifferentialGeometry.Homology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Local/Manifold.lean ======
