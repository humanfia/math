-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/Cone.lean, DifferentialGeometry/Topology/Homology/ConeTriangleHomotopy.lean, DifferentialGeometry/Topology/Simplex/OrderedSupportFace.lean, DifferentialGeometry/Topology/Homotopy/ClosedCoverHomotopy.lean, DifferentialGeometry/Topology/Simplex/SkeletonHomotopyExtension.lean, DifferentialGeometry/Topology/Simplex/SkeletonSupportFaceGluing.lean, DifferentialGeometry/Topology/Homology/ConeTriangleNaturality.lean, DifferentialGeometry/Topology/Homology/FourSimplexConeHomotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.Face
import Submission.DG.Topology.Homology.ThreeCycleRealization
import Submission.DG.Topology.Homology.ConeEdgeHomotopy
import Mathlib.Data.Finset.Sort
import Submission.DG.Topology.Simplex.Skeleton
import Submission.DG.Topology.Simplex.Reindex
import Submission.DG.Topology.Simplex.MapInjectivity
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.ClosedCover
import Submission.DG.Topology.Simplex.HomotopyExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/Cone.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

def simplexCone (n : ℕ) :
    C(unitInterval × coordinateSet ℝ (Fin (n + 1)), coordinateSet ℝ (Fin (n + 2))) where
  toFun z := ⟨Fin.cons z.1.val (fun i => (1 - z.1.val) * z.2.val i), by
    constructor
    · intro i
      refine Fin.cases z.1.property.1 (fun j => ?_) i
      exact mul_nonneg (sub_nonneg.mpr z.1.property.2) (z.2.property.1 j)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [z.2.property.2]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_subtype_val.comp continuous_fst
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

@[simp] theorem simplexCone_zero (n : ℕ) (p : coordinateSet ℝ (Fin (n + 1))) :
    simplexCone n (0, p) = coordinateMap (0 : Fin (n + 2)).succAbove p := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [map_succAbove_apply_pivot]
    rfl
  · change (1 - (0 : ℝ)) * p.val j = _
    simpa only [Fin.succAbove_zero, sub_zero, one_mul] using
      (map_succAbove_apply_image (0 : Fin (n + 2)) p j).symm

@[simp] theorem simplexCone_one (n : ℕ) (p : coordinateSet ℝ (Fin (n + 1))) :
    simplexCone n (1, p) = coordinateSingle (0 : Fin (n + 2)) := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [simplexCone]

@[simp] theorem simplexCone_apply_zero (n : ℕ) (t : unitInterval)
    (p : coordinateSet ℝ (Fin (n + 1))) : (simplexCone n (t, p)).val 0 = t.val := rfl

@[simp] theorem simplexCone_apply_succ (n : ℕ) (t : unitInterval)
    (p : coordinateSet ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (simplexCone n (t, p)).val i.succ = (1 - t.val) * p.val i := rfl

theorem simplexCone_map_succAbove (n : ℕ) (i : Fin (n + 2))
    (t : unitInterval) (p : coordinateSet ℝ (Fin (n + 1))) :
    simplexCone (n + 1) (t, coordinateMap i.succAbove p) =
      coordinateMap i.succ.succAbove (simplexCone n (t, p)) := by
  apply Subtype.ext
  funext j
  by_cases hji : j = i.succ
  · subst j
    rw [map_succAbove_apply_pivot, simplexCone_apply_succ, map_succAbove_apply_pivot, mul_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [map_succAbove_apply_image]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.succ_succAbove_zero]
      rfl
    · rw [Fin.succ_succAbove_succ, simplexCone_apply_succ, simplexCone_apply_succ,
        map_succAbove_apply_image]

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/Cone.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeTriangleHomotopy.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateHomeomorph
  coordinateHomeomorphI coordinateSingle coordinateEquiv_map)
open scoped Simplicial

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

def integralSingularConeTriangleHomotopy (σ : integralSingularSimplex 2 X) :
    C(unitInterval × coordinateSet ℝ (Fin 3), X) :=
  (integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)).comp
    ((⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
      (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩ :
      C(coordinateSet ℝ (Fin 4), Convexity.StdSimplex ℝ (Fin 4))).comp
        (Simplex.simplexCone 2))

theorem integralSingularConeTriangleHomotopy_zero (σ : integralSingularSimplex 2 X)
    (p : coordinateSet ℝ (Fin 3)) :
    integralSingularConeTriangleHomotopy x σ (0, p) =
      integralSingularSimplexEquiv 2 X σ ((coordinateHomeomorph ℝ (Fin 3)).symm p) := by
  change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm (Simplex.simplexCone 2 (0, p))) = _
  rw [Simplex.simplexCone_zero]
  obtain ⟨p, rfl⟩ := (coordinateHomeomorph ℝ (Fin 3)).surjective p
  change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm
        (coordinateMap (0 : Fin 4).succAbove
          (Convexity.StdSimplex.coordinateEquiv ℝ (Fin 3) p))) = _
  rw [← coordinateEquiv_map]
  change (TopCat.of X).toSSetObjEquiv _ (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm
        (coordinateHomeomorph ℝ (Fin 4) (Convexity.StdSimplex.map (0 : Fin 4).succAbove p))) = _
  rw [Homeomorph.symm_apply_apply, ← TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 2 X
    ((TopCat.toSSet.obj (TopCat.of X)).δ 0 (integralSingularConeTetrahedron x σ)) p = _
  rw [integralSingularConeTetrahedron_face, Homeomorph.symm_apply_apply]
  rfl

private theorem simplexCone_eq_triangleJoin (t : unitInterval)
    (p : coordinateSet ℝ (Fin 2)) :
    Simplex.simplexCone 1 (t, p) =
      Simplex.triangleJoin (unitInterval.symm t, coordinateHomeomorphI p) := by
  apply Subtype.ext
  funext i
  have hp : p.val 0 + p.val 1 = 1 := by simpa only [Fin.sum_univ_two] using p.property.2
  fin_cases i
  · change t.val = 1 - (1 - t.val)
    ring
  · change (1 - t.val) * p.val 0 = (1 - t.val) * (1 - p.val 1)
    congr 1
    linarith
  · rfl

theorem integralSingularConeTriangleHomotopy_face (σ : integralSingularSimplex 2 X)
    (i : Fin 3) (t : unitInterval) (p : coordinateSet ℝ (Fin 2)) :
    integralSingularConeTriangleHomotopy x σ (t, coordinateMap i.succAbove p) =
      integralSingularConeEdgeHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)
        (t, coordinateHomeomorphI p) := by
  change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm
        (Simplex.simplexCone 2 (t, coordinateMap i.succAbove p))) = _
  rw [Simplex.simplexCone_map_succAbove]
  have he : (coordinateHomeomorph ℝ (Fin 4)).symm
      (coordinateMap i.succ.succAbove (Simplex.simplexCone 1 (t, p))) =
        Convexity.StdSimplex.map i.succ.succAbove
          ((coordinateHomeomorph ℝ (Fin 3)).symm (Simplex.simplexCone 1 (t, p))) := by
    apply (coordinateHomeomorph ℝ (Fin 4)).injective
    rw [Homeomorph.apply_symm_apply]
    change _ = Convexity.StdSimplex.coordinateEquiv ℝ (Fin 4) _
    rw [coordinateEquiv_map]
    exact congrArg (coordinateMap i.succ.succAbove)
      ((coordinateHomeomorph ℝ (Fin 3)).apply_symm_apply _).symm
  rw [he]
  change (TopCat.of X).toSSetObjEquiv _ (integralSingularConeTetrahedron x σ)
      (Convexity.StdSimplex.map i.succ.succAbove _) = _
  rw [← TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 2 X
    ((TopCat.toSSet.obj (TopCat.of X)).δ i.succ (integralSingularConeTetrahedron x σ))
      ((coordinateHomeomorph ℝ (Fin 3)).symm (Simplex.simplexCone 1 (t, p))) = _
  rw [integralSingularConeTetrahedron_face]
  change integralSingularSimplexEquiv 2 X
    (integralSingularConeTriangle x ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))
      ((coordinateHomeomorph ℝ (Fin 3)).symm (Simplex.simplexCone 1 (t, p))) = _
  rw [simplexCone_eq_triangleJoin]
  rfl

theorem integralSingularConeTriangleHomotopy_one (σ : integralSingularSimplex 2 X)
    (p : coordinateSet ℝ (Fin 3)) : integralSingularConeTriangleHomotopy x σ (1, p) = x := by
  let q : coordinateSet ℝ (Fin 2) := coordinateSingle 0
  have h : integralSingularConeTriangleHomotopy x σ (1, p) =
      integralSingularConeTriangleHomotopy x σ (1, coordinateMap (0 : Fin 3).succAbove q) := by
    change integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
      ((coordinateHomeomorph ℝ (Fin 4)).symm (Simplex.simplexCone 2 (1, p))) =
        integralSingularSimplexEquiv 3 X (integralSingularConeTetrahedron x σ)
          ((coordinateHomeomorph ℝ (Fin 4)).symm
            (Simplex.simplexCone 2 (1, coordinateMap (0 : Fin 3).succAbove q)))
    rw [Simplex.simplexCone_one, Simplex.simplexCone_one]
  rw [h, integralSingularConeTriangleHomotopy_face, integralSingularConeEdgeHomotopy_one]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeTriangleHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/OrderedSupportFace.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem reindexHomeomorph_eq_map (e : ι ≃ κ) (p : coordinateSet ℝ ι) :
    reindexHomeomorph e p = coordinateMap e p := by
  ext j
  change p.val (e.symm j) = (coordinateMap e p).val j
  have h := Convexity.StdSimplex.map_apply_of_injective e.injective p (e.symm j)
  change p (e.symm j) = (coordinateMap e p) j
  rw [e.apply_symm_apply] at h
  exact h.symm

variable [LinearOrder ι]

def orderedSupportFaceHomeomorph (s : Finset ι) {m : ℕ} (hs : s.card = m) :
    coordinateSet ℝ (Fin m) ≃ₜ supportFace s :=
  (reindexHomeomorph (s.orderIsoOfFin hs).toEquiv).trans (supportFaceHomeomorph s)

@[simp]
theorem orderedSupportFaceHomeomorph_apply_val (s : Finset ι) {m : ℕ} (hs : s.card = m)
    (p : coordinateSet ℝ (Fin m)) :
    (orderedSupportFaceHomeomorph s hs p).val = coordinateMap (s.orderEmbOfFin hs) p := by
  change coordinateMap Subtype.val (reindexHomeomorph (s.orderIsoOfFin hs).toEquiv p) = _
  rw [reindexHomeomorph_eq_map, coordinateMap_comp_apply]
  rfl

@[simp]
theorem orderedSupportFaceHomeomorph_symm_apply (s : Finset ι) {m : ℕ} (hs : s.card = m)
    (p : supportFace s) (i : Fin m) :
    (orderedSupportFaceHomeomorph s hs).symm p i = p.val (s.orderEmbOfFin hs i) := rfl

omit [Fintype ι] in
private theorem orderEmbOfFin_erase (s : Finset ι) {m : ℕ} (hs : s.card = m + 1)
    (i : Fin (m + 1))
    (he : (s.erase (s.orderEmbOfFin hs i)).card = m) :
    (s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin he =
      (Fin.succAboveOrderEmb i).trans (s.orderEmbOfFin hs) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  exact Finset.mem_erase.mpr ⟨by
    intro h
    exact Fin.succAbove_ne i j ((s.orderEmbOfFin hs).injective h),
    s.orderEmbOfFin_mem hs _⟩

theorem orderedSupportFaceHomeomorph_erase_apply_val (s : Finset ι) {m : ℕ}
    (hs : s.card = m + 1) (i : Fin (m + 1))
    (he : (s.erase (s.orderEmbOfFin hs i)).card = m) (p : coordinateSet ℝ (Fin m)) :
    (orderedSupportFaceHomeomorph (s.erase (s.orderEmbOfFin hs i)) he p).val =
      (orderedSupportFaceHomeomorph s hs (coordinateMap i.succAbove p)).val := by
  rw [orderedSupportFaceHomeomorph_apply_val, orderedSupportFaceHomeomorph_apply_val,
    coordinateMap_comp_apply, orderEmbOfFin_erase s hs i he]
  rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/OrderedSupportFace.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/ClosedCoverHomotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_continuous_homotopy_gluing (A : Set X) (B : ι → Set X)
    (hA : IsClosed A) (hB : ∀ i, IsClosed (B i))
    (hBA : ∀ i j, i ≠ j → B i ∩ B j ⊆ A)
    (f : C(X, Y)) (H : C(unitInterval × A, Y))
    (hH : ∀ x : A, H (0, x) = f x.val)
    (G : ∀ i, C(unitInterval × B i, Y))
    (hG₀ : ∀ i (x : B i), G i (0, x) = f x.val)
    (hG : ∀ i t x (hxA : x ∈ A) (hxB : x ∈ B i),
      G i (t, ⟨x, hxB⟩) = H (t, ⟨x, hxA⟩)) :
    ∃ F : C(unitInterval × ↥(A ∪ ⋃ i, B i), Y),
      (∀ x, F (0, x) = f x.val) ∧
      (∀ t (x : A), F (t, ⟨x.val, Or.inl x.property⟩) = H (t, x)) ∧
      ∀ i t (x : B i),
        F (t, ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) = G i (t, x) := by
  let U := A ∪ ⋃ i, B i
  let P := unitInterval × U
  let S : Option ι → Set P := fun o => match o with
    | none => {z | z.2.val ∈ A}
    | some i => {z | z.2.val ∈ B i}
  let φ : ∀ o, C(S o, Y) := fun o => by
    cases o with
    | none =>
      exact ⟨fun z => H (z.val.1, ⟨z.val.2.val, z.property⟩),
        H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
    | some i =>
      exact ⟨fun z => G i (z.val.1, ⟨z.val.2.val, z.property⟩),
        (G i).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  have hφ : ∀ (i j : Option ι) (z : P) (hi : z ∈ S i) (hj : z ∈ S j),
      φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hG j z.1 z.2.val hi hj).symm
    | some i =>
      cases j with
      | none => exact hG i z.1 z.2.val hj hi
      | some j =>
        by_cases hij : i = j
        · subst j
          rfl
        · have hzA := hBA i j hij ⟨hi, hj⟩
          exact (hG i z.1 z.2.val hzA hi).trans (hG j z.1 z.2.val hzA hj).symm
  have hcov : ⋃ o, S o = univ := by
    apply eq_univ_of_forall
    intro z
    rcases z.2.property with hzA | hzB
    · exact mem_iUnion.mpr ⟨none, hzA⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hzB
      exact mem_iUnion.mpr ⟨some i, hi⟩
  have hclosed : ∀ o, IsClosed (S o) := by
    intro o
    cases o with
    | none => exact hA.preimage (continuous_subtype_val.comp continuous_snd)
    | some i => exact (hB i).preimage (continuous_subtype_val.comp continuous_snd)
  let F := ContinuousMap.liftClosedCover S φ hφ hcov hclosed (locallyFinite_of_finite _)
  have hFA : ∀ t (x : A), F (t, ⟨x.val, Or.inl x.property⟩) = H (t, x) := by
    intro t x
    exact ContinuousMap.liftClosedCover_coe (S := S) (φ := φ) (hφ := hφ)
      (hcov := hcov) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := none) ⟨(t, ⟨x.val, Or.inl x.property⟩), x.property⟩
  have hFB : ∀ i t (x : B i),
      F (t, ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩) = G i (t, x) := by
    intro i t x
    exact ContinuousMap.liftClosedCover_coe (S := S) (φ := φ) (hφ := hφ)
      (hcov := hcov) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := some i) ⟨(t, ⟨x.val, Or.inr (mem_iUnion.mpr ⟨i, x.property⟩)⟩), x.property⟩
  refine ⟨F, ?_, hFA, hFB⟩
  intro x
  rcases x.property with hxA | hxB
  · exact (hFA 0 ⟨x.val, hxA⟩).trans (hH ⟨x.val, hxA⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
    exact (hFB i 0 ⟨x.val, hi⟩).trans (hG₀ i ⟨x.val, hi⟩)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homotopy/ClosedCoverHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/SkeletonHomotopyExtension.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X]

private theorem exists_extension_equiv {n : ℕ} (e : ι ≃ Fin (n + 1))
    (f : C(coordinateSet ℝ ι, X)) (H : C(unitInterval × boundary ι, X))
    (hH : ∀ p : boundary ι, H (0, p) = f p.val) :
    ∃ F : C(unitInterval × coordinateSet ℝ ι, X),
      (∀ p, F (0, p) = f p) ∧
      ∀ t (p : boundary ι), F (t, p.val) = H (t, p) := by
  let b := reindexHomeomorph e
  let eB : boundary ι ≃ₜ boundary (Fin (n + 1)) :=
    b.subtype fun p => (reindexHomeomorph_mem_boundary e p).symm
  let g : C(coordinateSet ℝ (Fin (n + 1)), X) := f.comp ⟨b.symm, b.symm.continuous⟩
  let K : C(unitInterval × boundary (Fin (n + 1)), X) :=
    H.comp ⟨fun z => (z.1, eB.symm z.2),
      continuous_fst.prodMk (eB.symm.continuous.comp continuous_snd)⟩
  have hK : ∀ p : boundary (Fin (n + 1)), K (0, p) = g p.val := by
    intro p
    exact hH (eB.symm p)
  obtain ⟨G, hG0, hGb⟩ := exists_continuous_homotopy_extension n g K hK
  refine ⟨G.comp ⟨fun z => (z.1, b z.2),
    continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro p
    change G (0, b p) = f p
    rw [hG0]
    exact congrArg f (b.symm_apply_apply p)
  · intro t p
    have h := hGb t (eB p)
    change G (t, b p.val) = H (t, eB.symm (eB p)) at h
    change G (t, b p.val) = H (t, p)
    rw [eB.symm_apply_apply] at h
    exact h

private theorem exists_extension_supportFace {k : ℕ} (s : Finset ι) (hs : s.card = k + 2)
    (f : C(coordinateSet ℝ ι, X)) (H : C(unitInterval × skeleton ι k, X))
    (hH : ∀ p : skeleton ι k, H (0, p) = f p.val) :
    ∃ G : C(unitInterval × supportFace s, X),
      (∀ p, G (0, p) = f p.val) ∧
      ∀ t (p : supportFace s) (hp : p.val ∈ skeleton ι k),
        G (t, p) = H (t, ⟨p.val, hp⟩) := by
  let b := supportFaceHomeomorph s
  let j : C(boundary s, skeleton ι k) :=
    ⟨fun p => ⟨(b p.val).val,
        (supportFaceRestrict_mem_boundary_iff_mem_skeleton hs (b p.val)).mp (by
          change supportFaceRestrict s (supportFaceInsert s p.val) ∈ boundary s
          rw [supportFaceRestrict_supportFaceInsert]
          exact p.property)⟩,
      (continuous_subtype_val.comp (b.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let fi : C(coordinateSet ℝ s, X) :=
    f.comp ⟨fun p => (b p).val, continuous_subtype_val.comp b.continuous⟩
  let Hi : C(unitInterval × boundary s, X) :=
    H.comp ⟨fun z => (z.1, j z.2), continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩
  have hHi : ∀ p : boundary s, Hi (0, p) = fi p.val := fun p => hH (j p)
  obtain ⟨K, hK0, hKb⟩ := exists_extension_equiv (Finset.equivFinOfCardEq hs) fi Hi hHi
  refine ⟨K.comp ⟨fun z => (z.1, b.symm z.2),
    continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro p
    change K (0, b.symm p) = f p.val
    rw [hK0]
    change f (b (b.symm p)).val = f p.val
    rw [b.apply_symm_apply]
  · intro t p hp
    let q : boundary s := ⟨b.symm p,
      (supportFaceRestrict_mem_boundary_iff_mem_skeleton hs p).mpr hp⟩
    have h := hKb t q
    change K (t, b.symm p) = H (t, j q) at h
    change K (t, b.symm p) = H (t, ⟨p.val, hp⟩)
    apply h.trans
    apply congrArg H
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (b (b.symm p)).val = p.val
      exact congrArg Subtype.val (b.apply_symm_apply p)

private theorem exists_extension_skeleton_succ (k : ℕ)
    (f : C(coordinateSet ℝ ι, X)) (H : C(unitInterval × skeleton ι k, X))
    (hH : ∀ p : skeleton ι k, H (0, p) = f p.val) :
    ∃ G : C(unitInterval × skeleton ι (k + 1), X),
      (∀ p, G (0, p) = f p.val) ∧
      ∀ t (p : skeleton ι k),
        G (t, ⟨p.val, skeleton_mono (Nat.le_succ k) p.property⟩) = H (t, p) := by
  classical
  let J := {s : Finset ι // s.card = k + 2}
  have hcell (s : J) := exists_extension_supportFace s.val s.property f H hH
  choose K hK0 hKA using hcell
  obtain ⟨G, hG0, hGA, _⟩ := Topology.exists_continuous_homotopy_gluing
    (skeleton ι k) (fun s : J => supportFace s.val)
    (isClosed_skeleton k) (fun s => isClosed_supportFace s.val)
    (fun s t hst => supportFace_inter_subset_skeleton s.property t.property
      (fun h => hst (Subtype.ext h)))
    f H hH K hK0 (fun s t x hxA hxB => hKA s t ⟨x, hxB⟩ hxA)
  let e : skeleton ι (k + 1) ≃ₜ
      ↥(skeleton ι k ∪ ⋃ s : J, supportFace s.val) :=
    Homeomorph.setCongr (skeleton_succ_eq_union k)
  refine ⟨G.comp ⟨fun z => (z.1, e z.2),
    continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro p
    exact hG0 (e p)
  · intro t p
    exact hGA t p

private theorem exists_extension_skeleton_add (k n : ℕ)
    (f : C(coordinateSet ℝ ι, X)) (H : C(unitInterval × skeleton ι k, X))
    (hH : ∀ p : skeleton ι k, H (0, p) = f p.val) :
    ∃ G : C(unitInterval × skeleton ι (k + n), X),
      (∀ p, G (0, p) = f p.val) ∧
      ∀ t (p : skeleton ι k),
        G (t, ⟨p.val, skeleton_mono (Nat.le_add_right k n) p.property⟩) = H (t, p) := by
  induction n with
  | zero => exact ⟨H, hH, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨G, hG0, hGA⟩ := ih
    obtain ⟨K, hK0, hKA⟩ := exists_extension_skeleton_succ (k + n) f G hG0
    refine ⟨K, hK0, ?_⟩
    intro t p
    exact (hKA t ⟨p.val, skeleton_mono (Nat.le_add_right k n) p.property⟩).trans (hGA t p)

theorem exists_continuous_homotopy_extension_skeleton (k : ℕ)
    (f : C(coordinateSet ℝ ι, X)) (H : C(unitInterval × skeleton ι k, X))
    (hH : ∀ p : skeleton ι k, H (0, p) = f p.val) :
    ∃ F : C(unitInterval × coordinateSet ℝ ι, X),
      (∀ p, F (0, p) = f p) ∧
      ∀ t (p : skeleton ι k), F (t, p.val) = H (t, p) := by
  obtain ⟨G, hG0, hGA⟩ := exists_extension_skeleton_add k (Fintype.card ι) f H hH
  have hfull : skeleton ι (k + Fintype.card ι) = Set.univ := skeleton_eq_univ (by omega)
  have hj (p : coordinateSet ℝ ι) : p ∈ skeleton ι (k + Fintype.card ι) := by
    rw [hfull]
    trivial
  let j : C(coordinateSet ℝ ι, skeleton ι (k + Fintype.card ι)) :=
    ⟨fun p => ⟨p, hj p⟩, continuous_id.subtype_mk hj⟩
  refine ⟨G.comp ⟨fun z => (z.1, j z.2),
    continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro p
    exact hG0 (j p)
  · intro t p
    exact hGA t p

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/SkeletonHomotopyExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/SkeletonSupportFaceGluing.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X]

def skeletonHomotopyDesc {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (G : (s : {s : Finset ι // s.card = k + 1}) → C(unitInterval × supportFace s.val, X))
    (hG : ∀ (s r : {s : Finset ι // s.card = k + 1}) (t : unitInterval)
      (p : coordinateSet ℝ ι) (hs : p ∈ supportFace s.val) (hr : p ∈ supportFace r.val),
      G s (t, ⟨p, hs⟩) = G r (t, ⟨p, hr⟩)) :
    C(unitInterval × skeleton ι k, X) := by
  classical
  let P := unitInterval × skeleton ι k
  let S : {s : Finset ι // s.card = k + 1} → Set P :=
    fun s => {z | z.2.val ∈ supportFace s.val}
  let φ : ∀ s, C(S s, X) := fun s =>
    ⟨fun z => G s (z.val.1, ⟨z.val.2.val, z.property⟩),
      (G s).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  have hφ : ∀ s r z (hs : z ∈ S s) (hr : z ∈ S r),
      φ s ⟨z, hs⟩ = φ r ⟨z, hr⟩ := fun s r z hs hr => hG s r z.1 z.2.val hs hr
  have hcov : ⋃ s, S s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨s, hs, hp⟩ := (mem_skeleton_iff_exists_supportFace_card_eq hk).mp z.2.property
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hp⟩
  have hclosed : ∀ s, IsClosed (S s) := fun s =>
    (isClosed_supportFace s.val).preimage (continuous_subtype_val.comp continuous_snd)
  exact ContinuousMap.liftClosedCover S φ hφ hcov hclosed (locallyFinite_of_finite _)

@[simp] theorem skeletonHomotopyDesc_supportFace {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (G : (s : {s : Finset ι // s.card = k + 1}) → C(unitInterval × supportFace s.val, X))
    (hG : ∀ (s r : {s : Finset ι // s.card = k + 1}) (t : unitInterval)
      (p : coordinateSet ℝ ι) (hs : p ∈ supportFace s.val) (hr : p ∈ supportFace r.val),
      G s (t, ⟨p, hs⟩) = G r (t, ⟨p, hr⟩))
    (s : {s : Finset ι // s.card = k + 1}) (t : unitInterval) (p : supportFace s.val) :
    skeletonHomotopyDesc hk G hG
      (t, ⟨p.val, supportFace_subset_skeleton s.property.le p.property⟩) = G s (t, p) := by
  classical
  let P := unitInterval × skeleton ι k
  let S : {s : Finset ι // s.card = k + 1} → Set P :=
    fun s => {z | z.2.val ∈ supportFace s.val}
  let φ : ∀ s, C(S s, X) := fun s =>
    ⟨fun z => G s (z.val.1, ⟨z.val.2.val, z.property⟩),
      (G s).continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  have hφ : ∀ s r z (hs : z ∈ S s) (hr : z ∈ S r),
      φ s ⟨z, hs⟩ = φ r ⟨z, hr⟩ := fun s r z hs hr => hG s r z.1 z.2.val hs hr
  have hcov : ⋃ s, S s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨s, hs, hp⟩ := (mem_skeleton_iff_exists_supportFace_card_eq hk).mp z.2.property
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hp⟩
  have hclosed : ∀ s, IsClosed (S s) := fun s =>
    (isClosed_supportFace s.val).preimage (continuous_subtype_val.comp continuous_snd)
  exact ContinuousMap.liftClosedCover_coe (S := S) (φ := φ) (hφ := hφ)
    (hcov := hcov) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _) (i := s)
    ⟨(t, ⟨p.val, supportFace_subset_skeleton s.property.le p.property⟩), p.property⟩

theorem skeletonHomotopyDesc_eq {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (G : (s : {s : Finset ι // s.card = k + 1}) → C(unitInterval × supportFace s.val, X))
    (hG : ∀ (s r : {s : Finset ι // s.card = k + 1}) (t : unitInterval)
      (p : coordinateSet ℝ ι) (hs : p ∈ supportFace s.val) (hr : p ∈ supportFace r.val),
      G s (t, ⟨p, hs⟩) = G r (t, ⟨p, hr⟩))
    (t : unitInterval) (f : coordinateSet ℝ ι → X)
    (hf : ∀ (s : {s : Finset ι // s.card = k + 1}) (p : supportFace s.val),
      G s (t, p) = f p.val)
    (p : skeleton ι k) : skeletonHomotopyDesc hk G hG (t, p) = f p.val := by
  obtain ⟨s, hs, hp⟩ := (mem_skeleton_iff_exists_supportFace_card_eq hk).mp p.property
  exact (skeletonHomotopyDesc_supportFace hk G hG ⟨s, hs⟩ t ⟨p.val, hp⟩).trans
    (hf ⟨s, hs⟩ ⟨p.val, hp⟩)

theorem skeletonHomotopyDesc_zero {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (G : (s : {s : Finset ι // s.card = k + 1}) → C(unitInterval × supportFace s.val, X))
    (hG : ∀ (s r : {s : Finset ι // s.card = k + 1}) (t : unitInterval)
      (p : coordinateSet ℝ ι) (hs : p ∈ supportFace s.val) (hr : p ∈ supportFace r.val),
      G s (t, ⟨p, hs⟩) = G r (t, ⟨p, hr⟩))
    (f : coordinateSet ℝ ι → X)
    (hf : ∀ (s : {s : Finset ι // s.card = k + 1}) (p : supportFace s.val),
      G s (0, p) = f p.val)
    (p : skeleton ι k) : skeletonHomotopyDesc hk G hG (0, p) = f p.val :=
  skeletonHomotopyDesc_eq hk G hG 0 f hf p

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/SkeletonSupportFaceGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeTriangleNaturality.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap continuous_coordinateMap
  coordinateHomeomorph coordinateHomeomorphI coordinateEquiv coordinateEquiv_map
  coordinateMap_comp_apply)
open scoped Simplicial

universe u

variable {ι : Type*} [Fintype ι] [Preorder ι]
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def simplexRestriction (n : ℕ) (τ : C(coordinateSet ℝ ι, X))
    (f : Fin (n + 1) → ι) : integralSingularSimplex n X :=
  (integralSingularSimplexEquiv n X).symm
    ((τ.comp ⟨coordinateMap f, continuous_coordinateMap f⟩).comp
      ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩)

omit [Preorder ι] [SimplyConnectedSpace X] in
private theorem simplexRestriction_apply (n : ℕ) (τ : C(coordinateSet ℝ ι, X))
    (f : Fin (n + 1) → ι) (p : coordinateSet ℝ (Fin (n + 1))) :
    integralSingularSimplexEquiv n X (simplexRestriction n τ f)
        ((coordinateHomeomorph ℝ (Fin (n + 1))).symm p) =
      τ (coordinateMap f p) := by
  change ((integralSingularSimplexEquiv n X)
    ((integralSingularSimplexEquiv n X).symm _)) _ = _
  rw [Equiv.apply_symm_apply]
  change τ (coordinateMap f ((coordinateEquiv ℝ _)
    ((coordinateEquiv ℝ _).symm p))) = _
  rw [Equiv.apply_symm_apply]

omit [Preorder ι] [SimplyConnectedSpace X] in
private theorem simplexRestriction_face (n : ℕ) (τ : C(coordinateSet ℝ ι, X))
    (f : Fin (n + 2) → ι) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (simplexRestriction (n + 1) τ f) =
      simplexRestriction n τ (f ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n X).injective
  apply ContinuousMap.ext
  intro p
  change (TopCat.of X).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of X)).δ i (simplexRestriction (n + 1) τ f)) p = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv (n + 1) X (simplexRestriction (n + 1) τ f)
    (Convexity.StdSimplex.map i.succAbove p) = _
  simp only [simplexRestriction, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  change τ (coordinateMap f
      (coordinateEquiv ℝ _ (Convexity.StdSimplex.map i.succAbove p))) =
    τ (coordinateMap (f ∘ i.succAbove) (coordinateEquiv ℝ _ p))
  rw [coordinateEquiv_map, coordinateMap_comp_apply]

private theorem eq_or_boundary_of_map_eq {n : ℕ} {f g : Fin (n + 1) → ι}
    (hf : StrictMono f) (hg : StrictMono g)
    {p q : coordinateSet ℝ (Fin (n + 1))} (h : coordinateMap f p = coordinateMap g q) :
    (f = g ∧ p = q) ∨ (p ∈ Simplex.boundary (Fin (n + 1)) ∧
      q ∈ Simplex.boundary (Fin (n + 1))) := by
  classical
  by_cases hp : p ∈ Simplex.boundary (Fin (n + 1))
  · by_cases hq : q ∈ Simplex.boundary (Fin (n + 1))
    · exact Or.inr ⟨hp, hq⟩
    · obtain ⟨hgf, hqp⟩ := Convexity.StdSimplex.eq_and_eq_of_map_eq_of_strictMono hg hf
        (fun j hj => hq ⟨j, hj⟩) h.symm
      exact Or.inl ⟨hgf.symm, hqp.symm⟩
  · exact Or.inl (Convexity.StdSimplex.eq_and_eq_of_map_eq_of_strictMono hf hg
      (fun j hj => hp ⟨j, hj⟩) h)

private theorem edge_overlap (x : X) (τ : C(coordinateSet ℝ ι, X))
    {f g : Fin 2 → ι} (hf : StrictMono f) (hg : StrictMono g)
    (t : unitInterval) (p q : coordinateSet ℝ (Fin 2))
    (h : coordinateMap f p = coordinateMap g q) :
    integralSingularConeEdgeHomotopy x (simplexRestriction 1 τ f)
        (t, coordinateHomeomorphI p) =
      integralSingularConeEdgeHomotopy x (simplexRestriction 1 τ g)
        (t, coordinateHomeomorphI q) := by
  obtain ⟨rfl, rfl⟩ | ⟨hp, hq⟩ := eq_or_boundary_of_map_eq hf hg h
  · rfl
  · rw [integralSingularConeEdgeHomotopy_boundary x _ p hp,
      integralSingularConeEdgeHomotopy_boundary x _ q hq,
      simplexRestriction_apply, simplexRestriction_apply, h]

theorem integralSingularConeTriangleHomotopy_comp_map_eq (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] (τ : C(coordinateSet ℝ ι, X))
    {f g : Fin 3 → ι} (hf : StrictMono f) (hg : StrictMono g)
    (t : unitInterval) (p q : coordinateSet ℝ (Fin 3))
    (h : coordinateMap f p = coordinateMap g q) :
    integralSingularConeTriangleHomotopy x
        ((integralSingularSimplexEquiv 2 X).symm
          ((τ.comp ⟨coordinateMap f, continuous_coordinateMap f⟩).comp
      ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩)) (t, p) =
      integralSingularConeTriangleHomotopy x
        ((integralSingularSimplexEquiv 2 X).symm
          ((τ.comp ⟨coordinateMap g, continuous_coordinateMap g⟩).comp
            ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩)) (t, q) := by
  change integralSingularConeTriangleHomotopy x (simplexRestriction 2 τ f) (t, p) =
    integralSingularConeTriangleHomotopy x (simplexRestriction 2 τ g) (t, q)
  obtain ⟨rfl, rfl⟩ | ⟨hp, hq⟩ := eq_or_boundary_of_map_eq hf hg h
  · rfl
  · obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    let p' := Simplex.faceDelete i ⟨p, hi⟩
    let q' := Simplex.faceDelete j ⟨q, hj⟩
    have hp' : coordinateMap i.succAbove p' = p :=
      congrArg Subtype.val (Simplex.faceInsert_faceDelete i ⟨p, hi⟩)
    have hq' : coordinateMap j.succAbove q' = q :=
      congrArg Subtype.val (Simplex.faceInsert_faceDelete j ⟨q, hj⟩)
    rw [← hp', ← hq', integralSingularConeTriangleHomotopy_face,
      integralSingularConeTriangleHomotopy_face, simplexRestriction_face, simplexRestriction_face]
    apply edge_overlap x τ (hf.comp (Fin.strictMono_succAbove i))
      (hg.comp (Fin.strictMono_succAbove j)) t p' q'
    rw [← coordinateMap_comp_apply, ← coordinateMap_comp_apply, hp', hq']
    exact h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeTriangleNaturality.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/FourSimplexConeHomotopy.lean ======
section


noncomputable section
namespace DifferentialGeometry.Topology
open Simplex
open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap continuous_coordinateMap
  coordinateEquiv coordinateHomeomorph coordinateEquiv_map)
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def supportTriangleSimplex (tau : integralSingularSimplex 4 X)
    (s : Finset (Fin 5)) (hs : s.card = 3) : integralSingularSimplex 2 X :=
  (integralSingularSimplexEquiv 2 X).symm
    ((integralSingularSimplexEquiv 4 X tau).comp
      ⟨Convexity.StdSimplex.map (s.orderEmbOfFin hs),
        Convexity.StdSimplex.continuous_map ℝ (s.orderEmbOfFin hs)⟩)

omit [SimplyConnectedSpace X] in
private theorem supportTriangleSimplex_apply (tau : integralSingularSimplex 4 X)
    (s : Finset (Fin 5)) (hs : s.card = 3) (p : coordinateSet ℝ (Fin 3)) :
    integralSingularSimplexEquiv 2 X (supportTriangleSimplex tau s hs)
        ((coordinateHomeomorph ℝ (Fin 3)).symm p) =
      integralSingularSimplexEquiv 4 X tau
        ((coordinateHomeomorph ℝ (Fin 5)).symm
          (Simplex.orderedSupportFaceHomeomorph s hs p).val) := by
  rw [supportTriangleSimplex, Equiv.apply_symm_apply]
  change integralSingularSimplexEquiv 4 X tau
      (Convexity.StdSimplex.map (s.orderEmbOfFin hs)
        ((coordinateHomeomorph ℝ (Fin 3)).symm p)) = _
  congr 1
  apply (coordinateHomeomorph ℝ (Fin 5)).injective
  rw [Homeomorph.apply_symm_apply, orderedSupportFaceHomeomorph_apply_val]
  change coordinateEquiv ℝ _ (Convexity.StdSimplex.map _ _) = _
  rw [coordinateEquiv_map]
  exact congrArg (coordinateMap (s.orderEmbOfFin hs))
    ((coordinateHomeomorph ℝ (Fin 3)).apply_symm_apply p)

variable (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]

private def supportTriangleConeHomotopy (tau : integralSingularSimplex 4 X)
    (s : Finset (Fin 5)) (hs : s.card = 3) : C(unitInterval × Simplex.supportFace s, X) :=
  (integralSingularConeTriangleHomotopy x (supportTriangleSimplex tau s hs)).comp
    ⟨fun z => (z.1,(Simplex.orderedSupportFaceHomeomorph s hs).symm z.2),
      continuous_fst.prodMk ((Simplex.orderedSupportFaceHomeomorph s hs).symm.continuous.comp continuous_snd)⟩

private theorem supportTriangleConeHomotopy_zero (tau : integralSingularSimplex 4 X)
    (s : Finset (Fin 5)) (hs : s.card = 3) (p : Simplex.supportFace s) :
    supportTriangleConeHomotopy x tau s hs (0,p) =
      integralSingularSimplexEquiv 4 X tau ((coordinateHomeomorph ℝ (Fin 5)).symm p.val) := by
  change integralSingularConeTriangleHomotopy x (supportTriangleSimplex tau s hs)
    (0,(Simplex.orderedSupportFaceHomeomorph s hs).symm p) = _
  rw [integralSingularConeTriangleHomotopy_zero, supportTriangleSimplex_apply,
    Homeomorph.apply_symm_apply]

private theorem supportTriangleConeHomotopy_one (tau : integralSingularSimplex 4 X)
    (s : Finset (Fin 5)) (hs : s.card = 3) (p : Simplex.supportFace s) :
    supportTriangleConeHomotopy x tau s hs (1,p) = x :=
  integralSingularConeTriangleHomotopy_one x (supportTriangleSimplex tau s hs) _


private theorem supportFace_homotopy_overlap
    (tau : integralSingularSimplex 4 X)
    (s r : {s : Finset (Fin 5) // s.card = 3})
    (t : unitInterval) (p : coordinateSet ℝ (Fin 5))
    (hs : p ∈ Simplex.supportFace s.val) (hr : p ∈ Simplex.supportFace r.val) :
    supportTriangleConeHomotopy x tau s.val s.property (t,⟨p,hs⟩) =
      supportTriangleConeHomotopy x tau r.val r.property (t,⟨p,hr⟩) := by
  let es := orderedSupportFaceHomeomorph s.val s.property
  let er := orderedSupportFaceHomeomorph r.val r.property
  change integralSingularConeTriangleHomotopy x (supportTriangleSimplex tau s.val s.property)
      (t, es.symm ⟨p,hs⟩) =
    integralSingularConeTriangleHomotopy x (supportTriangleSimplex tau r.val r.property)
      (t, er.symm ⟨p,hr⟩)
  let τ : C(coordinateSet ℝ (Fin 5), X) :=
    (integralSingularSimplexEquiv 4 X tau).comp
      ⟨(coordinateHomeomorph ℝ (Fin 5)).symm,
        (coordinateHomeomorph ℝ (Fin 5)).symm.continuous⟩
  have hrestrict (s : Finset (Fin 5)) (hs : s.card = 3) :
      supportTriangleSimplex tau s hs =
        (integralSingularSimplexEquiv 2 X).symm
          ((τ.comp ⟨coordinateMap (s.orderEmbOfFin hs),
            continuous_coordinateMap (s.orderEmbOfFin hs)⟩).comp
              ⟨coordinateEquiv ℝ _, (coordinateHomeomorph ℝ _).continuous⟩) := by
    apply (integralSingularSimplexEquiv 2 X).injective
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro q
    change integralSingularSimplexEquiv 2 X (supportTriangleSimplex tau s hs) q =
      integralSingularSimplexEquiv 4 X tau
        ((coordinateHomeomorph ℝ (Fin 5)).symm
          (coordinateMap (s.orderEmbOfFin hs) (coordinateEquiv ℝ (Fin 3) q)))
    rw [← coordinateEquiv_map]
    change integralSingularSimplexEquiv 2 X (supportTriangleSimplex tau s hs) q =
      integralSingularSimplexEquiv 4 X tau
        ((coordinateHomeomorph ℝ (Fin 5)).symm
          (coordinateHomeomorph ℝ (Fin 5) (Convexity.StdSimplex.map (s.orderEmbOfFin hs) q)))
    rw [Homeomorph.symm_apply_apply, supportTriangleSimplex, Equiv.apply_symm_apply]
    rfl
  rw [hrestrict, hrestrict]
  apply integralSingularConeTriangleHomotopy_comp_map_eq x τ
    (s.val.orderEmbOfFin s.property).strictMono
    (r.val.orderEmbOfFin r.property).strictMono
  calc
    coordinateMap (s.val.orderEmbOfFin s.property) (es.symm ⟨p,hs⟩) = p := by
      rw [← orderedSupportFaceHomeomorph_apply_val]
      exact congrArg Subtype.val (es.apply_symm_apply ⟨p,hs⟩)
    _ = coordinateMap (r.val.orderEmbOfFin r.property) (er.symm ⟨p,hr⟩) := by
      rw [← orderedSupportFaceHomeomorph_apply_val]
      exact (congrArg Subtype.val (er.apply_symm_apply ⟨p,hr⟩)).symm


theorem exists_fourSimplex_cone_triangle_homotopy
    (tau : integralSingularSimplex 4 X) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin 5), X),
      (∀ p, F (0,p) = integralSingularSimplexEquiv 4 X tau
        ((coordinateHomeomorph ℝ (Fin 5)).symm p)) ∧
      (∀ (s : Finset (Fin 5)) (hs : s.card = 3) (t : unitInterval)
        (p : coordinateSet ℝ (Fin 3)),
        F (t,coordinateMap (s.orderEmbOfFin hs) p) =
          integralSingularConeTriangleHomotopy x
            ((integralSingularSimplexEquiv 2 X).symm
              ((integralSingularSimplexEquiv 4 X tau).comp
                ⟨Convexity.StdSimplex.map (s.orderEmbOfFin hs),
                  Convexity.StdSimplex.continuous_map ℝ (s.orderEmbOfFin hs)⟩)) (t,p)) ∧
      ∀ p : Simplex.skeleton (Fin 5) 2, F (1,p.val) = x := by
  let f : C(coordinateSet ℝ (Fin 5), X) :=
    (integralSingularSimplexEquiv 4 X tau).comp
      ⟨(coordinateHomeomorph ℝ (Fin 5)).symm,
        (coordinateHomeomorph ℝ (Fin 5)).symm.continuous⟩
  let G : (s : {s : Finset (Fin 5) // s.card = 3}) →
      C(unitInterval × supportFace s.val, X) :=
    fun s => supportTriangleConeHomotopy x tau s.val s.property
  have hG : ∀ (s r : {s : Finset (Fin 5) // s.card = 3}) (t : unitInterval)
      (p : coordinateSet ℝ (Fin 5)) (hs : p ∈ supportFace s.val) (hr : p ∈ supportFace r.val),
      G s (t,⟨p,hs⟩) = G r (t,⟨p,hr⟩) := supportFace_homotopy_overlap x tau
  let H := skeletonHomotopyDesc (show 2 + 1 ≤ Fintype.card (Fin 5) by decide) G hG
  have hH : ∀ p : skeleton (Fin 5) 2,
      H (0,p) = f p.val :=
    skeletonHomotopyDesc_zero _ G hG f
      (fun s p => supportTriangleConeHomotopy_zero x tau s.val s.property p)
  obtain ⟨F,hF0,hFs⟩ := exists_continuous_homotopy_extension_skeleton 2
    f H hH
  refine ⟨F,hF0,?_,?_⟩
  · intro s hs t p
    let e := orderedSupportFaceHomeomorph s hs
    have h := (hFs t ⟨(e p).val, supportFace_subset_skeleton hs.le (e p).property⟩).trans
      (skeletonHomotopyDesc_supportFace _ G hG ⟨s,hs⟩ t (e p))
    change F (t,(e p).val) =
      integralSingularConeTriangleHomotopy x (supportTriangleSimplex tau s hs)
        (t,e.symm (e p)) at h
    rw [e.symm_apply_apply] at h
    rw [orderedSupportFaceHomeomorph_apply_val] at h
    exact h
  · intro p
    exact (hFs 1 p).trans (skeletonHomotopyDesc_eq _ G hG 1 (fun _ => x)
      (fun s p => supportTriangleConeHomotopy_one x tau s.val s.property p) p)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/FourSimplexConeHomotopy.lean ======
