-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/TetrahedronHomotopyExtension.lean, DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeletonGluing.lean, DifferentialGeometry/Topology/Simplex/TetrahedronEdgeIntersection.lean, DifferentialGeometry/Topology/Homology/TetrahedronConeHomotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.HomotopyExtension
import Submission.DG.Topology.Simplex.TetrahedronOneSkeleton
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.CompactOpen
import Mathlib.Order.Fin.Basic
import Submission.DG.Topology.Simplex.MapInjectivity
import Submission.DG.Topology.Homology.ConeEdgeHomotopy

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronHomotopyExtension.lean ======
section


noncomputable section
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {X : Type*} [TopologicalSpace X]

theorem exists_continuous_homotopy_extension_tetrahedronOneSkeleton
    (f : C(coordinateSet ℝ (Fin 4), X))
    (H : C(unitInterval × tetrahedronOneSkeleton, X))
    (hH : ∀ p : tetrahedronOneSkeleton, H (0, p) = f p.val) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin 4), X),
      (∀ p, F (0, p) = f p) ∧
      ∀ t (p : tetrahedronOneSkeleton), F (t, p.val) = H (t, p) := by
  classical
  have hface (i : Fin 4) :
      ∃ G : C(unitInterval × coordinateSet ℝ (Fin 3), X),
        (∀ p, G (0, p) = f (coordinateMap i.succAbove p)) ∧
        ∀ t (q : boundary (Fin 3)),
          G (t, q.val) = H (t, faceBoundaryIntoTetrahedronOneSkeleton i q) := by
    let fi : C(coordinateSet ℝ (Fin 3), X) :=
      f.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩
    let Hi : C(unitInterval × boundary (Fin 3), X) :=
      H.comp ⟨fun z => (z.1, faceBoundaryIntoTetrahedronOneSkeleton i z.2),
        continuous_fst.prodMk ((faceBoundaryIntoTetrahedronOneSkeleton i).continuous.comp continuous_snd)⟩
    have hHi : ∀ q : boundary (Fin 3), Hi (0, q) = fi q.val := by
      intro q
      exact hH (faceBoundaryIntoTetrahedronOneSkeleton i q)
    exact exists_continuous_homotopy_extension 2 fi Hi hHi
  choose G hG0 hGb using hface
  have hcomp : ∀ (i : Fin 4) (j : Fin 3)
      (p : coordinateSet ℝ (Fin 2)) (t : unitInterval),
      G i (t, coordinateMap j.succAbove p) =
        G (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p t
    exact tetrahedronOneSkeleton_restriction_compatibility
      (fun i q => G i (t, q)) (fun q => H (t, q)) (fun i q => hGb i t q) i j p
  obtain ⟨F, hF0, hFb⟩ := exists_continuous_homotopy_extension_of_faces 1 f G (fun i j t p => hcomp i j p t) hG0
  refine ⟨F, hF0, ?_⟩
  intro t p
  obtain ⟨i, q, rfl⟩ := exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
  exact (hFb i t q.val).trans (hGb i t q)

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronHomotopyExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeletonGluing.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

def edgeIntoTetrahedronOneSkeleton (i : Fin 4) (j : Fin 3) :
    C(coordinateSet ℝ (Fin 2), tetrahedronOneSkeleton) :=
  (faceBoundaryIntoTetrahedronOneSkeleton i).comp
    ⟨fun p => ⟨coordinateMap j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩,
      (continuous_coordinateMap j.succAbove).subtype_mk _⟩

@[simp] theorem edgeIntoTetrahedronOneSkeleton_val (i : Fin 4) (j : Fin 3)
    (p : coordinateSet ℝ (Fin 2)) :
    (edgeIntoTetrahedronOneSkeleton i j p).val =
      coordinateMap i.succAbove (coordinateMap j.succAbove p) := rfl

theorem exists_edgeIntoTetrahedronOneSkeleton_eq (p : tetrahedronOneSkeleton) :
    ∃ (i : Fin 4) (j : Fin 3) (q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j q = p := by
  obtain ⟨i, q, rfl⟩ := exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
  obtain ⟨j, hj⟩ := q.property
  let r := faceDelete j ⟨q.val, hj⟩
  refine ⟨i, j, r, ?_⟩
  apply congrArg (faceBoundaryIntoTetrahedronOneSkeleton i)
  apply Subtype.ext
  exact congrArg (fun z : face j => z.val) (faceInsert_faceDelete j ⟨q.val, hj⟩)

private def tetrahedronEdgeQuotientMap :
    C((Fin 4 × Fin 3) × coordinateSet ℝ (Fin 2), tetrahedronOneSkeleton) :=
  ⟨fun z => edgeIntoTetrahedronOneSkeleton z.1.1 z.1.2 z.2,
    continuous_prod_of_discrete_left.mpr fun i =>
      (edgeIntoTetrahedronOneSkeleton i.1 i.2).continuous⟩

private theorem tetrahedronEdgeQuotientMap_surjective :
    Function.Surjective tetrahedronEdgeQuotientMap := by
  intro p
  obtain ⟨i, j, q, hq⟩ := exists_edgeIntoTetrahedronOneSkeleton_eq p
  exact ⟨((i, j), q), hq⟩

private theorem tetrahedronEdgeQuotientMap_isQuotientMap :
    Topology.IsQuotientMap tetrahedronEdgeQuotientMap :=
  Topology.IsQuotientMap.of_surjective_continuous tetrahedronEdgeQuotientMap_surjective
    tetrahedronEdgeQuotientMap.continuous

variable {X : Type*} [TopologicalSpace X]

def tetrahedronOneSkeletonDesc
    (f : Fin 4 → Fin 3 → C(coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q) : C(tetrahedronOneSkeleton, X) := by
  let F : C((Fin 4 × Fin 3) × coordinateSet ℝ (Fin 2), X) :=
    ⟨fun z => f z.1.1 z.1.2 z.2,
      continuous_prod_of_discrete_left.mpr fun i => (f i.1 i.2).continuous⟩
  have hF : Function.FactorsThrough F tetrahedronEdgeQuotientMap := by
    intro a b hab
    exact h a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2 hab
  exact tetrahedronEdgeQuotientMap_isQuotientMap.lift F hF

@[simp] theorem tetrahedronOneSkeletonDesc_edge
    (f : Fin 4 → Fin 3 → C(coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    tetrahedronOneSkeletonDesc f h (edgeIntoTetrahedronOneSkeleton i j p) = f i j p := by
  let F : C((Fin 4 × Fin 3) × coordinateSet ℝ (Fin 2), X) :=
    ⟨fun z => f z.1.1 z.1.2 z.2,
      continuous_prod_of_discrete_left.mpr fun i => (f i.1 i.2).continuous⟩
  have hF : Function.FactorsThrough F tetrahedronEdgeQuotientMap := by
    intro a b hab
    exact h a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2 hab
  have he := tetrahedronEdgeQuotientMap_isQuotientMap.lift_comp F hF
  exact congrArg (fun k => k ((i, j), p)) he

theorem tetrahedronOneSkeletonDesc_unique
    (f : Fin 4 → Fin 3 → C(coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j p = f k l q)
    (g : C(tetrahedronOneSkeleton, X))
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      g (edgeIntoTetrahedronOneSkeleton i j p) = f i j p) :
    g = tetrahedronOneSkeletonDesc f h := by
  ext p
  obtain ⟨i, j, q, rfl⟩ := exists_edgeIntoTetrahedronOneSkeleton_eq p
  rw [hg, tetrahedronOneSkeletonDesc_edge]

private def tetrahedronEdgePathMap
    (f : Fin 4 → Fin 3 → C(unitInterval × coordinateSet ℝ (Fin 2), X)) :
    Fin 4 → Fin 3 → C(coordinateSet ℝ (Fin 2), C(unitInterval, X)) := fun i j =>
  ((f i j).comp ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩).curry

def tetrahedronOneSkeletonHomotopyDesc
    (f : Fin 4 → Fin 3 → C(unitInterval × coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)) (t : unitInterval),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q)) :
    C(unitInterval × tetrahedronOneSkeleton, X) := by
  let F := tetrahedronEdgePathMap f
  have hF : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        F i j p = F k l q := by
    intro i k j l p q hpq
    apply ContinuousMap.ext
    intro t
    exact h i k j l p q t hpq
  exact (tetrahedronOneSkeletonDesc F hF).uncurry.comp
    ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩

@[simp] theorem tetrahedronOneSkeletonHomotopyDesc_edge
    (f : Fin 4 → Fin 3 → C(unitInterval × coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)) (t : unitInterval),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q))
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) (t : unitInterval) :
    tetrahedronOneSkeletonHomotopyDesc f h (t, edgeIntoTetrahedronOneSkeleton i j p) =
      f i j (t, p) := by
  let F := tetrahedronEdgePathMap f
  have hF : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        F i j p = F k l q := by
    intro i k j l p q hpq
    apply ContinuousMap.ext
    intro t
    exact h i k j l p q t hpq
  change tetrahedronOneSkeletonDesc F hF (edgeIntoTetrahedronOneSkeleton i j p) t = _
  rw [tetrahedronOneSkeletonDesc_edge F hF]
  rfl

theorem tetrahedronOneSkeletonHomotopyDesc_eq
    (f : Fin 4 → Fin 3 → C(unitInterval × coordinateSet ℝ (Fin 2), X))
    (h : ∀ (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)) (t : unitInterval),
      edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q →
        f i j (t, p) = f k l (t, q))
    (t : unitInterval) (g : tetrahedronOneSkeleton → X)
    (hg : ∀ (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      f i j (t, p) = g (edgeIntoTetrahedronOneSkeleton i j p))
    (p : tetrahedronOneSkeleton) :
    tetrahedronOneSkeletonHomotopyDesc f h (t, p) = g p := by
  obtain ⟨i, j, q, rfl⟩ := exists_edgeIntoTetrahedronOneSkeleton_eq p
  rw [tetrahedronOneSkeletonHomotopyDesc_edge, hg]

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronOneSkeletonGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronEdgeIntersection.lean ======
section


noncomputable section
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
open Set

theorem edgeIntoTetrahedronOneSkeleton_injective (i : Fin 4) (j : Fin 3) :
    Function.Injective (edgeIntoTetrahedronOneSkeleton i j) := by
  intro p q h
  apply (faceHomeomorph j).injective
  apply Subtype.ext
  apply (faceHomeomorph i).injective
  apply Subtype.ext
  change coordinateMap i.succAbove (coordinateMap j.succAbove p) =
    coordinateMap i.succAbove (coordinateMap j.succAbove q)
  exact congrArg (fun r : tetrahedronOneSkeleton => r.val) h

theorem edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary
    (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2))
    (hp : p ∉ boundary (Fin 2))
    (h : edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q) :
    edgeIntoTetrahedronOneSkeleton i j = edgeIntoTetrahedronOneSkeleton k l ∧ p = q := by
  have hmap : coordinateMap (i.succAbove ∘ j.succAbove) p =
      coordinateMap (k.succAbove ∘ l.succAbove) q := by
    rw [← coordinateMap_comp_apply, ← coordinateMap_comp_apply]
    exact congrArg (fun r : tetrahedronOneSkeleton => r.val) h
  obtain ⟨hf, hpq⟩ := Convexity.StdSimplex.eq_and_eq_of_map_eq_of_strictMono
    ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove j))
    ((Fin.strictMono_succAbove k).comp (Fin.strictMono_succAbove l))
    (fun a ha => hp ⟨a, ha⟩) hmap
  refine ⟨?_, hpq⟩
  apply ContinuousMap.ext
  intro r
  apply Subtype.ext
  change coordinateMap i.succAbove (coordinateMap j.succAbove r) =
    coordinateMap k.succAbove (coordinateMap l.succAbove r)
  rw [coordinateMap_comp_apply, coordinateMap_comp_apply, hf]

theorem edgeIntoTetrahedronOneSkeleton_intersection
    (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2))
    (h : edgeIntoTetrahedronOneSkeleton i j p = edgeIntoTetrahedronOneSkeleton k l q) :
    (edgeIntoTetrahedronOneSkeleton i j = edgeIntoTetrahedronOneSkeleton k l ∧ p = q) ∨
      (p ∈ boundary (Fin 2) ∧ q ∈ boundary (Fin 2)) := by
  by_cases hp : p ∈ boundary (Fin 2)
  · by_cases hq : q ∈ boundary (Fin 2)
    · exact Or.inr ⟨hp, hq⟩
    · obtain ⟨he, hpq⟩ := edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary k i l j q p hq h.symm
      exact Or.inl ⟨he.symm, hpq.symm⟩
  · exact Or.inl (edgeIntoTetrahedronOneSkeleton_eq_of_not_mem_boundary i k j l p q hp h)

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronEdgeIntersection.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/TetrahedronConeHomotopy.lean ======
section


noncomputable section
namespace DifferentialGeometry.Topology
open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateHomeomorph
  coordinateHomeomorphI coordinateEquiv_map)
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def tetrahedronEdgeSimplex (tau : integralSingularSimplex 3 X) (i : Fin 4) (j : Fin 3) :
    integralSingularSimplex 1 X :=
  (TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)

omit [SimplyConnectedSpace X] in
private theorem tetrahedronEdgeSimplex_apply (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    integralSingularSimplexEquiv 1 X (tetrahedronEdgeSimplex tau i j)
        ((coordinateHomeomorph ℝ (Fin 2)).symm p) =
      integralSingularSimplexEquiv 3 X tau
        ((coordinateHomeomorph ℝ (Fin 4)).symm
          (coordinateMap i.succAbove (coordinateMap j.succAbove p))) := by
  obtain ⟨p, rfl⟩ := (coordinateHomeomorph ℝ (Fin 2)).surjective p
  change (TopCat.of X).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau)) _ = _
  rw [Homeomorph.symm_apply_apply, TopCat.toSSetObjEquiv_δ_apply,
    TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv 3 X tau _ =
    integralSingularSimplexEquiv 3 X tau
      ((coordinateHomeomorph ℝ (Fin 4)).symm
        (coordinateMap i.succAbove (coordinateMap j.succAbove
          (Convexity.StdSimplex.coordinateEquiv ℝ (Fin 2) p))))
  rw [← coordinateEquiv_map, ← coordinateEquiv_map]
  exact congrArg _ ((coordinateHomeomorph ℝ (Fin 4)).symm_apply_apply _).symm

private def tetrahedronEdgeConeHomotopy (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) : C(unitInterval × coordinateSet ℝ (Fin 2), X) :=
  (integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau i j)).comp
    ⟨fun z => (z.1, coordinateHomeomorphI z.2),
      continuous_fst.prodMk (coordinateHomeomorphI.continuous.comp continuous_snd)⟩

private theorem tetrahedronEdgeConeHomotopy_zero (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    tetrahedronEdgeConeHomotopy x tau i j (0,p) =
      integralSingularSimplexEquiv 3 X tau
        ((coordinateHomeomorph ℝ (Fin 4)).symm
          (coordinateMap i.succAbove (coordinateMap j.succAbove p))) := by
  change integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau i j)
    (0, coordinateHomeomorphI p) = _
  rw [integralSingularConeEdgeHomotopy_zero]
  have h := integralPathSimplex_apply (integralSimplexPath (tetrahedronEdgeSimplex tau i j))
    ((coordinateHomeomorph ℝ (Fin 2)).symm p)
  rw [integralPathSimplex_simplexPath] at h
  exact h.symm.trans (tetrahedronEdgeSimplex_apply tau i j p)


private theorem tetrahedronEdgeConeHomotopy_one (x : X) (tau : integralSingularSimplex 3 X)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    tetrahedronEdgeConeHomotopy x tau i j (1,p) = x :=
  integralSingularConeEdgeHomotopy_one x (tetrahedronEdgeSimplex tau i j) _

private theorem tetrahedronEdgeConeHomotopy_eq_of_mem_boundary
    (x : X) (tau : integralSingularSimplex 3 X)
    (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2))
    (hp : p ∈ Simplex.boundary (Fin 2)) (hq : q ∈ Simplex.boundary (Fin 2))
    (hpq : Simplex.edgeIntoTetrahedronOneSkeleton i j p =
      Simplex.edgeIntoTetrahedronOneSkeleton k l q) (t : unitInterval) :
    tetrahedronEdgeConeHomotopy x tau i j (t,p) =
      tetrahedronEdgeConeHomotopy x tau k l (t,q) := by
  change integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau i j)
      (t, coordinateHomeomorphI p) =
    integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau k l)
      (t, coordinateHomeomorphI q)
  rw [integralSingularConeEdgeHomotopy_boundary x _ p hp,
    integralSingularConeEdgeHomotopy_boundary x _ q hq,
    tetrahedronEdgeSimplex_apply, tetrahedronEdgeSimplex_apply]
  have he : coordinateMap i.succAbove (coordinateMap j.succAbove p) =
      coordinateMap k.succAbove (coordinateMap l.succAbove q) :=
    congrArg Subtype.val hpq
  rw [he]

omit [SimplyConnectedSpace X] in
private theorem tetrahedronEdgeSimplex_eq_of_map_eq
    (tau : integralSingularSimplex 3 X) (i k : Fin 4) (j l : Fin 3)
    (he : (fun p : coordinateSet ℝ (Fin 2) => coordinateMap i.succAbove
        (coordinateMap j.succAbove p)) =
      fun p : coordinateSet ℝ (Fin 2) => coordinateMap k.succAbove
        (coordinateMap l.succAbove p)) :
    tetrahedronEdgeSimplex tau i j = tetrahedronEdgeSimplex tau k l := by
  apply (integralSingularSimplexEquiv 1 X).injective
  apply ContinuousMap.ext
  intro p
  have h := congrFun he (coordinateHomeomorph ℝ (Fin 2) p)
  have hi := tetrahedronEdgeSimplex_apply tau i j (coordinateHomeomorph ℝ (Fin 2) p)
  have hk := tetrahedronEdgeSimplex_apply tau k l (coordinateHomeomorph ℝ (Fin 2) p)
  rw [Homeomorph.symm_apply_apply] at hi hk
  exact hi.trans ((congrArg (fun q => integralSingularSimplexEquiv 3 X tau
    ((coordinateHomeomorph ℝ (Fin 4)).symm q)) h).trans hk.symm)


private theorem tetrahedronEdgeConeHomotopy_overlap
    (x : X) (tau : integralSingularSimplex 3 X)
    (i k : Fin 4) (j l : Fin 3) (p q : coordinateSet ℝ (Fin 2)) (t : unitInterval)
    (hpq : Simplex.edgeIntoTetrahedronOneSkeleton i j p =
      Simplex.edgeIntoTetrahedronOneSkeleton k l q) :
    tetrahedronEdgeConeHomotopy x tau i j (t,p) =
      tetrahedronEdgeConeHomotopy x tau k l (t,q) := by
  obtain ⟨he, rfl⟩ | ⟨hp, hq⟩ :=
    Simplex.edgeIntoTetrahedronOneSkeleton_intersection i k j l p q hpq
  · have hmap : (fun p : coordinateSet ℝ (Fin 2) => coordinateMap i.succAbove
        (coordinateMap j.succAbove p)) =
        fun p : coordinateSet ℝ (Fin 2) => coordinateMap k.succAbove
          (coordinateMap l.succAbove p) := by
      funext p
      exact congrArg Subtype.val (ContinuousMap.congr_fun he p)
    have hs := tetrahedronEdgeSimplex_eq_of_map_eq tau i k j l hmap
    change integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau i j)
        (t, coordinateHomeomorphI p) =
      integralSingularConeEdgeHomotopy x (tetrahedronEdgeSimplex tau k l)
        (t, coordinateHomeomorphI p)
    rw [hs]
  · exact tetrahedronEdgeConeHomotopy_eq_of_mem_boundary x tau i k j l p q hp hq hpq t

theorem exists_tetrahedron_cone_edge_homotopy
    (x : X) (tau : integralSingularSimplex 3 X) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin 4), X),
      (∀ p, F (0,p) = integralSingularSimplexEquiv 3 X tau
        ((coordinateHomeomorph ℝ (Fin 4)).symm p)) ∧
      (∀ (i : Fin 4) (j : Fin 3) (t : unitInterval) (p : coordinateSet ℝ (Fin 2)),
        F (t, coordinateMap i.succAbove (coordinateMap j.succAbove p)) =
          integralSingularConeEdgeHomotopy x
            ((TopCat.toSSet.obj (TopCat.of X)).δ j ((TopCat.toSSet.obj (TopCat.of X)).δ i tau))
            (t, coordinateHomeomorphI p)) ∧
      ∀ p : Simplex.tetrahedronOneSkeleton, F (1,p.val) = x := by
  let f : C(coordinateSet ℝ (Fin 4), X) :=
    (integralSingularSimplexEquiv 3 X tau).comp
      ⟨(coordinateHomeomorph ℝ (Fin 4)).symm,
        (coordinateHomeomorph ℝ (Fin 4)).symm.continuous⟩
  let H := Simplex.tetrahedronOneSkeletonHomotopyDesc (tetrahedronEdgeConeHomotopy x tau)
    (tetrahedronEdgeConeHomotopy_overlap x tau)
  have hH : ∀ p : Simplex.tetrahedronOneSkeleton,
      H (0,p) = f p.val := by
    intro p
    exact Simplex.tetrahedronOneSkeletonHomotopyDesc_eq _ _ 0
      (fun p => f p.val)
      (tetrahedronEdgeConeHomotopy_zero x tau) p
  obtain ⟨F, hF0, hFs⟩ := Simplex.exists_continuous_homotopy_extension_tetrahedronOneSkeleton
    f H hH
  refine ⟨F, hF0, ?_, ?_⟩
  · intro i j t p
    exact (hFs t (Simplex.edgeIntoTetrahedronOneSkeleton i j p)).trans
      (Simplex.tetrahedronOneSkeletonHomotopyDesc_edge _ _ i j p t)
  · intro p
    exact (hFs 1 p).trans
      (Simplex.tetrahedronOneSkeletonHomotopyDesc_eq _ _ 1 (fun _ => x)
        (tetrahedronEdgeConeHomotopy_one x tau) p)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/TetrahedronConeHomotopy.lean ======
