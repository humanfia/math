import Submission.CrossModels

namespace Submission.PolygonModels

open LeanEval.Geometry.PlatonicClassification
open Submission.CrossModels

open scoped Topology

/-- Identify the complex plane isometrically with the benchmark's
two-dimensional Euclidean space. -/
noncomputable def complexToEuclidean : ℂ ≃ₗᵢ[ℝ] E 2 :=
  Complex.orthonormalBasisOneI.repr

/-- A root of unity regarded as a point of the Euclidean plane. -/
noncomputable def rootVertex {m : ℕ}
    (z : rootsOfUnity m ℂ) : E 2 :=
  complexToEuclidean ((z.1 : ℂˣ) : ℂ)

theorem rootVertex_injective {m : ℕ} :
    Function.Injective (rootVertex : rootsOfUnity m ℂ → E 2) := by
  intro z w h
  apply Subtype.ext
  apply Units.ext
  exact complexToEuclidean.injective h

/-- The standard cyclic indexing of the roots used by a polygon. -/
noncomputable def cyclicRoot (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    rootsOfUnity (4 * (k + 1)) ℂ := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  exact rootsOfUnityCircleEquiv (4 * (k + 1))
    (ZMod.rootsOfUnityAddChar (4 * (k + 1)) j)

theorem cyclicRoot_val (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    ((cyclicRoot k j).val : ℂ) =
      Complex.exp
        (2 * Real.pi * Complex.I * j.val /
          (4 * (k + 1) : ℕ)) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  simpa only [cyclicRoot] using
    rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar_val
      (4 * (k + 1)) j

theorem cyclicRoot_bijective (k : ℕ) :
    Function.Bijective (cyclicRoot k) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  exact (rootsOfUnityCircleEquiv (4 * (k + 1))).bijective.comp
    (bijective_rootsOfUnityAddChar (4 * (k + 1)))

/-- The cyclic indexing as an equivalence, used to recover the index of
an arbitrary polygon vertex. -/
noncomputable def cyclicRootEquiv (k : ℕ) :
    ZMod (4 * (k + 1)) ≃ rootsOfUnity (4 * (k + 1)) ℂ :=
  Equiv.ofBijective (cyclicRoot k) (cyclicRoot_bijective k)

@[simp]
theorem cyclicRootEquiv_apply (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    cyclicRootEquiv k j = cyclicRoot k j :=
  rfl

theorem cyclicRoot_add (k : ℕ)
    (i j : ZMod (4 * (k + 1))) :
    cyclicRoot k (i + j) = cyclicRoot k i * cyclicRoot k j := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  simp only [cyclicRoot]
  rw [AddChar.map_add_eq_mul, map_mul]

/-- A cyclically indexed polygon vertex. -/
noncomputable def cyclicVertex (k : ℕ)
    (j : ZMod (4 * (k + 1))) : E 2 :=
  rootVertex (cyclicRoot k j)

theorem cyclicVertex_injective (k : ℕ) :
    Function.Injective
      (fun j : ZMod (4 * (k + 1)) => cyclicVertex k j) :=
  rootVertex_injective.comp (cyclicRoot_bijective k).1

/-- The vertices of a regular polygon whose order is the positive
multiple of four `4 * (k + 1)`. -/
noncomputable def polygonVertices (k : ℕ) : Finset (E 2) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  letI : Fintype (rootsOfUnity (4 * (k + 1)) ℂ) :=
    Fintype.ofEquiv (ZMod (4 * (k + 1))) (cyclicRootEquiv k)
  exact Finset.univ.image
    (rootVertex (m := 4 * (k + 1)))

@[simp]
theorem coe_polygonVertices (k : ℕ) :
    (polygonVertices k : Set (E 2)) =
      Set.range
        (rootVertex :
          rootsOfUnity (4 * (k + 1)) ℂ → E 2) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  simp [polygonVertices]

@[simp]
theorem rootVertex_mem_polygonVertices {k : ℕ}
    (z : rootsOfUnity (4 * (k + 1)) ℂ) :
    rootVertex z ∈ polygonVertices k := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  simp [polygonVertices]

@[simp]
theorem cyclicVertex_mem_polygonVertices (k : ℕ)
    (j : ZMod (4 * (k + 1))) :
    cyclicVertex k j ∈ polygonVertices k :=
  rootVertex_mem_polygonVertices (cyclicRoot k j)

theorem polygonVertex_eq_cyclicVertex {k : ℕ} {x : E 2}
    (hx : x ∈ polygonVertices k) :
    ∃ j : ZMod (4 * (k + 1)), x = cyclicVertex k j := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  change x ∈ (polygonVertices k : Set (E 2)) at hx
  rw [coe_polygonVertices] at hx
  rcases hx with ⟨z, rfl⟩
  rcases (cyclicRoot_bijective k).2 z with ⟨j, rfl⟩
  exact ⟨j, rfl⟩

theorem rootVertex_norm {m : ℕ} [NeZero m]
    (z : rootsOfUnity m ℂ) :
    ‖rootVertex z‖ = 1 := by
  rw [rootVertex, LinearIsometryEquiv.norm_map]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity z.property

private theorem rootVertex_extreme {k : ℕ}
    (z : rootsOfUnity (4 * (k + 1)) ℂ) :
    rootVertex z ∈
      Set.extremePoints ℝ
        (convexHull ℝ (polygonVertices k : Set (E 2))) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  let V : Set (E 2) := (polygonVertices k : Set (E 2))
  have hverticesBall : V ⊆ Metric.closedBall (0 : E 2) 1 := by
    intro x hx
    have hxrange :
        x ∈ Set.range
          (rootVertex :
            rootsOfUnity (4 * (k + 1)) ℂ → E 2) := by
      rw [← coe_polygonVertices k]
      exact hx
    rcases hxrange with ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, rootVertex_norm]
  have hHullBall :
      convexHull ℝ V ⊆ Metric.closedBall (0 : E 2) 1 :=
    convexHull_min hverticesBall (convex_closedBall (0 : E 2) 1)
  have hzSphere :
      rootVertex z ∈ Metric.sphere (0 : E 2) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, rootVertex_norm]
  have hzExtremeBall :
      rootVertex z ∈
        Set.extremePoints ℝ
          (Metric.closedBall (0 : E 2) 1) :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall
      (0 : E 2) one_ne_zero hzSphere
  have hzHull :
      rootVertex z ∈ convexHull ℝ V :=
    subset_convexHull ℝ V (by simp [V])
  exact
    ((isExtreme_singleton.mpr hzExtremeBall).mono
      hHullBall (Set.singleton_subset_iff.mpr hzHull)).mem_extremePoints

/-- The listed roots of unity are exactly the extreme points of their
convex hull. -/
theorem polygonVertices_eq_extremePoints (m : ℕ) :
    (polygonVertices m : Set (E 2)) =
      Set.extremePoints ℝ
        (convexHull ℝ (polygonVertices m : Set (E 2))) := by
  letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hxrange :
        x ∈ Set.range
          (rootVertex :
            rootsOfUnity (4 * (m + 1)) ℂ → E 2) := by
      rw [← coe_polygonVertices m]
      exact hx
    rcases hxrange with ⟨z, rfl⟩
    exact rootVertex_extreme z
  · exact extremePoints_convexHull_subset

@[simp]
theorem polygonVertices_card (m : ℕ) :
    (polygonVertices m).card = 4 * (m + 1) := by
  letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
  letI : Fintype (rootsOfUnity (4 * (m + 1)) ℂ) :=
    Fintype.ofEquiv (ZMod (4 * (m + 1))) (cyclicRootEquiv m)
  rw [polygonVertices,
    Finset.card_image_of_injective _ rootVertex_injective,
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    Complex.card_rootsOfUnity]

/-- The complex axis point prescribed by a signed two-dimensional
coordinate label. -/
def axisValue (p : Fin 2 × Bool) : ℂ :=
  if p.1 = 0 then signValue p.2 else signValue p.2 * Complex.I

@[simp]
theorem axisValue_pow_four (p : Fin 2 × Bool) :
    axisValue p ^ 4 = 1 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [axisValue, signValue]

/-- A fourth root of unity with the sign and coordinate prescribed by a
signed two-dimensional coordinate label. -/
noncomputable def axisRoot (k : ℕ) (p : Fin 2 × Bool) :
    rootsOfUnity (4 * (k + 1)) ℂ := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  exact rootsOfUnity.mkOfPowEq (axisValue p) (by
    rw [pow_mul, axisValue_pow_four]
    simp)

@[simp]
theorem rootVertex_axisRoot (k : ℕ) (p : Fin 2 × Bool) :
    rootVertex (axisRoot k p) = signedBasisVertex p := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    ext j <;> fin_cases j <;>
      simp [axisRoot, rootVertex, complexToEuclidean,
        axisValue, signedBasisVertex, signValue]

theorem crossVertices_subset_polygonVertices (k : ℕ) :
    (crossVertices 2 : Set (E 2)) ⊆
      (polygonVertices k : Set (E 2)) := by
  intro x hx
  rw [coe_crossVertices] at hx
  rcases hx with ⟨p, rfl⟩
  rw [← rootVertex_axisRoot k p]
  exact rootVertex_mem_polygonVertices (axisRoot k p)

/-- A regular-polygon model with a nonzero number of vertices divisible
by four. -/
noncomputable def polygon (k : ℕ) : ConvexPolytope 2 := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  exact
    { vertices := polygonVertices k
      vertices_nonempty :=
        ⟨rootVertex (1 : rootsOfUnity (4 * (k + 1)) ℂ), by simp⟩
      vertices_eq_extremePoints :=
        polygonVertices_eq_extremePoints k }

@[simp]
theorem polygon_toSet (k : ℕ) :
    (polygon k).toSet =
      convexHull ℝ
        (polygonVertices k : Set (E 2)) :=
  rfl

theorem polygon_isFullDim (k : ℕ) :
    (polygon k).IsFullDim := by
  have hspanVertices :
      vectorSpan ℝ
          (polygonVertices k : Set (E 2)) =
        ⊤ := by
    apply top_unique
    rw [← crossVertices_vectorSpan_eq_top 2]
    exact vectorSpan_mono ℝ
      (crossVertices_subset_polygonVertices k)
  have hspan :
      vectorSpan ℝ (polygon k).toSet = ⊤ := by
    rw [polygon_toSet, ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan, hspanVertices]
  rw [ConvexPolytope.IsFullDim, ConvexPolytope.dim, hspan,
    finrank_top, finrank_euclideanSpace_fin]

@[simp]
theorem polygon_vertices_card (k : ℕ) :
    (polygon k).vertices.card = 4 * (k + 1) := by
  letI : NeZero (4 * (k + 1)) := ⟨by omega⟩
  exact polygonVertices_card k

end Submission.PolygonModels
