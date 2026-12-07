-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/ClassificationOfSurfaces/Moise/CommonSubdivision.lean, DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ThinKiteMove.lean, DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FreeTriangleMove.lean, DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ConeExtension.lean, DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FinitePLHomeomorph.lean, DifferentialGeometry/External/ClassificationOfSurfaces/Moise/PLMoves.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.ClassificationOfSurfaces.Moise.FreeTriangle
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Separation.Connected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/CommonSubdivision.lean ======
section


/-!
# Common subdivisions of finite plane triangle meshes

The finite common-refinement theorem used in Moise Chapter 5.  To make a source mesh
subordinate to a target mesh with the same support, cut it by every barycentric-coordinate
hyperplane of every target triangle.  The resulting chambers lie in target triangles.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- An affine map which is injective on a nondegenerate closed triangle sends its three
vertices to an affinely independent triple.

The hypothesis is deliberately local.  This is the form needed when a facewise-affine
embedding is known to be injective only on the simplex on which its affine formula is valid. -/
theorem affineIndependent_comp_of_injOn_convexHull
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] V)
    (hf : Set.InjOn f (convexHull ℝ (Set.range p))) :
    AffineIndependent ℝ (f ∘ p) := by
  classical
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ hw₁ hw₂ hw
  let B : ℝ := ∑ i : Fin 3, (|w₁ i| + |w₂ i|)
  have hB : 0 ≤ B := by
    exact Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  let r : ℝ := (6 * (B + 1))⁻¹
  have hden : 0 < 6 * (B + 1) := mul_pos (by norm_num) (by linarith)
  have hr : 0 < r := inv_pos.mpr hden
  have hrmul : r * (B + 1) = 1 / 6 := by
    dsimp only [r]
    rw [inv_mul_eq_div]
    field_simp [ne_of_gt hden]
  let u : Fin 3 → ℝ := fun _ => 1 / 3
  let x : Fin 3 → ℝ := AffineMap.lineMap u w₁ r
  let y : Fin 3 → ℝ := AffineMap.lineMap u w₂ r
  have hw₁lower (i : Fin 3) : -B ≤ w₁ i := by
    have hi :
        |w₁ i| ≤ ∑ j : Fin 3, (|w₁ j| + |w₂ j|) := by
      apply le_trans (le_add_of_nonneg_right (abs_nonneg (w₂ i)))
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (abs_nonneg (w₁ j)) (abs_nonneg (w₂ j)))
        (Finset.mem_univ i)
    exact (neg_le_of_abs_le hi)
  have hw₂lower (i : Fin 3) : -B ≤ w₂ i := by
    have hi :
        |w₂ i| ≤ ∑ j : Fin 3, (|w₁ j| + |w₂ j|) := by
      apply le_trans (le_add_of_nonneg_left (abs_nonneg (w₁ i)))
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (abs_nonneg (w₁ j)) (abs_nonneg (w₂ j)))
        (Finset.mem_univ i)
    exact (neg_le_of_abs_le hi)
  have hx0 (i : Fin 3) : 0 ≤ x i := by
    have hmul := mul_le_mul_of_nonneg_left (hw₁lower i) hr.le
    dsimp only [x, u]
    rw [AffineMap.lineMap_apply_module]
    change 0 ≤ (1 - r) * (1 / 3) + r * w₁ i
    nlinarith
  have hy0 (i : Fin 3) : 0 ≤ y i := by
    have hmul := mul_le_mul_of_nonneg_left (hw₂lower i) hr.le
    dsimp only [y, u]
    rw [AffineMap.lineMap_apply_module]
    change 0 ≤ (1 - r) * (1 / 3) + r * w₂ i
    nlinarith
  have hu : ∑ i : Fin 3, u i = 1 := by
    simp [u]
  have hxsum : ∑ i : Fin 3, x i = 1 := by
    simp only [x, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu, hw₁]
    ring
  have hysum : ∑ i : Fin 3, y i = 1 := by
    simp only [y, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu, hw₂]
    ring
  let px := Finset.univ.affineCombination ℝ p x
  let py := Finset.univ.affineCombination ℝ p y
  have hpx : px ∈ convexHull ℝ (Set.range p) := by
    exact affineCombination_mem_convexHull (fun i _ => hx0 i) hxsum
  have hpy : py ∈ convexHull ℝ (Set.range p) := by
    exact affineCombination_mem_convexHull (fun i _ => hy0 i) hysum
  have hfw :
      f (Finset.univ.affineCombination ℝ p w₁) =
        f (Finset.univ.affineCombination ℝ p w₂) := by
    rw [Finset.univ.map_affineCombination p w₁ hw₁ f,
      Finset.univ.map_affineCombination p w₂ hw₂ f]
    exact hw
  have hfxy : f px = f py := by
    change
      f (Finset.univ.affineCombination ℝ p x) =
        f (Finset.univ.affineCombination ℝ p y)
    rw [← Finset.univ.lineMap_affineCombination u w₁ r p,
      ← Finset.univ.lineMap_affineCombination u w₂ r p,
      f.apply_lineMap, f.apply_lineMap, hfw]
  have hpxy : px = py := hf hpx hpy hfxy
  have hxy : x = y :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp hp
      x y hxsum hysum hpxy
  funext i
  have hi := congrFun hxy i
  dsimp only [x, y, u] at hi
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hi
  change (1 - r) * (1 / 3) + r * w₁ i =
    (1 - r) * (1 / 3) + r * w₂ i at hi
  exact (mul_left_cancel₀ hr.ne' (by linarith : r * w₁ i = r * w₂ i))

/-- In the plane, local injectivity of an affine map on one nondegenerate triangle already
forces global injectivity. -/
theorem affineMap_injective_of_injOn_convexHull
    (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] Plane)
    (hf : Set.InjOn f (convexHull ℝ (Set.range p))) :
    Function.Injective f := by
  let q : Fin 3 → Plane := f ∘ p
  have hq : AffineIndependent ℝ q :=
    affineIndependent_comp_of_injOn_convexHull p hp f hf
  let e : Plane ≃ᵃ[ℝ] Plane := triangleAffineEquiv p q hp hq
  have hfe : f = e.toAffineMap := by
    apply AffineMap.ext_on
      ((hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp [Plane]))
    rintro x ⟨i, rfl⟩
    exact (triangleAffineEquiv_apply p q hp hq i).symm
  rw [hfe]
  exact e.injective

/-- The same local hypothesis makes a planar affine map surjective. -/
theorem affineMap_surjective_of_injOn_convexHull
    (p : Fin 3 → Plane) (hp : AffineIndependent ℝ p)
    (f : Plane →ᵃ[ℝ] Plane)
    (hf : Set.InjOn f (convexHull ℝ (Set.range p))) :
    Function.Surjective f := by
  let q : Fin 3 → Plane := f ∘ p
  have hq : AffineIndependent ℝ q :=
    affineIndependent_comp_of_injOn_convexHull p hp f hf
  let e : Plane ≃ᵃ[ℝ] Plane := triangleAffineEquiv p q hp hq
  have hfe : f = e.toAffineMap := by
    apply AffineMap.ext_on
      ((hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp [Plane]))
    rintro x ⟨i, rfl⟩
    exact (triangleAffineEquiv_apply p q hp hq i).symm
  rw [hfe]
  exact e.surjective

namespace TriangleMesh

variable (M : TriangleMesh)

/-- Barycentric coordinates in one maximal mesh triangle, extended by zero to all mesh
vertices.  This is the triangle-mesh-native counterpart of `PlaneComplex.faceCoords`; keeping
the codomain definitionally equal to `M.Vertex → ℝ` avoids transports through
`M.toPlaneComplex.Vertex`. -/
noncomputable def triangleCoords (T : M.Triangle) :
    Plane →ᵃ[ℝ] (M.Vertex → ℝ) := by
  classical
  let b := affineBasisOfTriangle
    (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  exact AffineMap.pi fun v =>
    if hv : v ∈ T.1 then
      b.coord (M.triangleEquiv T ⟨v, hv⟩)
    else
      AffineMap.const ℝ Plane 0

@[simp] theorem triangleCoords_apply_of_mem (T : M.Triangle)
    {v : M.Vertex} (hv : v ∈ T.1) (p : Plane) :
    M.triangleCoords T p v =
      (affineBasisOfTriangle
        (M.position ∘ M.orderedVertex T)
        (M.orderedVertex_affineIndependent T)).coord
          (M.triangleEquiv T ⟨v, hv⟩) p := by
  classical
  simp [triangleCoords, hv]

@[simp] theorem triangleCoords_apply_of_notMem (T : M.Triangle)
    {v : M.Vertex} (hv : v ∉ T.1) (p : Plane) :
    M.triangleCoords T p v = 0 := by
  classical
  simp [triangleCoords, hv]

theorem triangleCoords_support (T : M.Triangle) (p : Plane) :
    ∀ v ∉ T.1, M.triangleCoords T p v = 0 :=
  fun _ hv => M.triangleCoords_apply_of_notMem T hv p

theorem sum_triangleCoords (T : M.Triangle) (p : Plane) :
    ∑ v, M.triangleCoords T p v = 1 := by
  classical
  let b := affineBasisOfTriangle
    (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  calc
    ∑ v, M.triangleCoords T p v =
        ∑ v ∈ T.1, M.triangleCoords T p v := by
      symm
      exact Finset.sum_subset (Finset.subset_univ T.1)
        (fun v _ hv => M.triangleCoords_apply_of_notMem T hv p)
    _ = ∑ v : T.1, M.triangleCoords T p v.1 := by
      rw [Finset.sum_coe_sort]
    _ =
        ∑ v : T.1, b.coord (M.triangleEquiv T v) p := by
      apply Finset.sum_congr rfl
      intro v hv
      exact M.triangleCoords_apply_of_mem T v.2 p
    _ = ∑ i : Fin 3, b.coord i p :=
      (M.triangleEquiv T).sum_comp (fun i => b.coord i p)
    _ = 1 := b.sum_coord_apply_eq_one p

theorem baryEval_triangleCoords (T : M.Triangle) (p : Plane) :
    M.toPlaneComplex.baryEval (M.triangleCoords T p) = p := by
  classical
  let b := affineBasisOfTriangle
    (M.position ∘ M.orderedVertex T)
    (M.orderedVertex_affineIndependent T)
  rw [M.toPlaneComplex.baryEval_eq_sum_of_support
    (M.triangleCoords_support T p)]
  erw [← Finset.sum_coe_sort]
  calc
    ∑ v : T.1, M.triangleCoords T p v.1 • M.position v.1 =
        ∑ v : T.1, b.coord (M.triangleEquiv T v) p •
          M.position v.1 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [M.triangleCoords_apply_of_mem T v.2 p]
    _ = ∑ i : Fin 3, b.coord i p •
          M.position (M.orderedVertex T i) := by
      calc
        _ = ∑ v : T.1, b.coord (M.triangleEquiv T v) p •
            M.position (M.orderedVertex T (M.triangleEquiv T v)) := by
          apply Finset.sum_congr rfl
          intro v hv
          congr 2
          exact congrArg Subtype.val
            ((M.triangleEquiv T).symm_apply_apply v).symm
        _ = _ :=
          (M.triangleEquiv T).sum_comp
            (fun i => b.coord i p • M.position (M.orderedVertex T i))
    _ = p := by
      change ∑ i : Fin 3, b.coord i p • b i = p
      exact b.linear_combination_coord_eq_self p

theorem triangleCoords_nonneg_of_mem (T : M.Triangle) {p : Plane}
    (hp : p ∈ M.triangleCarrier T.1) (v : M.Vertex) :
    0 ≤ M.triangleCoords T p v := by
  by_cases hv : v ∈ T.1
  · let k : Fin 3 := M.triangleEquiv T ⟨v, hv⟩
    rw [M.triangleCoords_apply_of_mem T hv p]
    change 0 ≤ M.oppositeCoord T k p
    exact M.oppositeCoord_nonneg_of_mem_parent T k hp
  · rw [M.triangleCoords_apply_of_notMem T hv p]

/-- The barycentric-coordinate hyperplanes of all maximal triangles. -/
noncomputable def coordinateLines : List (Plane →ᵃ[ℝ] ℝ) :=
  (Finset.univ : Finset M.Triangle).toList.flatMap fun t =>
    (Finset.univ : Finset (Fin 3)).toList.map (M.oppositeCoord t)

theorem oppositeCoord_mem_coordinateLines (t : M.Triangle) (k : Fin 3) :
    M.oppositeCoord t k ∈ M.coordinateLines := by
  simp [coordinateLines]

/-- Cut `M` by every coordinate hyperplane of `N`. -/
noncomputable def refineTo (M N : TriangleMesh) : TriangleMesh :=
  M.refineByLines N.coordinateLines

theorem refineTo_support (N : TriangleMesh) :
    (M.refineTo N).toPlaneComplex.support = M.toPlaneComplex.support :=
  M.refineByLines_support N.coordinateLines

theorem refineTo_subdivides_left (N : TriangleMesh) :
    (M.refineTo N).toPlaneComplex.Subdivides M.toPlaneComplex :=
  M.refineByLines_subdivides N.coordinateLines

theorem refineTo_isMonochromatic (N : TriangleMesh) (t : N.Triangle) (k : Fin 3) :
    (M.refineTo N).IsMonochromatic (N.oppositeCoord t k) :=
  M.refineByLines_isMonochromatic_of_mem N.coordinateLines
    (N.oppositeCoord_mem_coordinateLines t k)

/-- The interior of a nonnegative affine half-space is its strictly positive half-space. -/
theorem interior_affine_nonneg_of_surjective (f : Plane →ᵃ[ℝ] ℝ)
    (hf : Function.Surjective f) :
    interior {x | 0 ≤ f x} = {x | 0 < f x} := by
  change interior (f ⁻¹' Set.Ici 0) = f ⁻¹' Set.Ioi 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional hf).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Ici]

/-- The interior of a nonpositive affine half-space is its strictly negative half-space. -/
theorem interior_affine_nonpos_of_surjective (f : Plane →ᵃ[ℝ] ℝ)
    (hf : Function.Surjective f) :
    interior {x | f x ≤ 0} = {x | f x < 0} := by
  change interior (f ⁻¹' Set.Iic 0) = f ⁻¹' Set.Iio 0
  rw [← (f.isOpenMap f.continuous_of_finiteDimensional hf).preimage_interior_eq_interior_preimage
      f.continuous_of_finiteDimensional, interior_Iic]

/-- Every maximal chamber of `M.refineTo N` lies in a maximal triangle of `N`, provided the
two original meshes have the same support. -/
theorem exists_target_triangle_of_refineTo
    (N : TriangleMesh) (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support)
    (T : (M.refineTo N).Triangle) :
    ∃ U : N.Triangle,
      (M.refineTo N).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  let R := M.refineTo N
  obtain ⟨x, hx⟩ := R.interior_triangleCarrier_nonempty T
  have hxSupport : x ∈ N.toPlaneComplex.support := by
    rw [← hsupport, ← M.refineTo_support N]
    rw [R.toPlaneComplex_support]
    exact Set.mem_iUnion.mpr ⟨T.1, Set.mem_iUnion.mpr ⟨T.2, interior_subset hx⟩⟩
  rw [N.toPlaneComplex_support] at hxSupport
  simp only [Set.mem_iUnion] at hxSupport
  obtain ⟨u, hu, hxu⟩ := hxSupport
  let U : N.Triangle := ⟨u, hu⟩
  refine ⟨U, ?_⟩
  have hxCoordPos (k : Fin 3) : 0 < N.oppositeCoord U k x := by
    have hxnonneg : 0 ≤ N.oppositeCoord U k x :=
      N.oppositeCoord_nonneg_of_mem_parent U k hxu
    rcases M.refineTo_isMonochromatic N U k T.1 T.2 with hpos | hneg
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | 0 ≤ N.oppositeCoord U k p} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hpos v hv
        · exact ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint := interior_mono hsubset hx
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonneg_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint
      exact hxint
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | N.oppositeCoord U k p ≤ 0} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hneg v hv
        · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint := interior_mono hsubset hx
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonpos_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint
      change N.oppositeCoord U k x < 0 at hxint
      linarith
  intro p hp
  let b := affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
    (N.orderedVertex_affineIndependent U)
  have hcarrier : N.triangleCarrier U.1 = {q | ∀ k : Fin 3, 0 ≤ b.coord k q} := by
    rw [TriangleMesh.triangleCarrier]
    have hrange : N.position '' (U.1 : Set N.Vertex) = Set.range b := by
      change N.position '' (U.1 : Set N.Vertex) =
        Set.range (N.position ∘ N.orderedVertex U)
      rw [Set.range_comp, N.range_orderedVertex U]
    rw [hrange, b.convexHull_eq_nonneg_coord]
  rw [hcarrier]
  intro k
  change 0 ≤ N.oppositeCoord U k p
  rcases M.refineTo_isMonochromatic N U k T.1 T.2 with hpos | hneg
  · apply convexHull_min ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k)) hp
    rintro q ⟨v, hv, rfl⟩
    exact hpos v hv
  · have hsubset : R.triangleCarrier T.1 ⊆ {q | N.oppositeCoord U k q ≤ 0} := by
      apply convexHull_min
      · rintro q ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
    have hpnonpos := hsubset hp
    have hxpos := hxCoordPos k
    have hxnonpos := hsubset (interior_subset hx)
    exfalso
    exact (not_lt_of_ge hxnonpos) hxpos

/-- A chamber cut by at least all target coordinate lines and whose interior meets the target
support lies in one target triangle. -/
theorem exists_target_triangle_of_refineByLines_of_interior_inter_support
    (N : TriangleMesh) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hlines : ∀ a ∈ N.coordinateLines, a ∈ lines)
    (T : (M.refineByLines lines).Triangle)
    (hhit : (interior ((M.refineByLines lines).triangleCarrier T.1) ∩
      N.toPlaneComplex.support).Nonempty) :
    ∃ U : N.Triangle,
      (M.refineByLines lines).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  let R := M.refineByLines lines
  obtain ⟨x, hxint, hxSupport⟩ := hhit
  rw [N.toPlaneComplex_support] at hxSupport
  simp only [Set.mem_iUnion] at hxSupport
  obtain ⟨u, hu, hxu⟩ := hxSupport
  let U : N.Triangle := ⟨u, hu⟩
  refine ⟨U, ?_⟩
  have hmono (k : Fin 3) : R.IsMonochromatic (N.oppositeCoord U k) :=
    M.refineByLines_isMonochromatic_of_mem lines
      (hlines _ (N.oppositeCoord_mem_coordinateLines U k))
  have hxCoordPos (k : Fin 3) : 0 < N.oppositeCoord U k x := by
    have hxnonneg : 0 ≤ N.oppositeCoord U k x :=
      N.oppositeCoord_nonneg_of_mem_parent U k hxu
    rcases hmono k T.1 T.2 with hpos | hneg
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | 0 ≤ N.oppositeCoord U k p} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hpos v hv
        · exact ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint' := interior_mono hsubset hxint
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonneg_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint'
      exact hxint'
    · have hsubset : R.triangleCarrier T.1 ⊆ {p | N.oppositeCoord U k p ≤ 0} := by
        apply convexHull_min
        · rintro p ⟨v, hv, rfl⟩
          exact hneg v hv
        · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
      have hxint' := interior_mono hsubset hxint
      have hsurj : Function.Surjective (N.oppositeCoord U k) := by
        simpa only [oppositeCoord] using
          (affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
            (N.orderedVertex_affineIndependent U)).surjective_coord k
      rw [interior_affine_nonpos_of_surjective (N.oppositeCoord U k)
        hsurj] at hxint'
      change N.oppositeCoord U k x < 0 at hxint'
      linarith
  intro p hp
  let b := affineBasisOfTriangle (N.position ∘ N.orderedVertex U)
    (N.orderedVertex_affineIndependent U)
  have hcarrier : N.triangleCarrier U.1 = {q | ∀ k : Fin 3, 0 ≤ b.coord k q} := by
    rw [TriangleMesh.triangleCarrier]
    have hrange : N.position '' (U.1 : Set N.Vertex) = Set.range b := by
      change N.position '' (U.1 : Set N.Vertex) =
        Set.range (N.position ∘ N.orderedVertex U)
      rw [Set.range_comp, N.range_orderedVertex U]
    rw [hrange, b.convexHull_eq_nonneg_coord]
  rw [hcarrier]
  intro k
  change 0 ≤ N.oppositeCoord U k p
  rcases hmono k T.1 T.2 with hpos | hneg
  · apply convexHull_min ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (N.oppositeCoord U k)) hp
    rintro q ⟨v, hv, rfl⟩
    exact hpos v hv
  · have hsubset : R.triangleCarrier T.1 ⊆ {q | N.oppositeCoord U k q ≤ 0} := by
      apply convexHull_min
      · rintro q ⟨v, hv, rfl⟩
        exact hneg v hv
      · exact ((convex_Iic (0 : ℝ)).affine_preimage (N.oppositeCoord U k))
    have hxnonpos := hsubset (interior_subset hxint)
    exact False.elim ((not_lt_of_ge hxnonpos) (hxCoordPos k))

/-- A chamber whose interior meets the target support lies in one target triangle.  Unlike
`exists_target_triangle_of_refineTo`, the source and target supports need not agree. -/
theorem exists_target_triangle_of_refineTo_of_interior_inter_support
    (N : TriangleMesh) (T : (M.refineTo N).Triangle)
    (hhit : (interior ((M.refineTo N).triangleCarrier T.1) ∩
      N.toPlaneComplex.support).Nonempty) :
    ∃ U : N.Triangle,
      (M.refineTo N).triangleCarrier T.1 ⊆ N.triangleCarrier U.1 := by
  exact M.exists_target_triangle_of_refineByLines_of_interior_inter_support N
    N.coordinateLines (fun _ ha => ha) T hhit

/-- Cut `M` by every face line of `N`, then retain exactly the chambers whose interiors meet
the support of `N`.  This is the unequal-support version of common refinement used in the local
Radó weld. -/
noncomputable def refineToSupport (N : TriangleMesh) : TriangleMesh :=
  by
    classical
    exact (M.refineTo N).restrictTriangles fun t ↦
      (interior ((M.refineTo N).triangleCarrier t) ∩
        N.toPlaneComplex.support).Nonempty

theorem refineToSupport_triangle_mem (N : TriangleMesh)
    {t : Finset (M.refineToSupport N).Vertex} :
    t ∈ (M.refineToSupport N).triangles ↔
      t ∈ (M.refineTo N).triangles ∧
        (interior ((M.refineTo N).triangleCarrier t) ∩
          N.toPlaneComplex.support).Nonempty := by
  classical
  exact (M.refineTo N).mem_restrictTriangles_triangles _

/-- If the source mesh contains the target support, restricting their line refinement recovers
the target support exactly. -/
theorem refineToSupport_support (N : TriangleMesh)
    (hsub : N.toPlaneComplex.support ⊆ M.toPlaneComplex.support) :
    (M.refineToSupport N).toPlaneComplex.support =
      N.toPlaneComplex.support := by
  classical
  let R := M.refineTo N
  let L := M.refineToSupport N
  apply Set.Subset.antisymm
  · rw [TriangleMesh.toPlaneComplex_support]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    have htData := (M.refineToSupport_triangle_mem N).mp ht
    let T : R.Triangle := ⟨t, htData.1⟩
    obtain ⟨U, hTU⟩ :=
      M.exists_target_triangle_of_refineTo_of_interior_inter_support N T htData.2
    rw [TriangleMesh.toPlaneComplex_support]
    exact Set.mem_iUnion.mpr ⟨U.1, Set.mem_iUnion.mpr ⟨U.2, hTU hxt⟩⟩
  · rw [TriangleMesh.toPlaneComplex_support]
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    let U : N.Triangle := ⟨u, hu⟩
    have hinterior : interior (N.triangleCarrier u) ⊆
        L.toPlaneComplex.support := by
      intro y hy
      have hyN : y ∈ N.toPlaneComplex.support := by
        rw [TriangleMesh.toPlaneComplex_support]
        exact Set.mem_iUnion.mpr
          ⟨u, Set.mem_iUnion.mpr ⟨hu, interior_subset hy⟩⟩
      have hyR₀ : y ∈ (M.refineTo N).toPlaneComplex.support := by
        rw [M.refineTo_support N]
        exact hsub hyN
      have hyR : y ∈ R.toPlaneComplex.support := by
        simpa only [R] using hyR₀
      rw [TriangleMesh.toPlaneComplex_support] at hyR
      simp only [Set.mem_iUnion] at hyR
      obtain ⟨t, ht, hyt⟩ := hyR
      let T : R.Triangle := ⟨t, ht⟩
      have hyClosure : y ∈ closure (interior (R.triangleCarrier t)) := by
        rw [R.closure_interior_triangleCarrier T]
        exact hyt
      have hyInterClosure : y ∈ closure
          (interior (N.triangleCarrier u) ∩
            interior (R.triangleCarrier t)) :=
        isOpen_interior.inter_closure ⟨hy, hyClosure⟩
      obtain ⟨z, hzN, hzR⟩ := Set.Nonempty.of_closure ⟨y, hyInterClosure⟩
      have htKeep : t ∈ L.triangles :=
        (M.refineToSupport_triangle_mem N).mpr
          ⟨ht, ⟨z, hzR, by
            rw [TriangleMesh.toPlaneComplex_support]
            exact Set.mem_iUnion.mpr
              ⟨u, Set.mem_iUnion.mpr ⟨hu, interior_subset hzN⟩⟩⟩⟩
      rw [TriangleMesh.toPlaneComplex_support]
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨htKeep, hyt⟩⟩
    change x ∈ N.triangleCarrier u at hxu
    rw [← N.closure_interior_triangleCarrier U] at hxu
    exact closure_minimal hinterior L.toPlaneComplex.isCompact_support.isClosed hxu

/-- The support-restricted refinement is a genuine subdivision of the smaller target mesh. -/
theorem refineToSupport_subdivides (N : TriangleMesh)
    (hsub : N.toPlaneComplex.support ⊆ M.toPlaneComplex.support) :
    (M.refineToSupport N).toPlaneComplex.Subdivides N.toPlaneComplex := by
  constructor
  · exact M.refineToSupport_support N hsub
  · intro s hs
    obtain ⟨-, t, ht, hst⟩ := (M.refineToSupport N).mem_faces_iff.mp hs
    have htData := (M.refineToSupport_triangle_mem N).mp ht
    let T : (M.refineTo N).Triangle := ⟨t, htData.1⟩
    obtain ⟨U, hTU⟩ :=
      M.exists_target_triangle_of_refineTo_of_interior_inter_support N T htData.2
    refine ⟨U.1, N.mem_faces_iff.mpr ⟨?_, U.1, U.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [N.card_triangle U.1 U.2]; omega)
    · exact (convexHull_mono (Set.image_mono hst)).trans hTU

/-- `M.refineTo N` is a subdivision of `N` when the two meshes have the same support. -/
theorem refineTo_subdivides_right (N : TriangleMesh)
    (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support) :
    (M.refineTo N).toPlaneComplex.Subdivides N.toPlaneComplex := by
  constructor
  · exact (M.refineTo_support N).trans hsupport
  · intro s hs
    obtain ⟨-, t, ht, hst⟩ := (M.refineTo N).mem_faces_iff.mp hs
    let T : (M.refineTo N).Triangle := ⟨t, ht⟩
    obtain ⟨U, hTU⟩ := M.exists_target_triangle_of_refineTo N hsupport T
    refine ⟨U.1, N.mem_faces_iff.mpr ⟨?_, U.1, U.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [N.card_triangle U.1 U.2]; omega)
    · exact (convexHull_mono (Set.image_mono hst)).trans hTU

/-- Two finite plane triangle meshes with equal support have an explicit common subdivision. -/
theorem exists_common_subdivision (N : TriangleMesh)
    (hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support) :
    ∃ R : TriangleMesh,
      R.toPlaneComplex.Subdivides M.toPlaneComplex ∧
        R.toPlaneComplex.Subdivides N.toPlaneComplex := by
  exact ⟨M.refineTo N, M.refineTo_subdivides_left N,
    M.refineTo_subdivides_right N hsupport⟩

end TriangleMesh

namespace PlaneComplex

variable (K : PlaneComplex)

/-- Regard the two-dimensional faces of a plane complex as the maximal triangles of a mesh. -/
noncomputable def toTriangleMesh : TriangleMesh where
  Vertex := K.Vertex
  position := K.position
  position_injective := K.position_injective
  triangles := K.cells
  card_triangle := fun _ ht => K.card_of_mem_cells ht
  affineIndependent_triangle := fun t ht => K.affineIndependent t (K.mem_simplexes_of_mem_cells ht)
  triangle_inter := fun s hs t ht =>
    K.face_inter s (K.mem_simplexes_of_mem_cells hs) t (K.mem_simplexes_of_mem_cells ht)

@[simp] theorem toTriangleMesh_position : K.toTriangleMesh.position = K.position := rfl

@[simp] theorem toTriangleMesh_triangles : K.toTriangleMesh.triangles = K.cells := rfl

/-- Passing a pure two-dimensional complex to its maximal-triangle mesh preserves support. -/
theorem toTriangleMesh_support (hpure : K.IsPure2) :
    K.toTriangleMesh.toPlaneComplex.support = K.support := by
  rw [TriangleMesh.toPlaneComplex_support]
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    exact K.cellCarrier_subset_support (K.mem_simplexes_of_mem_cells ht) hxt
  · intro x hx
    rw [PlaneComplex.support] at hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    have htcell : t ∈ K.cells := Finset.mem_filter.mpr ⟨ht, htcard⟩
    exact ⟨t, htcell, convexHull_mono (Set.image_mono hst) hxs⟩

/-- The maximal-triangle mesh of a pure complex is a subdivision of the original complex. -/
theorem toTriangleMesh_toPlaneComplex_subdivides (hpure : K.IsPure2) :
    K.toTriangleMesh.toPlaneComplex.Subdivides K := by
  constructor
  · exact K.toTriangleMesh_support hpure
  · intro s hs
    obtain ⟨-, t, ht, hst⟩ := K.toTriangleMesh.mem_faces_iff.mp hs
    exact ⟨t, K.mem_simplexes_of_mem_cells ht,
      convexHull_mono (Set.image_mono hst)⟩

/-- Pure finite plane complexes with equal support have a common triangle-mesh subdivision. -/
theorem exists_common_subdivision {K L : PlaneComplex}
    (hKpure : K.IsPure2) (hLpure : L.IsPure2) (hsupport : K.support = L.support) :
    ∃ R : TriangleMesh,
      R.toPlaneComplex.Subdivides K ∧ R.toPlaneComplex.Subdivides L := by
  have hmeshSupport : K.toTriangleMesh.toPlaneComplex.support =
      L.toTriangleMesh.toPlaneComplex.support := by
    rw [K.toTriangleMesh_support hKpure, L.toTriangleMesh_support hLpure, hsupport]
  obtain ⟨R, hRK, hRL⟩ := K.toTriangleMesh.exists_common_subdivision
    L.toTriangleMesh hmeshSupport
  refine ⟨R, hRK.trans ?_, hRL.trans ?_⟩
  · constructor
    · exact K.toTriangleMesh_support hKpure
    · intro s hs
      obtain ⟨-, t, ht, hst⟩ := K.toTriangleMesh.mem_faces_iff.mp hs
      exact ⟨t, K.mem_simplexes_of_mem_cells ht,
        convexHull_mono (Set.image_mono hst)⟩
  · constructor
    · exact L.toTriangleMesh_support hLpure
    · intro s hs
      obtain ⟨-, t, ht, hst⟩ := L.toTriangleMesh.mem_faces_iff.mp hs
      exact ⟨t, L.mem_simplexes_of_mem_cells ht,
        convexHull_mono (Set.image_mono hst)⟩

end PlaneComplex

/-- An affine self-map of the plane which is injective on a set with nonempty interior is
injective everywhere. -/
theorem affineMap_injective_of_injOn_of_interior_nonempty
    (g : Plane →ᵃ[ℝ] Plane) {A : Set Plane} (hA : (interior A).Nonempty)
    (hinj : Set.InjOn g A) : Function.Injective g := by
  intro p q hpq
  by_contra hpqne
  obtain ⟨x, hx⟩ := hA
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let d : Plane := q - p
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hpqne)
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t : ℝ := r / (2 * ‖d‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hnorm)
  let y : Plane := t • d + x
  have hyball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show y - x = t • d by simp [y]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have hnormne : ‖d‖ ≠ 0 := hnorm.ne'
    field_simp [hnormne]
    nlinarith
  have hyA : y ∈ A := hball hyball
  have hxA : x ∈ A := interior_subset hx
  have hgy : g y = g x := by
    change g (t • d +ᵥ x) = g x
    rw [g.map_vadd, map_smul, show d = q -ᵥ p by rfl, g.linearMap_vsub, hpq,
      vsub_self, smul_zero, zero_vadd]
  have hyx : y = x := hinj hyA hxA hgy
  have htd : t • d = 0 := by
    change t • d + x = x at hyx
    exact add_right_cancel (hyx.trans (zero_add x).symm)
  exact hd ((smul_eq_zero.mp htd).resolve_left ht.ne')

namespace PlaneComplex

variable (K : PlaneComplex)

/-- Map a complex through a facewise-affine map which is injective only on its support.

Unlike `mapComplex`, this construction does not require an irrelevant global injectivity
hypothesis.  The additional vertex hypothesis excludes unused vertices, whose images would not
be controlled by injectivity on the support. -/
noncomputable def mapComplexOn (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) : PlaneComplex where
  Vertex := K.Vertex
  position := f ∘ K.position
  position_injective := by
    intro v w hvw
    exact K.position_injective (hinj (hvertex v) (hvertex w) hvw)
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    by_cases hcard : s.card ≤ 2
    · let A : Finset Plane := s.image (f ∘ K.position)
      have hAcard : A.card ≤ 2 := Finset.card_image_le.trans hcard
      let e : s ↪ A :=
        { toFun := fun v =>
            ⟨f (K.position v), Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
          inj' := by
            intro v w hvw
            apply Subtype.ext
            apply K.position_injective
            apply hinj (hvertex v) (hvertex w)
            exact congrArg Subtype.val hvw }
      exact (affineIndependent_finset_of_card_le_two A hAcard).comp_embedding e
    · have hcard3 : s.card = 3 := by
        have := K.card_le_three s hs
        omega
      obtain ⟨g, hfg⟩ := haffine s hs
      have hinterior : (interior (K.cellCarrier s)).Nonempty := by
        rw [PlaneComplex.cellCarrier]
        have hrange : Set.range (fun v : s => K.position v) =
            K.position '' (s : Set K.Vertex) := by
          ext x
          simp
        rw [← hrange]
        apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
        exact ((K.affineIndependent s hs).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
          (by simp [hcard3, Plane])
      have hgInjOn : Set.InjOn g (K.cellCarrier s) := by
        intro x hx y hy hxy
        apply hinj (K.cellCarrier_subset_support hs hx) (K.cellCarrier_subset_support hs hy)
        rw [hfg hx, hfg hy]
        exact hxy
      have hgInj : Function.Injective g :=
        affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
      have hmap := (K.affineIndependent s hs).map' g hgInj
      convert hmap using 1
      funext v
      simpa only [Function.comp_apply] using
        hfg (subset_convexHull ℝ _ ⟨v, v.2, rfl⟩)
  face_inter := by
    intro s hs t ht
    have hcarrier (u : Finset K.Vertex) (hu : u ∈ K.simplexes) :
        convexHull ℝ ((f ∘ K.position) '' (u : Set K.Vertex)) =
          f '' K.cellCarrier u := by
      rw [Set.image_comp]
      exact IsAffineOn.image_convexHull (haffine u hu)
    rw [hcarrier s hs, hcarrier t ht]
    rw [← hinj.image_inter (K.cellCarrier_subset_support hs)
      (K.cellCarrier_subset_support ht)]
    have hsource : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [hsource]
    by_cases hne : (s ∩ t).Nonempty
    · exact (hcarrier (s ∩ t) (K.down_closed s hs _ Finset.inter_subset_left hne)).symm
    · have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, PlaneComplex.cellCarrier]

theorem mapComplexOn_cellCarrier (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (K.mapComplexOn f hvertex hinj haffine).cellCarrier s =
      f '' K.cellCarrier s := by
  change convexHull ℝ ((f ∘ K.position) '' (s : Set K.Vertex)) = _
  rw [Set.image_comp]
  exact IsAffineOn.image_convexHull (haffine s hs)

theorem mapComplexOn_support (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplexOn f hvertex hinj haffine).support = f '' K.support := by
  rw [PlaneComplex.support, PlaneComplex.support]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rw [K.mapComplexOn_cellCarrier f hvertex hinj haffine hs] at hxs
    obtain ⟨y, hys, rfl⟩ := hxs
    exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
    exact ⟨s, hs, by
      rw [K.mapComplexOn_cellCarrier f hvertex hinj haffine hs]
      exact ⟨y, hys, rfl⟩⟩

theorem IsPure2.mapComplexOn (hpure : K.IsPure2) (f : Plane → Plane)
    (hvertex : ∀ v : K.Vertex, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplexOn f hvertex hinj haffine).IsPure2 := by
  intro s hs
  exact hpure s hs

/-- Map every face of a finite plane complex through a facewise-affine embedding. -/
noncomputable def mapComplex (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) : PlaneComplex where
  Vertex := K.Vertex
  position := f ∘ K.position
  position_injective := by
    intro v w hvw
    exact K.position_injective (hinj hvw)
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    by_cases hcard : s.card ≤ 2
    · let A : Finset Plane := s.image (f ∘ K.position)
      have hAcard : A.card ≤ 2 := (Finset.card_image_le.trans hcard)
      have hAI := affineIndependent_finset_of_card_le_two A hAcard
      let e : s ↪ A :=
        { toFun := fun v => ⟨f (K.position v), Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
          inj' := by
            intro v w hvw
            apply Subtype.ext
            apply K.position_injective
            apply hinj
            exact congrArg Subtype.val hvw }
      exact hAI.comp_embedding e
    · have hcard3 : s.card = 3 := by
        have := K.card_le_three s hs
        omega
      obtain ⟨g, hfg⟩ := haffine s hs
      have hinterior : (interior (K.cellCarrier s)).Nonempty := by
        rw [PlaneComplex.cellCarrier]
        have hrange : Set.range (fun v : s => K.position v) =
            K.position '' (s : Set K.Vertex) := by
          ext x
          simp
        rw [← hrange]
        apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
        exact ((K.affineIndependent s hs).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
          (by simp [hcard3, Plane])
      have hgInjOn : Set.InjOn g (K.cellCarrier s) := by
        intro x hx y hy hxy
        apply hinj
        rw [hfg hx, hfg hy]
        exact hxy
      have hgInj : Function.Injective g :=
        affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
      have hmap := (K.affineIndependent s hs).map' g hgInj
      convert hmap using 1
      funext v
      simpa only [Function.comp_apply] using
        hfg (subset_convexHull ℝ _ ⟨v, v.2, rfl⟩)
  face_inter := by
    intro s hs t ht
    have hcarrier (u : Finset K.Vertex) (hu : u ∈ K.simplexes) :
        convexHull ℝ ((f ∘ K.position) '' (u : Set K.Vertex)) =
          f '' K.cellCarrier u := by
      rw [Set.image_comp]
      exact IsAffineOn.image_convexHull (haffine u hu)
    rw [hcarrier s hs, hcarrier t ht]
    rw [← hinj.injOn.image_inter (K.cellCarrier_subset_support hs)
      (K.cellCarrier_subset_support ht)]
    have hsource : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [hsource]
    by_cases hne : (s ∩ t).Nonempty
    · exact (hcarrier (s ∩ t) (K.down_closed s hs _ Finset.inter_subset_left hne)).symm
    · have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, PlaneComplex.cellCarrier]

theorem mapComplex_cellCarrier (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (K.mapComplex f hinj haffine).cellCarrier s = f '' K.cellCarrier s := by
  change convexHull ℝ ((f ∘ K.position) '' (s : Set K.Vertex)) = _
  rw [Set.image_comp]
  exact IsAffineOn.image_convexHull (haffine s hs)

theorem mapComplex_support (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplex f hinj haffine).support = f '' K.support := by
  rw [PlaneComplex.support, PlaneComplex.support]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rw [K.mapComplex_cellCarrier f hinj haffine hs] at hxs
    obtain ⟨y, hys, rfl⟩ := hxs
    exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
    exact ⟨s, hs, by
      rw [K.mapComplex_cellCarrier f hinj haffine hs]
      exact ⟨y, hys, rfl⟩⟩

theorem IsPure2.mapComplex (hpure : K.IsPure2) (f : Plane → Plane)
    (hinj : Function.Injective f)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapComplex f hinj haffine).IsPure2 := by
  intro s hs
  exact hpure s hs

/-- On every subdivision of the image complex, the inverse homeomorphism is affine facewise.
The proof enlarges each image face to a 2-face, where its affine witness is globally invertible. -/
theorem inverse_affineOn_of_subdivides_mapComplex
    (hpure : K.IsPure2) (h : Plane ≃ₜ Plane)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn h (K.cellCarrier s))
    {R : PlaneComplex}
    (hR : R.Subdivides (K.mapComplex h h.injective haffine)) :
    ∀ s ∈ R.simplexes, IsAffineOn h.symm (R.cellCarrier s) := by
  intro s hs
  obtain ⟨u, hu, hsu⟩ := hR.2 s hs
  obtain ⟨t, ht, hut, htcard⟩ := hpure u hu
  have htcell : t ∈ K.simplexes := ht
  have hutCarrier :
      (K.mapComplex h h.injective haffine).cellCarrier u ⊆
        (K.mapComplex h h.injective haffine).cellCarrier t :=
    convexHull_mono (Set.image_mono hut)
  have hsTarget : R.cellCarrier s ⊆ h '' K.cellCarrier t := by
    exact hsu.trans (hutCarrier.trans_eq
      (K.mapComplex_cellCarrier h h.injective haffine htcell))
  obtain ⟨g, hgh⟩ := haffine t htcell
  have hinterior : (interior (K.cellCarrier t)).Nonempty := by
    rw [PlaneComplex.cellCarrier]
    have hrange : Set.range (fun v : t => K.position v) =
        K.position '' (t : Set K.Vertex) := by
      ext x
      simp
    rw [← hrange]
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact ((K.affineIndependent t htcell).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by simp [htcard, Plane])
  have hgInjOn : Set.InjOn g (K.cellCarrier t) := by
    intro x hx y hy hxy
    apply h.injective
    rw [hgh hx, hgh hy]
    exact hxy
  have hgInj : Function.Injective g :=
    affineMap_injective_of_injOn_of_interior_nonempty g hinterior hgInjOn
  have hgLinearInj : Function.Injective g.linear := g.linear_injective_iff.mpr hgInj
  have hgLinearSurj : Function.Surjective g.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hgLinearInj
  have hgBij : Function.Bijective g := g.linear_bijective_iff.mp
    ⟨hgLinearInj, hgLinearSurj⟩
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.ofBijective hgBij
  refine ⟨e.symm.toAffineMap, fun y hy => ?_⟩
  obtain ⟨x, hxt, hxy⟩ := hsTarget hy
  subst y
  change h.symm (h x) = e.symm (h x)
  rw [h.symm_apply_apply, hgh hxt]
  exact (e.symm_apply_apply x).symm

end PlaneComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/CommonSubdivision.lean ======

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ThinKiteMove.lean ======
section


/-!
# Transporting the elementary move to a thin kite

The fixed diamond used to prove the barycentric fan move is too large for the relative
Schoenflies induction.  This file transports it piecewise-affinely to a kite whose lower and
upper margins are an arbitrary positive `δ`.  The two halves of the outer kite form a
two-triangle mesh, so the transport is supplied by the canonical realization homeomorphism.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- Left, right, top, and bottom vertices of an axis-aligned kite. -/
def axisKitePosition (lo hi : ℝ) : Fin 4 → Plane :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 hi, planePoint 0 lo]

@[simp] theorem axisKitePosition_zero (lo hi : ℝ) :
    axisKitePosition lo hi 0 = planePoint (-1) 0 := rfl

@[simp] theorem axisKitePosition_one (lo hi : ℝ) :
    axisKitePosition lo hi 1 = planePoint 1 0 := rfl

@[simp] theorem axisKitePosition_two (lo hi : ℝ) :
    axisKitePosition lo hi 2 = planePoint 0 hi := rfl

@[simp] theorem axisKitePosition_three (lo hi : ℝ) :
    axisKitePosition lo hi 3 = planePoint 0 lo := rfl

/-- The `axisKiteTriangles` declaration. -/
def axisKiteTriangles : Finset (Finset (Fin 4)) :=
  {{0, 2, 3}, {1, 2, 3}}

/-- The `axisKitePatch` declaration. -/
def axisKitePatch (lo hi : ℝ) : Set Plane :=
  convexHull ℝ (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∪
    convexHull ℝ (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _))

private theorem affineIndependent_finset_of_range_kite {V : Type}
    (position : V → Plane) {t : Finset V} (p : Fin 3 → V)
    (hp : AffineIndependent ℝ (position ∘ p)) (hrange : Set.range p = (t : Set V)) :
    AffineIndependent ℝ fun v : t => position v := by
  classical
  let eFun : Fin 3 → t := fun i => ⟨p i, by
    change p i ∈ (t : Set V)
    rw [← hrange]
    exact Set.mem_range_self i⟩
  have heBijective : Function.Bijective eFun := by
    constructor
    · intro i j hij
      apply hp.injective
      exact congrArg (fun v : t => position v) hij
    · rintro ⟨v, hv⟩
      have : v ∈ Set.range p := by rwa [hrange]
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, rfl⟩
  let e : Fin 3 ≃ t := Equiv.ofBijective eFun heBijective
  apply (affineIndependent_equiv e).mp
  convert hp using 1
  funext i
  rfl

theorem axisKitePosition_injective {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi) :
    Function.Injective (axisKitePosition lo hi) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [axisKitePosition, planePoint] at hij ⊢
  all_goals linarith

theorem axisKite_affineIndependent {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    {t : Finset (Fin 4)} (ht : t ∈ axisKiteTriangles) :
    AffineIndependent ℝ fun v : t => axisKitePosition lo hi v := by
  simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · apply affineIndependent_finset_of_range_kite (axisKitePosition lo hi) ![0, 2, 3]
    · have h : AffineIndependent ℝ ![axisKitePosition lo hi 0,
          axisKitePosition lo hi 2, axisKitePosition lo hi 3] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [axisKitePosition_zero, axisKitePosition_two, axisKitePosition_three,
          planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp
  · apply affineIndependent_finset_of_range_kite (axisKitePosition lo hi) ![1, 2, 3]
    · have h : AffineIndependent ℝ ![axisKitePosition lo hi 1,
          axisKitePosition lo hi 2, axisKitePosition lo hi 3] := by
        apply affineIndependent_plane_triple_of_det_ne_zero
        simp only [axisKitePosition_one, axisKitePosition_two, axisKitePosition_three,
          planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]
        linarith
      convert h using 1; funext i; fin_cases i <;> rfl
    · ext v
      fin_cases v <;> simp

theorem axisKite_inter {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi) :
    convexHull ℝ (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _)) ∩
        convexHull ℝ (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _)) =
      convexHull ℝ (axisKitePosition lo hi ''
        ((({0, 2, 3} : Finset (Fin 4)) ∩ {1, 2, 3} : Finset (Fin 4)) : Set _)) := by
  apply convexHull_image_inter_of_affine_separation (axisKitePosition lo hi)
    (axisKitePosition_injective hlo hhi) {0, 2, 3} {1, 2, 3} (-diamondVerticalAffine)
  all_goals
    intro v hv
    fin_cases v <;> simp [axisKitePosition] at hv ⊢

/-- The `axisKiteMesh` declaration. -/
noncomputable def axisKiteMesh (lo hi : ℝ) (hlo : lo < 0) (hhi : 0 < hi) : TriangleMesh where
  Vertex := Fin 4
  position := axisKitePosition lo hi
  position_injective := axisKitePosition_injective hlo hhi
  triangles := axisKiteTriangles
  card_triangle := by
    intro t ht
    simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  affineIndependent_triangle := fun t ht => axisKite_affineIndependent hlo hhi ht
  triangle_inter := by
    intro s hs t ht
    simp only [axisKiteTriangles, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp
    · exact axisKite_inter hlo hhi
    · simpa [Set.inter_comm, Finset.inter_comm] using axisKite_inter hlo hhi
    · simp

theorem axisKiteMesh_support (lo hi : ℝ) (hlo : lo < 0) (hhi : 0 < hi) :
    (axisKiteMesh lo hi hlo hhi).toPlaneComplex.support = axisKitePatch lo hi := by
  rw [TriangleMesh.toPlaneComplex_support]
  simp only [axisKiteMesh]
  change (⋃ t ∈ axisKiteTriangles,
    convexHull ℝ (axisKitePosition lo hi '' (t : Set (Fin 4)))) = _
  ext p
  simp [axisKiteTriangles, axisKitePatch]

theorem axisKitePatch_negTwo_two : axisKitePatch (-2) 2 = diamondPatch := by
  unfold axisKitePatch diamondPatch diamondLeftRegion diamondRightRegion
  congr 1 <;> apply congrArg (convexHull ℝ) <;> ext p <;>
    simp [axisKitePosition] <;> tauto

/-- Vertical scale used to compress the fixed diamond to a kite with margins `δ`. -/
noncomputable def thinKiteScale (δ : ℝ) : ℝ := (1 + 2 * δ) / 4

/-- The global piecewise-affine transport.  Writing the two affine pieces with `|x|` makes
continuity across the vertical diagonal immediate. -/
noncomputable def thinKiteMap (δ : ℝ) (p : Plane) : Plane :=
  planePoint (p 0) (thinKiteScale δ * p 1 + (1 - |p 0|) / 2)

/-- The `thinKiteInv` declaration. -/
noncomputable def thinKiteInv (δ : ℝ) (p : Plane) : Plane :=
  planePoint (p 0) ((p 1 - (1 - |p 0|) / 2) / thinKiteScale δ)

theorem thinKiteScale_pos {δ : ℝ} (hδ : 0 < δ) : 0 < thinKiteScale δ := by
  unfold thinKiteScale
  positivity

/-- The `thinKiteGlobalHomeomorph` declaration. -/
noncomputable def thinKiteGlobalHomeomorph (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane := by
  have hs : thinKiteScale δ ≠ 0 := (thinKiteScale_pos hδ).ne'
  have hleft : Function.LeftInverse (thinKiteInv δ) (thinKiteMap δ) := by
    intro p
    ext i
    fin_cases i
    · simp [thinKiteMap, thinKiteInv]
    · simp [thinKiteMap, thinKiteInv]
      field_simp [hs]
  have hright : Function.RightInverse (thinKiteInv δ) (thinKiteMap δ) := by
    intro p
    ext i
    fin_cases i
    · simp [thinKiteMap, thinKiteInv]
    · simp [thinKiteMap, thinKiteInv]
      field_simp [hs]
      ring
  exact
    { toEquiv := Equiv.mk (thinKiteMap δ) (thinKiteInv δ) hleft hright
      continuous_toFun := by
        unfold thinKiteMap thinKiteScale planePoint
        fun_prop
      continuous_invFun := by
        unfold thinKiteInv thinKiteScale planePoint
        fun_prop }

/-- The thin kite is the image of the fixed diamond under the explicit transport. -/
noncomputable def thinKitePatch (δ : ℝ) : Set Plane := thinKiteMap δ '' diamondPatch

/-- Every point of the thin kite lies in the tangent cone at its left base vertex. -/
theorem thinKitePatch_subset_leftCone {δ : ℝ} (hδ : 0 ≤ δ) {p : Plane}
    (hp : p ∈ thinKitePatch δ) :
    0 ≤ p 0 + 1 ∧ -δ * (p 0 + 1) ≤ p 1 ∧ p 1 ≤ (1 + δ) * (p 0 + 1) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  have hs : thinKiteScale δ = (1 + 2 * δ) / 4 := rfl
  constructor
  · simp only [thinKiteMap, planePoint_apply_zero]
    linarith
  · constructor
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith

/-- Every point of the thin kite lies in the tangent cone at its right base vertex. -/
theorem thinKitePatch_subset_rightCone {δ : ℝ} (hδ : 0 ≤ δ) {p : Plane}
    (hp : p ∈ thinKitePatch δ) :
    0 ≤ 1 - p 0 ∧ -δ * (1 - p 0) ≤ p 1 ∧ p 1 ≤ (1 + δ) * (1 - p 0) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  have hs : thinKiteScale δ = (1 + 2 * δ) / 4 := rfl
  constructor
  · simp only [thinKiteMap, planePoint_apply_zero]
    linarith
  · constructor
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith
    · simp only [thinKiteMap, planePoint_apply_zero, planePoint_apply_one]
      rw [hs]
      by_cases hx : q 0 ≤ 0
      · rw [abs_of_nonpos hx]
        nlinarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        rw [abs_of_nonneg hx']
        nlinarith

/-- The triangle onto which the thin kite collapses when `δ = 0`. -/
def kiteTrianglePosition : Fin 3 → Plane :=
  ![planePoint (-1) 0, planePoint 1 0, planePoint 0 1]

theorem kiteTrianglePosition_affineIndependent :
    AffineIndependent ℝ kiteTrianglePosition := by
  apply affineIndependent_plane_triple_of_det_ne_zero
  norm_num [kiteTrianglePosition, planePoint_apply_zero, planePoint_apply_one, PiLp.sub_apply]

/-- A ray from the left base vertex whose coordinate direction lies in the original triangle
cone enters the triangle immediately. -/
theorem exists_leftBase_openSegment_mem_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint (-1) 0) (hx : 0 < q 0 + 1)
    (hy0 : 0 ≤ q 1) (hyx : q 1 ≤ q 0 + 1) :
    ∃ p ∈ segment ℝ (planePoint (-1) 0) q \ {planePoint (-1) 0},
      p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  let dx := q 0 + 1
  let dy := q 1
  let t : ℝ := 1 / (1 + dx + dy)
  have hden : 0 < 1 + dx + dy := by dsimp [dx, dy]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hden]
    dsimp [dx, dy]
    linarith
  let p := AffineMap.lineMap (planePoint (-1) 0) q t
  have hpSegment : p ∈ segment ℝ (planePoint (-1) 0) q := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.le, ht1.le⟩, rfl⟩
  have hpNe : p ≠ planePoint (-1) 0 := by
    intro hp
    have hinj := AffineMap.lineMap_injective ℝ hq.symm
    apply ht.ne'
    apply hinj
    dsimp [p] at hp
    simpa using hp
  let w : Fin 3 → ℝ :=
    ![1 - t * (dx + dy) / 2, t * (dx - dy) / 2, t * dy]
  have hpTriangle : p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition p w
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sub_nonneg, w,
                        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
      · have htd : t * (dx + dy) < 1 := by
          dsimp [t]
          field_simp
          nlinarith
        linarith
      · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hyx)]
      · exact mul_nonneg ht.le hy0
    · simp [w]
      ring
    · ext i
      fin_cases i <;>
        simp [w, p, kiteTrianglePosition, AffineMap.lineMap_apply_module,
          planePoint, dx, dy]
      all_goals ring
  exact ⟨p, ⟨hpSegment, by simpa using hpNe⟩, hpTriangle⟩

/-- A ray from the right base vertex whose direction lies in the original triangle cone enters
the triangle immediately. -/
theorem exists_rightBase_openSegment_mem_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint 1 0) (hx : 0 < 1 - q 0)
    (hy0 : 0 ≤ q 1) (hyx : q 1 ≤ 1 - q 0) :
    ∃ p ∈ segment ℝ (planePoint 1 0) q \ {planePoint 1 0},
      p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  let dx := 1 - q 0
  let dy := q 1
  let t : ℝ := 1 / (1 + dx + dy)
  have hden : 0 < 1 + dx + dy := by dsimp [dx, dy]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hden]
    dsimp [dx, dy]
    linarith
  let p := AffineMap.lineMap (planePoint 1 0) q t
  have hpSegment : p ∈ segment ℝ (planePoint 1 0) q := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.le, ht1.le⟩, rfl⟩
  have hpNe : p ≠ planePoint 1 0 := by
    intro hp
    have hinj := AffineMap.lineMap_injective ℝ hq.symm
    apply ht.ne'
    apply hinj
    dsimp [p] at hp
    simpa using hp
  let w : Fin 3 → ℝ :=
    ![t * (dx - dy) / 2, 1 - t * (dx + dy) / 2, t * dy]
  have hpTriangle : p ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
    apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition p w
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, w, Fin.mk_one,
                        Matrix.cons_val_one, sub_nonneg, Fin.reduceFinMk, Matrix.cons_val]
      · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hyx)]
      · have htd : t * (dx + dy) < 1 := by
          dsimp [t]
          field_simp
          nlinarith
        linarith
      · exact mul_nonneg ht.le hy0
    · simp [w]
      ring
    · ext i
      fin_cases i <;>
        simp [w, p, kiteTrianglePosition, AffineMap.lineMap_apply_module,
          planePoint, dx, dy]
      all_goals ring
  exact ⟨p, ⟨hpSegment, by simpa using hpNe⟩, hpTriangle⟩

/-- If a segment leaves the left base vertex without entering the triangle, its direction is
strictly outside the triangle tangent cone. -/
theorem leftBase_direction_outside_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint (-1) 0)
    (havoid : segment ℝ (planePoint (-1) 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0}) :
    q 0 + 1 ≤ 0 ∨
      (0 < q 0 + 1 ∧ (q 1 < 0 ∨ q 0 + 1 < q 1)) := by
  by_cases hx : q 0 + 1 ≤ 0
  · exact Or.inl hx
  right
  have hxpos : 0 < q 0 + 1 := lt_of_not_ge hx
  refine ⟨hxpos, ?_⟩
  by_contra hdir
  push Not at hdir
  obtain ⟨p, hpSegment, hpTriangle⟩ :=
    exists_leftBase_openSegment_mem_kiteTriangle hq hxpos hdir.1 hdir.2
  have hpLeft := havoid ⟨hpSegment.1, hpTriangle⟩
  exact hpSegment.2 (by simpa using hpLeft)

theorem rightBase_direction_outside_kiteTriangle {q : Plane}
    (hq : q ≠ planePoint 1 0)
    (havoid : segment ℝ (planePoint 1 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0}) :
    1 - q 0 ≤ 0 ∨
      (0 < 1 - q 0 ∧ (q 1 < 0 ∨ 1 - q 0 < q 1)) := by
  by_cases hx : 1 - q 0 ≤ 0
  · exact Or.inl hx
  right
  have hxpos : 0 < 1 - q 0 := lt_of_not_ge hx
  refine ⟨hxpos, ?_⟩
  by_contra hdir
  push Not at hdir
  obtain ⟨p, hpSegment, hpTriangle⟩ :=
    exists_rightBase_openSegment_mem_kiteTriangle hq hxpos hdir.1 hdir.2
  have hpRight := havoid ⟨hpSegment.1, hpTriangle⟩
  exact hpSegment.2 (by simpa using hpRight)

/-- A segment leaving the left base vertex outside the triangle misses every sufficiently thin
kite except at that vertex. -/
theorem exists_thinKitePatch_inter_leftSegment_eq_singleton {q : Plane}
    (hq : q ≠ planePoint (-1) 0)
    (havoid : segment ℝ (planePoint (-1) 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ (planePoint (-1) 0) q = {planePoint (-1) 0} := by
  rcases leftBase_direction_outside_kiteTriangle hq havoid with hx | ⟨hx, hy | hy⟩
  · refine ⟨1, by norm_num, fun δ hδ _ => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hdx0 : q 0 + 1 = 0 := by
        rw [hcoord0] at hcone
        nlinarith
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hdx0, mul_zero] at hcone
      rw [hcoord1] at hcone
      have hdy0 : q 1 = 0 := by nlinarith
      exfalso
      apply hq
      apply plane_ext
      · simp only [planePoint_apply_zero]
        linarith
      · simpa [planePoint] using hdy0
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := -q 1 / (q 0 + 1)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (neg_pos.mpr hy) hx
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : δ * (q 0 + 1) < -q 1 := by
        dsimp [ε] at hδε
        exact (lt_div_iff₀ hx).mp hδε
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := q 1 / (q 0 + 1) - 1
    have hε : 0 < ε := by
      dsimp [ε]
      rw [sub_pos, one_lt_div hx]
      exact hy
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpLeft : p = planePoint (-1) 0
      · simp [hpLeft]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpLeft
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_leftCone hδ.le hpPatch
      have hcoord0 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 0 + 1 = t * (q 0 + 1) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint (-1) 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : (1 + δ) * (q 0 + 1) < q 1 := by
        dsimp [ε] at hδε
        rw [lt_sub_iff_add_lt] at hδε
        have := (lt_div_iff₀ hx).mp hδε
        nlinarith
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint (-1) 0, Or.inl <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩

/-- A segment leaving the right base vertex outside the triangle misses every sufficiently thin
kite except at that vertex. -/
theorem exists_thinKitePatch_inter_rightSegment_eq_singleton {q : Plane}
    (hq : q ≠ planePoint 1 0)
    (havoid : segment ℝ (planePoint 1 0) q ∩
      convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ (planePoint 1 0) q = {planePoint 1 0} := by
  rcases rightBase_direction_outside_kiteTriangle hq havoid with hx | ⟨hx, hy | hy⟩
  · refine ⟨1, by norm_num, fun δ hδ _ => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hdx0 : 1 - q 0 = 0 := by
        rw [hcoord0] at hcone
        nlinarith
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hdx0, mul_zero] at hcone
      rw [hcoord1] at hcone
      have hdy0 : q 1 = 0 := by nlinarith
      exfalso
      apply hq
      apply plane_ext
      · simp only [planePoint_apply_zero]
        linarith
      · simpa [planePoint] using hdy0
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := -q 1 / (1 - q 0)
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos (neg_pos.mpr hy) hx
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : δ * (1 - q 0) < -q 1 := by
        dsimp [ε] at hδε
        exact (lt_div_iff₀ hx).mp hδε
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩
  · let ε := q 1 / (1 - q 0) - 1
    have hε : 0 < ε := by
      dsimp [ε]
      rw [sub_pos, one_lt_div hx]
      exact hy
    refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
    apply Set.Subset.antisymm
    · rintro p ⟨hpPatch, hpSegment⟩
      by_cases hpRight : p = planePoint 1 0
      · simp [hpRight]
      rw [segment_eq_image_lineMap] at hpSegment
      obtain ⟨t, ht, rfl⟩ := hpSegment
      have htne : t ≠ 0 := by
        intro ht0
        apply hpRight
        rw [ht0, AffineMap.lineMap_apply_zero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hcone := thinKitePatch_subset_rightCone hδ.le hpPatch
      have hcoord0 :
          1 - (AffineMap.lineMap (planePoint 1 0) q t) 0 = t * (1 - q 0) := by
        simp [AffineMap.lineMap_apply_module, planePoint]
        ring
      have hcoord1 :
          (AffineMap.lineMap (planePoint 1 0) q t) 1 = t * q 1 := by
        simp [AffineMap.lineMap_apply_module, planePoint]
      rw [hcoord0, hcoord1] at hcone
      have hmargin : (1 + δ) * (1 - q 0) < q 1 := by
        dsimp [ε] at hδε
        rw [lt_sub_iff_add_lt] at hδε
        have := (lt_div_iff₀ hx).mp hδε
        nlinarith
      exfalso
      nlinarith
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨?_, left_mem_segment ℝ _ _⟩
      exact ⟨planePoint 1 0, Or.inr <|
        subset_convexHull ℝ _ ⟨2, rfl⟩, by
          simp [thinKiteMap, planePoint]⟩

theorem thinKiteMap_zero_mem_triangle {q : Plane} (hq : q ∈ diamondPatch) :
    thinKiteMap 0 q ∈ convexHull ℝ (Set.range kiteTrianglePosition) := by
  rw [diamondPatch_eq_inDiamond] at hq
  rcases hq with ⟨hUR, hUL, hLR, hLL⟩
  rw [diamondSlackUR_eq] at hUR
  rw [diamondSlackUL_eq] at hUL
  rw [diamondSlackLR_eq] at hLR
  rw [diamondSlackLL_eq] at hLL
  let r := thinKiteMap 0 q
  let w : Fin 3 → ℝ := ![(1 - r 1 - r 0) / 2, (1 - r 1 + r 0) / 2, r 1]
  apply mem_convexHull_range_fin3_of_weights kiteTrianglePosition r w
  · intro i
    fin_cases i <;> simp [w]
    all_goals
      by_cases hx : q 0 ≤ 0
      · simp [r, thinKiteMap, thinKiteScale, planePoint, abs_of_nonpos hx]
        linarith
      · have hx' : 0 ≤ q 0 := le_of_not_ge hx
        simp [r, thinKiteMap, thinKiteScale, planePoint, abs_of_nonneg hx']
        linarith
  · simp [w]
    ring
  · ext i
    fin_cases i <;> simp [w, r, kiteTrianglePosition, thinKiteMap, planePoint]
    all_goals ring

/-- Every open neighborhood of the limiting triangle contains all sufficiently thin normalized
kites. -/
theorem exists_thinKitePatch_subset_open_normalized (U : Set Plane) (hU : IsOpen U)
    (htriangle : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → thinKitePatch δ ⊆ U := by
  have hcompact : IsCompact diamondPatch := by
    rw [← diamondFanMesh_support 0 (by norm_num) (by norm_num)]
    exact (diamondFanMesh 0 (by norm_num) (by norm_num)).toPlaneComplex.isCompact_support
  have hcontinuous : Continuous fun z : ℝ × Plane => thinKiteMap z.1 z.2 := by
    unfold thinKiteMap thinKiteScale planePoint
    fun_prop
  have heventually : ∀ᶠ δ in nhds (0 : ℝ), ∀ q ∈ diamondPatch, thinKiteMap δ q ∈ U := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro q hq
    apply hcontinuous.continuousAt.eventually
    exact hU.mem_nhds (htriangle (thinKiteMap_zero_mem_triangle hq))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp heventually
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [δ]
    rw [abs_of_nonneg (by positivity)]
    linarith
  refine ⟨δ, hδ, fun η _ hη p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hp
  have hηball : η ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos]
    · dsimp [δ] at hη
      linarith
    · assumption
  exact hball hηball q hq

/-- A finite-mesh edge which meets the limiting triangle in at most one base endpoint is
avoided by every sufficiently thin kite, apart from that endpoint. -/
theorem exists_thinKitePatch_inter_segment_subset_baseEndpoints {a b : Plane}
    (hab : a ≠ b)
    (hinter : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
      {planePoint (-1) 0, planePoint 1 0})
    (hleftEndpoint : planePoint (-1) 0 ∈ segment ℝ a b →
      a = planePoint (-1) 0 ∨ b = planePoint (-1) 0)
    (hrightEndpoint : planePoint 1 0 ∈ segment ℝ a b →
      a = planePoint 1 0 ∨ b = planePoint 1 0)
    (hnotBoth : ¬(planePoint (-1) 0 ∈ segment ℝ a b ∧
      planePoint 1 0 ∈ segment ℝ a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      thinKitePatch δ ∩ segment ℝ a b ⊆
        {planePoint (-1) 0, planePoint 1 0} := by
  by_cases hleft : planePoint (-1) 0 ∈ segment ℝ a b
  · have hright : planePoint 1 0 ∉ segment ℝ a b :=
      fun h => hnotBoth ⟨hleft, h⟩
    have havoid : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
        {planePoint (-1) 0} := by
      intro p hp
      have hpSegment := hp.1
      rcases hinter hp with hp | hp
      · simpa using hp
      · exact False.elim (hright (hp ▸ hpSegment))
    rcases hleftEndpoint hleft with ha | hb
    · subst a
      obtain ⟨ε, hε, hεavoid⟩ :=
        exists_thinKitePatch_inter_leftSegment_eq_singleton hab.symm havoid
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [hεavoid δ hδ hδε]
      simp
    · subst b
      have havoid' : segment ℝ (planePoint (-1) 0) a ∩
          convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint (-1) 0} := by
        rwa [segment_symm ℝ (planePoint (-1) 0) a]
      obtain ⟨ε, hε, hεavoid⟩ :=
        exists_thinKitePatch_inter_leftSegment_eq_singleton hab havoid'
      refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
      rw [segment_symm ℝ a (planePoint (-1) 0), hεavoid δ hδ hδε]
      simp
  · by_cases hright : planePoint 1 0 ∈ segment ℝ a b
    · have havoid : segment ℝ a b ∩
          convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0} := by
        intro p hp
        have hpSegment := hp.1
        rcases hinter hp with hp | hp
        · exact False.elim (hleft (hp ▸ hpSegment))
        · simpa using hp
      rcases hrightEndpoint hright with ha | hb
      · subst a
        obtain ⟨ε, hε, hεavoid⟩ :=
          exists_thinKitePatch_inter_rightSegment_eq_singleton hab.symm havoid
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        rw [hεavoid δ hδ hδε]
        simp
      · subst b
        have havoid' : segment ℝ (planePoint 1 0) a ∩
            convexHull ℝ (Set.range kiteTrianglePosition) ⊆ {planePoint 1 0} := by
          rwa [segment_symm ℝ (planePoint 1 0) a]
        obtain ⟨ε, hε, hεavoid⟩ :=
          exists_thinKitePatch_inter_rightSegment_eq_singleton hab havoid'
        refine ⟨ε, hε, fun δ hδ hδε => ?_⟩
        rw [segment_symm ℝ a (planePoint 1 0), hεavoid δ hδ hδε]
        simp
    · have hdisjoint : Disjoint (segment ℝ a b)
          (convexHull ℝ (Set.range kiteTrianglePosition)) := by
        rw [Set.disjoint_left]
        intro p hpSegment hpTriangle
        rcases hinter ⟨hpSegment, hpTriangle⟩ with hp | hp
        · exact hleft (hp ▸ hpSegment)
        · exact hright (hp ▸ hpSegment)
      have hclosed : IsClosed (segment ℝ a b) := by
        rw [← convexHull_pair]
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed
      obtain ⟨ε, hε, hpatch⟩ := exists_thinKitePatch_subset_open_normalized
        (segment ℝ a b)ᶜ
        hclosed.isOpen_compl (by
          intro p hpTriangle hpSegment
          exact Set.disjoint_left.mp hdisjoint hpSegment hpTriangle)
      refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
      have hpCompl : p ∈ (segment ℝ a b)ᶜ := by
        exact hpatch δ hδ hδε hp.1
      exact False.elim (hpCompl hp.2)

/-- The `diamondOuterToThinKite` declaration. -/
noncomputable def diamondOuterToThinKite (δ : ℝ) (hδ : 0 < δ) :
    diamondPatch ≃ₜ thinKitePatch δ := by
  exact (thinKiteGlobalHomeomorph δ hδ).image diamondPatch

/-- The `thinKiteSource` declaration. -/
noncomputable def thinKiteSource (δ : ℝ) : ℝ := -2 / (1 + 2 * δ)

/-- The `thinKiteTarget` declaration. -/
noncomputable def thinKiteTarget (δ : ℝ) : ℝ := 2 / (1 + 2 * δ)

theorem thinKiteSource_lower {δ : ℝ} (hδ : 0 < δ) : -2 < thinKiteSource δ := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteSource, lt_div_iff₀ hd]
  nlinarith

theorem thinKiteSource_upper {δ : ℝ} (hδ : 0 < δ) : thinKiteSource δ < 2 := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteSource, div_lt_iff₀ hd]
  nlinarith

theorem thinKiteTarget_lower {δ : ℝ} (hδ : 0 < δ) : -2 < thinKiteTarget δ := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteTarget, lt_div_iff₀ hd]
  nlinarith

theorem thinKiteTarget_upper {δ : ℝ} (hδ : 0 < δ) : thinKiteTarget δ < 2 := by
  have hd : 0 < 1 + 2 * δ := by positivity
  rw [thinKiteTarget, div_lt_iff₀ hd]
  nlinarith

private noncomputable def diamondFanSpokeWeights (i : Fin 5) (c : ℝ) : Fin 5 → ℝ :=
  fun v => if v = i then 1 - c else if v = 4 then c else 0

private noncomputable def diamondFanLeftSpokeRealization (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    GeometricRealization (Fin 5) (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := by
  let x := diamondFanSpokeWeights 0 c
  refine ⟨x, ?_, {0, 4, 2}, ?_, ?_⟩
  · constructor
    · intro v
      fin_cases v <;> simp [x, diamondFanSpokeWeights] <;> linarith [hc.1, hc.2]
    · simp [x, diamondFanSpokeWeights, Fin.sum_univ_succ]
  · simp [PlaneComplex.cells, TriangleMesh.toPlaneComplex, TriangleMesh.faces,
      diamondFanMesh, diamondFanTriangles]
  · intro v hv
    fin_cases v <;> simp [x, diamondFanSpokeWeights] at hv ⊢

private theorem diamondFanLeftSpokeRealization_baryEval (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval
        (diamondFanLeftSpokeRealization a ha0 ha1 c hc).1 =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c := by
  change (∑ v : Fin 5, diamondFanSpokeWeights 0 c v • diamondFanPosition a v) = _
  ext i
  fin_cases i <;>
    simp [diamondFanSpokeWeights, diamondFanPosition, AffineMap.lineMap_apply_module,
      Fin.sum_univ_succ, planePoint]

private noncomputable def diamondFanLeftSpokePoint (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
    (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    (diamondFanLeftSpokeRealization a ha0 ha1 c hc)

private theorem diamondFanLeftSpokePoint_val (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanLeftSpokePoint a ha0 ha1 c hc : Plane) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c :=
  diamondFanLeftSpokeRealization_baryEval a ha0 ha1 c hc

private theorem diamondFanAmbientHomeomorph_leftSpoke (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 b) c := by
  have hmem : AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c ∈
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support := by
    rw [← diamondFanLeftSpokePoint_val a ha0 ha1 c hc]
    exact (diamondFanLeftSpokePoint a ha0 ha1 c hc).property
  erw [diamondFanAmbientHomeomorph, TriangleMesh.ambientRepositionHomeomorph,
    extendHomeomorphByIdentity_apply_mem _ _ _ hmem]
  change (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
    ⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c, hmem⟩ : Plane) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 b) c
  rw [diamondFanPatchHomeomorph_apply_val]
  have hz :
      (⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 a) c, hmem⟩ :
        (diamondFanMesh a ha0 ha1).toPlaneComplex.support) =
        diamondFanLeftSpokePoint a ha0 ha1 c hc := by
    apply Subtype.ext
    exact (diamondFanLeftSpokePoint_val a ha0 ha1 c hc).symm
  rw [hz]
  exact ((diamondFanMesh a ha0 ha1).coe_repositionHomeomorph_apply_realization
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanLeftSpokeRealization a ha0 ha1 c hc)).trans
      (diamondFanLeftSpokeRealization_baryEval b hb0 hb1 c hc)

private noncomputable def diamondFanRightSpokeRealization (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    GeometricRealization (Fin 5) (diamondFanMesh a ha0 ha1).toPlaneComplex.cells := by
  let x := diamondFanSpokeWeights 1 c
  refine ⟨x, ?_, {1, 2, 4}, ?_, ?_⟩
  · constructor
    · intro v
      fin_cases v <;> simp [x, diamondFanSpokeWeights] <;> linarith [hc.1, hc.2]
    · simp [x, diamondFanSpokeWeights, Fin.sum_univ_succ]
  · simp [PlaneComplex.cells, TriangleMesh.toPlaneComplex, TriangleMesh.faces,
      diamondFanMesh, diamondFanTriangles]
  · intro v hv
    fin_cases v <;> simp [x, diamondFanSpokeWeights] at hv ⊢

private theorem diamondFanRightSpokeRealization_baryEval (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.baryEval
        (diamondFanRightSpokeRealization a ha0 ha1 c hc).1 =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c := by
  change (∑ v : Fin 5, diamondFanSpokeWeights 1 c v • diamondFanPosition a v) = _
  ext i
  fin_cases i <;>
    simp [diamondFanSpokeWeights, diamondFanPosition, AffineMap.lineMap_apply_module,
      Fin.sum_univ_succ, planePoint]

private noncomputable def diamondFanRightSpokePoint (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanMesh a ha0 ha1).toPlaneComplex.support :=
  (diamondFanMesh a ha0 ha1).toPlaneComplex.realizationHomeomorph
    (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    (diamondFanRightSpokeRealization a ha0 ha1 c hc)

private theorem diamondFanRightSpokePoint_val (a : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (diamondFanRightSpokePoint a ha0 ha1 c hc : Plane) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c :=
  diamondFanRightSpokeRealization_baryEval a ha0 ha1 c hc

private theorem diamondFanAmbientHomeomorph_rightSpoke (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 b) c := by
  have hmem : AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c ∈
      (diamondFanMesh a ha0 ha1).toPlaneComplex.support := by
    rw [← diamondFanRightSpokePoint_val a ha0 ha1 c hc]
    exact (diamondFanRightSpokePoint a ha0 ha1 c hc).property
  erw [diamondFanAmbientHomeomorph, TriangleMesh.ambientRepositionHomeomorph,
    extendHomeomorphByIdentity_apply_mem _ _ _ hmem]
  change (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1
    ⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c, hmem⟩ : Plane) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 b) c
  rw [diamondFanPatchHomeomorph_apply_val]
  have hz :
      (⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 a) c, hmem⟩ :
        (diamondFanMesh a ha0 ha1).toPlaneComplex.support) =
        diamondFanRightSpokePoint a ha0 ha1 c hc := by
    apply Subtype.ext
    exact (diamondFanRightSpokePoint_val a ha0 ha1 c hc).symm
  rw [hz]
  exact ((diamondFanMesh a ha0 ha1).coe_repositionHomeomorph_apply_realization
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanRightSpokeRealization a ha0 ha1 c hc)).trans
      (diamondFanRightSpokeRealization_baryEval b hb0 hb1 c hc)

@[simp] theorem thinKiteMap_source (δ : ℝ) (hδ : 0 < δ) :
    thinKiteMap δ (planePoint 0 (thinKiteSource δ)) = planePoint 0 0 := by
  ext i
  fin_cases i
  · simp [thinKiteMap]
  · simp only [thinKiteMap, thinKiteSource, Fin.isValue, planePoint_apply_zero, thinKiteScale,
      planePoint_apply_one, abs_zero, sub_zero, one_div, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

@[simp] theorem thinKiteMap_target (δ : ℝ) (hδ : 0 < δ) :
    thinKiteMap δ (planePoint 0 (thinKiteTarget δ)) = planePoint 0 1 := by
  ext i
  fin_cases i
  · simp [thinKiteMap]
  · simp only [thinKiteMap, thinKiteTarget, Fin.isValue, planePoint_apply_zero, thinKiteScale,
      planePoint_apply_one, abs_zero, sub_zero, one_div, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

theorem isClosed_thinKitePatch (δ : ℝ) : IsClosed (thinKitePatch δ) := by
  rw [thinKitePatch]
  have hcompact : IsCompact diamondPatch := by
    rw [← diamondFanMesh_support 0 (by norm_num) (by norm_num)]
    exact (diamondFanMesh 0 (by norm_num) (by norm_num)).toPlaneComplex.isCompact_support
  exact (hcompact.image (by
    unfold thinKiteMap thinKiteScale planePoint
    fun_prop)).isClosed

/-- The `thinKiteAmbientHomeomorph` declaration. -/
noncomputable def thinKiteAmbientHomeomorph (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane :=
  (thinKiteGlobalHomeomorph δ hδ).symm.trans
    ((diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)).trans
        (thinKiteGlobalHomeomorph δ hδ))

private theorem thinKiteInv_leftSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteInv δ (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 (thinKiteSource δ)) c := by
  have habs : |c - 1| = 1 - c := by
    rw [abs_of_nonpos]
    · ring
    · linarith [hc.2]
  ext i
  fin_cases i
  · simp [thinKiteInv, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteInv, planePoint, AffineMap.lineMap_apply_module, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_neg,
      mul_one, neg_sub, mul_zero, add_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, habs, sub_sub_cancel, zero_sub, thinKiteScale,
      Fin.mk_one, thinKiteSource, zero_add]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteInv_rightSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteInv δ (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 (thinKiteSource δ)) c := by
  have habs : |1 - c| = 1 - c := abs_of_nonneg (by linarith [hc.2])
  ext i
  fin_cases i
  · simp [thinKiteInv, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteInv, planePoint, AffineMap.lineMap_apply_module, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      mul_zero, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, habs,
      sub_sub_cancel, zero_sub, thinKiteScale, Fin.mk_one, thinKiteSource, zero_add]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteMap_leftTargetSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteMap δ
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 (thinKiteTarget δ)) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 1) c := by
  have habs : |c - 1| = 1 - c := by
    rw [abs_of_nonpos]
    · ring
    · linarith [hc.2]
  ext i
  fin_cases i
  · simp [thinKiteMap, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteMap, planePoint, thinKiteTarget,
      AffineMap.lineMap_apply_module, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_neg, mul_one, neg_sub, mul_zero,
      add_zero, thinKiteScale, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_add, habs, sub_sub_cancel, Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

private theorem thinKiteMap_rightTargetSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteMap δ
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 (thinKiteTarget δ)) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 1) c := by
  have habs : |1 - c| = 1 - c := abs_of_nonneg (by linarith [hc.2])
  ext i
  fin_cases i
  · simp [thinKiteMap, AffineMap.lineMap_apply_module, planePoint]
  · simp only [thinKiteMap, planePoint, thinKiteTarget,
      AffineMap.lineMap_apply_module, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, mul_zero, add_zero, thinKiteScale,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, habs, sub_sub_cancel,
      Fin.mk_one]
    have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
    field_simp [hd]
    ring

theorem thinKiteAmbientHomeomorph_leftSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteAmbientHomeomorph δ hδ
        (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 1) c := by
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  change thinKiteMap δ
      (diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
        (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
        (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
        (thinKiteInv δ
          (AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c))) = _
  rw [thinKiteInv_leftSpoke δ hδ c hc,
    diamondFanAmbientHomeomorph_leftSpoke, thinKiteMap_leftTargetSpoke δ hδ c hc]
  exact hc

theorem thinKiteAmbientHomeomorph_rightSpoke (δ : ℝ) (hδ : 0 < δ)
    (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    thinKiteAmbientHomeomorph δ hδ
        (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c) =
      AffineMap.lineMap (planePoint 1 0) (planePoint 0 1) c := by
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  change thinKiteMap δ
      (diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
        (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
        (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
        (thinKiteInv δ
          (AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c))) = _
  rw [thinKiteInv_rightSpoke δ hδ c hc,
    diamondFanAmbientHomeomorph_rightSpoke, thinKiteMap_rightTargetSpoke δ hδ c hc]
  exact hc

theorem thinKiteAmbientHomeomorph_image_leftSpoke (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint (-1) 0) (planePoint 0 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 1) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨-, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (thinKiteAmbientHomeomorph_leftSpoke δ hδ c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨AffineMap.lineMap (planePoint (-1) 0) (planePoint 0 0) c,
      ⟨c, hc, rfl⟩, thinKiteAmbientHomeomorph_leftSpoke δ hδ c hc⟩

theorem thinKiteAmbientHomeomorph_image_rightSpoke (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint 1 0) (planePoint 0 0) =
      segment ℝ (planePoint 1 0) (planePoint 0 1) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨-, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, (thinKiteAmbientHomeomorph_rightSpoke δ hδ c hc).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨AffineMap.lineMap (planePoint 1 0) (planePoint 0 0) c,
      ⟨c, hc, rfl⟩, thinKiteAmbientHomeomorph_rightSpoke δ hδ c hc⟩

/-- The thin-kite homeomorphism is affine on every subsegment of its left base half. -/
theorem thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_leftSpoke
    (δ : ℝ) (hδ : 0 < δ) {a b : Plane}
    (ha : a ∈ segment ℝ (planePoint (-1) 0) (planePoint 0 0))
    (hb : b ∈ segment ℝ (planePoint (-1) 0) (planePoint 0 0)) :
    thinKiteAmbientHomeomorph δ hδ '' segment ℝ a b =
      segment ℝ (thinKiteAmbientHomeomorph δ hδ a)
        (thinKiteAmbientHomeomorph δ hδ b) := by
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  let L := planePoint (-1) 0
  let C := planePoint 0 0
  let A := planePoint 0 1
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      thinKiteAmbientHomeomorph δ hδ
          (AffineMap.lineMap (AffineMap.lineMap L C s)
            (AffineMap.lineMap L C r) t) =
        AffineMap.lineMap
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap L C s))
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap L C r)) t := by
    have hsr : (1 - t) * s + t * r ∈ Set.Icc (0 : ℝ) 1 := by
      have hmem := (convex_Icc (0 : ℝ) 1).segment_subset hs hr
        (lineMap_mem_segment ℝ s r ht)
      simpa [AffineMap.lineMap_apply_module] using hmem
    rw [show AffineMap.lineMap (AffineMap.lineMap L C s)
          (AffineMap.lineMap L C r) t =
        AffineMap.lineMap L C ((1 - t) * s + t * r) by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring]
    rw [thinKiteAmbientHomeomorph_leftSpoke δ hδ _ hsr,
      thinKiteAmbientHomeomorph_leftSpoke δ hδ s hs,
      thinKiteAmbientHomeomorph_leftSpoke δ hδ r hr]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module] ; ring
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simpa [L, C] using (hline t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨AffineMap.lineMap (AffineMap.lineMap L C s)
      (AffineMap.lineMap L C r) t, ⟨t, ht, rfl⟩,
        by simpa [L, C] using hline t ht⟩

/-- The thin-kite homeomorphism is affine on every subsegment of its right base half. -/
theorem thinKiteAmbientHomeomorph_image_segment_of_endpoints_mem_rightSpoke
    (δ : ℝ) (hδ : 0 < δ) {a b : Plane}
    (ha : a ∈ segment ℝ (planePoint 0 0) (planePoint 1 0))
    (hb : b ∈ segment ℝ (planePoint 0 0) (planePoint 1 0)) :
    thinKiteAmbientHomeomorph δ hδ '' segment ℝ a b =
      segment ℝ (thinKiteAmbientHomeomorph δ hδ a)
        (thinKiteAmbientHomeomorph δ hδ b) := by
  rw [segment_symm] at ha hb
  rw [segment_eq_image_lineMap] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  let R := planePoint 1 0
  let C := planePoint 0 0
  let A := planePoint 0 1
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      thinKiteAmbientHomeomorph δ hδ
          (AffineMap.lineMap (AffineMap.lineMap R C s)
            (AffineMap.lineMap R C r) t) =
        AffineMap.lineMap
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap R C s))
          (thinKiteAmbientHomeomorph δ hδ (AffineMap.lineMap R C r)) t := by
    have hsr : (1 - t) * s + t * r ∈ Set.Icc (0 : ℝ) 1 := by
      have hmem := (convex_Icc (0 : ℝ) 1).segment_subset hs hr
        (lineMap_mem_segment ℝ s r ht)
      simpa [AffineMap.lineMap_apply_module] using hmem
    rw [show AffineMap.lineMap (AffineMap.lineMap R C s)
          (AffineMap.lineMap R C r) t =
        AffineMap.lineMap R C ((1 - t) * s + t * r) by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring]
    rw [thinKiteAmbientHomeomorph_rightSpoke δ hδ _ hsr,
      thinKiteAmbientHomeomorph_rightSpoke δ hδ s hs,
      thinKiteAmbientHomeomorph_rightSpoke δ hδ r hr]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module] ; ring
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simpa [R, C] using (hline t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨AffineMap.lineMap (AffineMap.lineMap R C s)
      (AffineMap.lineMap R C r) t, ⟨t, ht, rfl⟩,
        by simpa [R, C] using hline t ht⟩

theorem baseSegment_eq_spokes :
    segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 0) ∪
        segment ℝ (planePoint 1 0) (planePoint 0 0) := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    by_cases hhalf : c ≤ (1 : ℝ) / 2
    · left
      rw [segment_eq_image_lineMap]
      refine ⟨2 * c, ⟨by linarith [hc.1], by linarith⟩, ?_⟩
      ext i
      fin_cases i <;>
        simp [AffineMap.lineMap_apply_module, planePoint]; ring
    · right
      rw [segment_eq_image_lineMap]
      refine ⟨2 - 2 * c, ⟨by linarith [hc.2], by linarith⟩, ?_⟩
      ext i
      fin_cases i <;>
        simp [AffineMap.lineMap_apply_module, planePoint]; ring
  · have hcenter : planePoint 0 0 ∈
        segment ℝ (planePoint (-1) 0) (planePoint 1 0) := by
      rw [show planePoint 0 0 = AffineMap.lineMap
          (planePoint (-1) 0) (planePoint 1 0) ((1 : ℝ) / 2) by
        ext i
        fin_cases i <;>
          simp [AffineMap.lineMap_apply_module, planePoint]; ring]
      exact lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
    apply Set.union_subset
    · exact (convex_segment (𝕜 := ℝ) (planePoint (-1) 0) (planePoint 1 0)).segment_subset
        (left_mem_segment ℝ _ _) hcenter
    · exact (convex_segment (𝕜 := ℝ) (planePoint (-1) 0) (planePoint 1 0)).segment_subset
        (right_mem_segment ℝ _ _) hcenter

theorem thinKiteAmbientHomeomorph_image_baseSegment (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ ''
        segment ℝ (planePoint (-1) 0) (planePoint 1 0) =
      segment ℝ (planePoint (-1) 0) (planePoint 0 1) ∪
        segment ℝ (planePoint 1 0) (planePoint 0 1) := by
  rw [baseSegment_eq_spokes, Set.image_union,
    thinKiteAmbientHomeomorph_image_leftSpoke,
    thinKiteAmbientHomeomorph_image_rightSpoke]

theorem thinKiteAmbientHomeomorph_center (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ (planePoint 0 0) = planePoint 0 1 := by
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  rw [show (thinKiteGlobalHomeomorph δ hδ).symm (planePoint 0 0) =
      planePoint 0 (thinKiteSource δ) by
    change thinKiteInv δ (planePoint 0 0) = planePoint 0 (thinKiteSource δ)
    ext i
    fin_cases i
    · simp [thinKiteInv]
    · simp only [thinKiteInv, Fin.isValue, planePoint_apply_zero, planePoint_apply_one, abs_zero,
        sub_zero, one_div, zero_sub, thinKiteScale, Fin.mk_one, thinKiteSource]
      have hd : 1 + 2 * δ ≠ 0 := (by positivity : 0 < 1 + 2 * δ).ne'
      field_simp [hd]
      ring]
  rw [diamondFanAmbientHomeomorph_center]
  exact thinKiteMap_target δ hδ

theorem thinKiteAmbientHomeomorph_eqOn_compl (δ : ℝ) (hδ : 0 < δ) :
    Set.EqOn (thinKiteAmbientHomeomorph δ hδ) id (thinKitePatch δ)ᶜ := by
  intro p hp
  have hpre : (thinKiteGlobalHomeomorph δ hδ).symm p ∉ diamondPatch := by
    intro hmem
    apply hp
    rw [thinKitePatch]
    refine ⟨(thinKiteGlobalHomeomorph δ hδ).symm p, hmem, ?_⟩
    simpa [thinKiteGlobalHomeomorph] using
      (thinKiteGlobalHomeomorph δ hδ).apply_symm_apply p
  rw [thinKiteAmbientHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply]
  rw [diamondFanAmbientHomeomorph_eqOn_compl _ _ _ _ _ _ hpre]
  simp

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ThinKiteMove.lean ======

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FreeTriangleMove.lean ======
section


/-!
# The supported move at a free triangle

This file transports the normalized thin-kite move to an arbitrary plane triangle.  Compactness
supplies the small positive thickness required by the relative polygonal Schoenflies theorem.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- An affine equivalence of the plane, regarded as a homeomorphism. -/
noncomputable def affineEquivHomeomorph (e : Plane ≃ᵃ[ℝ] Plane) : Plane ≃ₜ Plane where
  toEquiv := e.toEquiv
  continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
  continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional

@[simp] theorem affineEquivHomeomorph_apply (e : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    affineEquivHomeomorph e p = e p := rfl

@[simp] theorem affineEquivHomeomorph_symm_apply (e : Plane ≃ᵃ[ℝ] Plane) (p : Plane) :
    (affineEquivHomeomorph e).symm p = e.symm p := rfl

theorem affineEquivHomeomorph_image_segment (e : Plane ≃ᵃ[ℝ] Plane) (a b : Plane) :
    affineEquivHomeomorph e '' segment ℝ a b = segment ℝ (e a) (e b) := by
  exact image_segment ℝ e.toAffineMap a b

/-- Conjugate the normalized kite move by an affine coordinate system. -/
noncomputable def transportedThinKiteHomeomorph (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) : Plane ≃ₜ Plane :=
  (affineEquivHomeomorph e).symm.trans
    ((thinKiteAmbientHomeomorph δ hδ).trans (affineEquivHomeomorph e))

/-- The `transportedThinKitePatch` declaration. -/
noncomputable def transportedThinKitePatch (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) : Set Plane :=
  e '' thinKitePatch δ

theorem transportedThinKiteHomeomorph_eqOn_compl (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) :
    Set.EqOn (transportedThinKiteHomeomorph e δ hδ) id
      (transportedThinKitePatch e δ)ᶜ := by
  intro p hp
  have hpre : e.symm p ∉ thinKitePatch δ := by
    intro hmem
    apply hp
    exact ⟨e.symm p, hmem, by simp⟩
  rw [transportedThinKiteHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    affineEquivHomeomorph_symm_apply,
    thinKiteAmbientHomeomorph_eqOn_compl δ hδ hpre]
  simp

theorem transportedThinKiteHomeomorph_image_baseSegment (e : Plane ≃ᵃ[ℝ] Plane)
    (δ : ℝ) (hδ : 0 < δ) :
    transportedThinKiteHomeomorph e δ hδ ''
        segment ℝ (e (planePoint (-1) 0)) (e (planePoint 1 0)) =
      segment ℝ (e (planePoint (-1) 0)) (e (planePoint 0 1)) ∪
        segment ℝ (e (planePoint 1 0)) (e (planePoint 0 1)) := by
  have hsegment (a b : Plane) :
      segment ℝ (e a) (e b) = e '' segment ℝ a b := by
    exact (image_segment ℝ e.toAffineMap a b).symm
  rw [hsegment, hsegment, hsegment, ← Set.image_union,
    ← thinKiteAmbientHomeomorph_image_baseSegment δ hδ]
  ext p
  simp [transportedThinKiteHomeomorph, Set.mem_image]

/-- A sufficiently thin transported kite lies in every open neighborhood of its limiting
triangle. -/
theorem exists_thinKitePatch_subset_open (e : Plane ≃ᵃ[ℝ] Plane)
    (U : Set Plane) (hU : IsOpen U)
    (htriangle : e '' convexHull ℝ (Set.range kiteTrianglePosition) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ transportedThinKitePatch e δ ⊆ U := by
  have hcompact : IsCompact diamondPatch := by
    rw [← diamondFanMesh_support 0 (by norm_num) (by norm_num)]
    exact (diamondFanMesh 0 (by norm_num) (by norm_num)).toPlaneComplex.isCompact_support
  have hcontinuous : Continuous fun z : ℝ × Plane => e (thinKiteMap z.1 z.2) := by
    apply e.toAffineMap.continuous_of_finiteDimensional.comp
    unfold thinKiteMap thinKiteScale planePoint
    fun_prop
  have heventually : ∀ᶠ δ in nhds (0 : ℝ),
      ∀ q ∈ diamondPatch, e (thinKiteMap δ q) ∈ U := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro q hq
    apply hcontinuous.continuousAt.eventually
    apply hU.mem_nhds
    apply htriangle
    exact ⟨thinKiteMap 0 q, thinKiteMap_zero_mem_triangle hq, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp heventually
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδball : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [δ]
    rw [abs_of_nonneg (by positivity)]
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  obtain ⟨r, ⟨q, hq, rfl⟩, rfl⟩ := hp
  exact hball hδball q hq

/-- Uniform version of `exists_thinKitePatch_subset_open`: every smaller positive thickness
also lies in the prescribed open set. -/
theorem exists_eventually_transportedThinKitePatch_subset_open
    (e : Plane ≃ᵃ[ℝ] Plane) (U : Set Plane) (hU : IsOpen U)
    (htriangle : e '' convexHull ℝ (Set.range kiteTrianglePosition) ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      transportedThinKitePatch e δ ⊆ U := by
  have hopen : IsOpen (e ⁻¹' U) := hU.preimage e.toAffineMap.continuous_of_finiteDimensional
  have hpre : convexHull ℝ (Set.range kiteTrianglePosition) ⊆ e ⁻¹' U := by
    intro p hp
    exact htriangle ⟨p, hp, rfl⟩
  obtain ⟨ε, hε, hpatch⟩ :=
    exists_thinKitePatch_subset_open_normalized (e ⁻¹' U) hopen hpre
  refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hp
  exact hpatch δ hδ hδε hq

namespace TriangleMesh

variable (M : TriangleMesh)

/-- Order a triangle so that index `2` is a specified opposite vertex. -/
noncomputable def freeTriangleOrder (T : M.Triangle) (k : Fin 3) : Fin 3 → Plane :=
  fun i => M.position (M.orderedVertex T ((Equiv.swap 2 k) i))

theorem freeTriangleOrder_affineIndependent (T : M.Triangle) (k : Fin 3) :
    AffineIndependent ℝ (M.freeTriangleOrder T k) := by
  exact (M.orderedVertex_affineIndependent T).comp_embedding (Equiv.swap 2 k).toEmbedding

theorem range_freeTriangleOrder (T : M.Triangle) (k : Fin 3) :
    Set.range (M.freeTriangleOrder T k) = M.position '' (T.1 : Set M.Vertex) := by
  change Set.range ((M.position ∘ M.orderedVertex T) ∘ Equiv.swap 2 k) = _
  rw [EquivLike.range_comp]
  rw [Set.range_comp, M.range_orderedVertex T]

theorem triangle_eq_orderedVertices (T : M.Triangle) :
    T.1 = {M.orderedVertex T 0, M.orderedVertex T 1, M.orderedVertex T 2} := by
  ext v
  constructor
  · intro hv
    have hvRange : v ∈ Set.range (M.orderedVertex T) := by
      rw [M.range_orderedVertex T]
      exact hv
    obtain ⟨i, rfl⟩ := hvRange
    fin_cases i <;> simp
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact M.orderedVertex_mem T 0
    · exact M.orderedVertex_mem T 1
    · exact M.orderedVertex_mem T 2

theorem triangleEdges_eq_orderedEdges (T : M.Triangle) :
    M.triangleEdges T.1 =
      {{M.orderedVertex T 0, M.orderedVertex T 1},
        {M.orderedVertex T 0, M.orderedVertex T 2},
        {M.orderedVertex T 1, M.orderedVertex T 2}} := by
  rw [triangleEdges, M.triangle_eq_orderedVertices T]
  have h01 : M.orderedVertex T 0 ≠ M.orderedVertex T 1 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h02 : M.orderedVertex T 0 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h12 : M.orderedVertex T 1 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  ext e
  rw [Finset.mem_powersetCard]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hesub, hecard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
    have ha := hesub (by simp : a ∈ ({a, b} : Finset M.Vertex))
    have hb := hesub (by simp : b ∈ ({a, b} : Finset M.Vertex))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      subst a <;> subst b <;> simp_all [Finset.pair_comm]
  · intro he
    rcases he with rfl | rfl | rfl
    all_goals
      constructor
      · simp
      · simp_all

/-- Moise's first free-triangle case: the frontier meets the triangle in exactly its base edge. -/
def IsOneEdgeFreeTriangle (T : M.Triangle) (k : Fin 3) : Prop :=
  frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1)

/-- Moise's second free-triangle case: the frontier meets the triangle in exactly the two edges
through the apex. -/
def IsTwoEdgeFreeTriangle (T : M.Triangle) (k : Fin 3) : Prop :=
  frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
      segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)

/-- The `IsGeometricallyFreeTriangle` declaration. -/
def IsGeometricallyFreeTriangle (T : M.Triangle) : Prop :=
  ∃ k : Fin 3, M.IsOneEdgeFreeTriangle T k ∨ M.IsTwoEdgeFreeTriangle T k

/-- The relative interior of the base in the Figure 3.3 ordering misses both apex edges. -/
theorem freeTriangleBase_diff_endpoints_disjoint_apexEdges (T : M.Triangle) (k : Fin 3) :
    Disjoint
      (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) \
        {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1})
      (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  let a := M.freeTriangleOrder T k 0
  let b := M.freeTriangleOrder T k 1
  let c := M.freeTriangleOrder T k 2
  have habc : AffineIndependent ℝ ![a, b, c] := by
    convert M.freeTriangleOrder_affineIndependent T k using 1
    funext i
    fin_cases i <;> rfl
  have hbac : AffineIndependent ℝ ![b, a, c] := by
    convert habc.comp_embedding (Equiv.swap (0 : Fin 3) 1).toEmbedding using 1
    funext i
    fin_cases i <;> rfl
  have h0 : segment ℝ a b ∩ segment ℝ a c = {a} := by
    simpa only [segment_symm ℝ b a] using
      (segment_inter_segment_of_affineIndependent (x := b) (y := a) (z := c) hbac)
  have h1 : segment ℝ a b ∩ segment ℝ b c = {b} :=
    segment_inter_segment_of_affineIndependent (x := a) (y := b) (z := c) habc
  rw [Set.disjoint_left]
  change ∀ ⦃x⦄, x ∈ segment ℝ a b \ {a, b} →
    x ∈ segment ℝ a c ∪ segment ℝ b c → False
  rintro x ⟨hxBase, hxEnds⟩ (hxApex0 | hxApex1)
  · have hx : x ∈ ({a} : Set Plane) := by
      rw [← h0]
      exact ⟨hxBase, hxApex0⟩
    exact hxEnds (Or.inl (Set.mem_singleton_iff.mp hx))
  · have hx : x ∈ ({b} : Set Plane) := by
      rw [← h1]
      exact ⟨hxBase, hxApex1⟩
    exact hxEnds (Or.inr (Set.mem_singleton_iff.mp hx))

/-- The abstract mesh edge underlying the base in the Figure 3.3 ordering. -/
noncomputable def freeTriangleBaseEdge (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  (Finset.univ.erase k).image (M.orderedVertex T)

/-- The first abstract edge from a base endpoint to the apex. -/
noncomputable def freeTriangleApexEdge0 (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  {M.orderedVertex T ((Equiv.swap 2 k) 0),
    M.orderedVertex T ((Equiv.swap 2 k) 2)}

/-- The second abstract edge from a base endpoint to the apex. -/
noncomputable def freeTriangleApexEdge1 (T : M.Triangle) (k : Fin 3) : Finset M.Vertex :=
  {M.orderedVertex T ((Equiv.swap 2 k) 1),
    M.orderedVertex T ((Equiv.swap 2 k) 2)}

theorem freeTriangleBaseEdge_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleBaseEdge T k).card = 2 := by
  rw [freeTriangleBaseEdge, Finset.card_image_of_injective _ (M.orderedVertex_injective T),
    Finset.card_erase_of_mem (Finset.mem_univ k)]
  decide

theorem freeTriangleBaseEdge_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k ⊆ T.1 := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact M.orderedVertex_mem T i

theorem freeTriangleBaseEdge_mem_edges (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k ∈ M.edges := by
  apply Finset.mem_biUnion.mpr
  exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr
    ⟨M.freeTriangleBaseEdge_subset T k, M.freeTriangleBaseEdge_card T k⟩⟩

theorem freeTriangleApexEdge0_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleApexEdge0 T k).card = 2 := by
  rw [freeTriangleApexEdge0, Finset.card_pair]
  exact (M.orderedVertex_injective T).ne <| (Equiv.swap 2 k).injective.ne (by decide)

theorem freeTriangleApexEdge1_card (T : M.Triangle) (k : Fin 3) :
    (M.freeTriangleApexEdge1 T k).card = 2 := by
  rw [freeTriangleApexEdge1, Finset.card_pair]
  exact (M.orderedVertex_injective T).ne <| (Equiv.swap 2 k).injective.ne (by decide)

theorem freeTriangleApexEdge0_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge0 T k ⊆ T.1 := by
  intro v hv
  simp only [freeTriangleApexEdge0, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact M.orderedVertex_mem T _

theorem freeTriangleApexEdge1_subset (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge1 T k ⊆ T.1 := by
  intro v hv
  simp only [freeTriangleApexEdge1, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact M.orderedVertex_mem T _

theorem freeTriangleApexEdge0_mem_edges (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge0 T k ∈ M.edges := by
  apply Finset.mem_biUnion.mpr
  exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr
    ⟨M.freeTriangleApexEdge0_subset T k, M.freeTriangleApexEdge0_card T k⟩⟩

theorem freeTriangleApexEdge1_mem_edges (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleApexEdge1 T k ∈ M.edges := by
  apply Finset.mem_biUnion.mpr
  exact ⟨T.1, T.2, Finset.mem_powersetCard.mpr
    ⟨M.freeTriangleApexEdge1_subset T k, M.freeTriangleApexEdge1_card T k⟩⟩

theorem image_freeTriangleBaseEdge (T : M.Triangle) (k : Fin 3) :
    M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex) =
      {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} := by
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  rw [Finset.image_insert, Finset.image_singleton]
  ext p
  simp [freeTriangleOrder]

theorem freeTriangleBaseEdge_eq_orderedPair (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleBaseEdge T k =
      {M.orderedVertex T ((Equiv.swap 2 k) 0),
        M.orderedVertex T ((Equiv.swap 2 k) 1)} := by
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  rw [Finset.image_insert, Finset.image_singleton]

theorem freeTriangleBaseEdge_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
  rw [M.image_freeTriangleBaseEdge T k, convexHull_pair]

theorem freeTriangleApexEdge0_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleApexEdge0 T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) := by
  rw [show M.position '' (M.freeTriangleApexEdge0 T k : Set M.Vertex) =
    {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 2} by
      ext p
      simp [freeTriangleApexEdge0, freeTriangleOrder]]
  exact convexHull_pair _ _

theorem freeTriangleApexEdge1_carrier (T : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (M.freeTriangleApexEdge1 T k : Set M.Vertex)) =
      segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  rw [show M.position '' (M.freeTriangleApexEdge1 T k : Set M.Vertex) =
    {M.freeTriangleOrder T k 1, M.freeTriangleOrder T k 2} by
      ext p
      simp [freeTriangleApexEdge1, freeTriangleOrder]]
  exact convexHull_pair _ _

theorem triangleEdges_eq_freeTriangleEdges (T : M.Triangle) (k : Fin 3) :
    M.triangleEdges T.1 =
      {M.freeTriangleBaseEdge T k, M.freeTriangleApexEdge0 T k,
        M.freeTriangleApexEdge1 T k} := by
  rw [M.triangleEdges_eq_orderedEdges T]
  have hindices : (Finset.univ.erase k : Finset (Fin 3)) =
      {(Equiv.swap 2 k) 0, (Equiv.swap 2 k) 1} := by
    fin_cases k <;> decide
  rw [freeTriangleBaseEdge, hindices]
  fin_cases k
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Equiv.swap_apply_right,
      Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, one_ne_zero,
      Finset.image_insert, Finset.image_singleton, freeTriangleApexEdge0,
      freeTriangleApexEdge1]
    tauto
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk_one, Equiv.swap_apply_def, Fin.reduceEq,
      ↓reduceIte, zero_ne_one, Finset.image_insert, Finset.image_singleton,
      freeTriangleApexEdge0, freeTriangleApexEdge1]
    have h10 : ({M.orderedVertex T 1, M.orderedVertex T 0} : Finset M.Vertex) =
        {M.orderedVertex T 0, M.orderedVertex T 1} := Finset.pair_comm _ _
    rw [h10]
    tauto
  · ext e
    simp only [Fin.isValue, Finset.pair_comm, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceFinMk, Equiv.swap_self,
      Equiv.refl_apply, Finset.image_insert, Finset.image_singleton,
      freeTriangleApexEdge0, freeTriangleApexEdge1]

/-- Every triangle vertex lies on one of the two apex edges. -/
theorem triangleVertex_mem_freeTriangleApexEdges (T : M.Triangle) (k : Fin 3)
    {v : M.Vertex} (hv : v ∈ T.1) :
    M.position v ∈
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
        segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  have hvRange : v ∈ Set.range (M.orderedVertex T) := by
    rw [M.range_orderedVertex T]
    exact hv
  obtain ⟨i, rfl⟩ := hvRange
  fin_cases k <;> fin_cases i <;>
    simp [freeTriangleOrder, Equiv.swap_apply_def, left_mem_segment,
      right_mem_segment]

-- Normalizing all six finite-order cases for the three geometric edges exceeds the default.
/-- The frontier of a maximal triangle is covered by the base and the two apex edges in every
Figure 3.3 ordering. -/
theorem frontier_triangleCarrier_subset_freeTriangleEdges (T : M.Triangle) (k : Fin 3) :
    frontier (M.triangleCarrier T.1) ⊆
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) ∪
        (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) := by
  intro p hp
  obtain ⟨e, hecard, heT, hpe⟩ := M.exists_edge_of_mem_frontier_triangle T.2 hp
  have he : e ∈ M.triangleEdges T.1 :=
    Finset.mem_powersetCard.mpr ⟨heT, hecard⟩
  have hcarrier (a b : M.Vertex) :
      convexHull ℝ (M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position a) (M.position b) := by
    rw [show M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position b} by ext q; simp]
    exact convexHull_pair _ _
  rw [M.triangleEdges_eq_orderedEdges T] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  have hpEdges : p ∈
      segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 1)) ∪
        (segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 2)) ∪
          segment ℝ (M.position (M.orderedVertex T 1))
            (M.position (M.orderedVertex T 2))) := by
    rcases he with rfl | rfl | rfl
    · rw [hcarrier] at hpe
      exact Or.inl hpe
    · rw [hcarrier] at hpe
      exact Or.inr (Or.inl hpe)
    · rw [hcarrier] at hpe
      exact Or.inr (Or.inr hpe)
  have horder :
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) ∪
          (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) =
        segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 1)) ∪
          (segment ℝ (M.position (M.orderedVertex T 0)) (M.position (M.orderedVertex T 2)) ∪
            segment ℝ (M.position (M.orderedVertex T 1))
              (M.position (M.orderedVertex T 2))) := by
    ext x
    simp only [Set.mem_union]
    have hsymm (a b : Plane) : x ∈ segment ℝ a b ↔ x ∈ segment ℝ b a := by
      rw [segment_symm]
    have h01 := hsymm (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 1))
    have h02 := hsymm (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 2))
    have h12 := hsymm (M.position (M.orderedVertex T 1))
      (M.position (M.orderedVertex T 2))
    fin_cases k
    · simp only [freeTriangleOrder, Fin.isValue, Fin.zero_eta, Equiv.swap_apply_right,
        Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte, one_ne_zero]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (h12.mpr h))
        · exact Or.inr (Or.inl (h02.mpr h))
        · exact Or.inl (h01.mpr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (h01.mp h))
        · exact Or.inr (Or.inl (h02.mp h))
        · exact Or.inl (h12.mp h)
    · simp only [freeTriangleOrder, Fin.isValue, Fin.mk_one, Equiv.swap_apply_def, Fin.reduceEq,
        ↓reduceIte, zero_ne_one]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (h12.mpr h))
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (h12.mp h))
    · simp [freeTriangleOrder]
  rwa [horder]

theorem freeTriangleBaseSegment_eq_oppositeEdgeCarrier (T : M.Triangle) (k : Fin 3) :
    segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
      convexHull ℝ ((M.oppositeEdgePoints T k : Finset Plane) : Set Plane) := by
  fin_cases k
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 2))
        (M.position (M.orderedVertex T 1)) =
      convexHull ℝ (((Finset.univ.erase (0 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide]
    simp [convexHull_pair, segment_symm]
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 0))
        (M.position (M.orderedVertex T 2)) =
      convexHull ℝ (((Finset.univ.erase (1 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide]
    simp [convexHull_pair]
  · unfold freeTriangleOrder oppositeEdgePoints
    change segment ℝ (M.position (M.orderedVertex T 0))
        (M.position (M.orderedVertex T 1)) =
      convexHull ℝ (((Finset.univ.erase (2 : Fin 3)).image
        (M.position ∘ M.orderedVertex T) : Finset Plane) : Set Plane)
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    simp [convexHull_pair]

theorem isGeometricallyFreeTriangle_of_boundaryEdges_card_one (T : M.Triangle)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1)
    (hcard : (M.boundaryEdges T.1).card = 1) :
    M.IsGeometricallyFreeTriangle T := by
  obtain ⟨e, hboundary⟩ := Finset.card_eq_one.mp hcard
  have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have heData := M.mem_boundaryEdges_iff.mp heMem
  obtain ⟨k, hedge⟩ := M.exists_oppositeEdgePoints_eq T heData.1 heData.2.1
  refine ⟨k, Or.inl ?_⟩
  rw [IsOneEdgeFreeTriangle, M.frontier_inter_triangleCarrier_eq_boundaryEdges T.2 hvertices,
    hboundary]
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [M.freeTriangleBaseSegment_eq_oppositeEdgeCarrier T k, hedge, Finset.coe_image]

/-- Moise's second free-triangle case: if exactly two edges of a triangle lie on the mesh
frontier, their common endpoint can be chosen as the apex of the Figure 3.3 move. -/
theorem isGeometricallyFreeTriangle_of_boundaryEdges_card_two (T : M.Triangle)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1)
    (hcard : (M.boundaryEdges T.1).card = 2) :
    M.IsGeometricallyFreeTriangle T := by
  have hproper : M.boundaryEdges T.1 ⊂ M.triangleEdges T.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨M.boundaryEdges_subset_triangleEdges T.1, ?_⟩
    intro heq
    have := congrArg Finset.card heq
    rw [hcard, M.card_triangleEdges T.2] at this
    omega
  obtain ⟨e, heTriangle, heBoundary⟩ := Finset.exists_of_ssubset hproper
  have heData := Finset.mem_powersetCard.mp heTriangle
  obtain ⟨k, hedge⟩ := M.exists_oppositeEdgePoints_eq T heData.1 heData.2
  have hboundary : M.boundaryEdges T.1 = (M.triangleEdges T.1).erase e := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      exact Finset.mem_erase.mpr
        ⟨fun hde => heBoundary (hde ▸ hd), M.boundaryEdges_subset_triangleEdges T.1 hd⟩
    · rw [hcard, Finset.card_erase_of_mem heTriangle, M.card_triangleEdges T.2]
  have h01 : M.orderedVertex T 0 ≠ M.orderedVertex T 1 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h02 : M.orderedVertex T 0 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have h12 : M.orderedVertex T 1 ≠ M.orderedVertex T 2 :=
    (M.orderedVertex_injective T).ne (by decide)
  have hEdge01Edge12 :
      {M.orderedVertex T 0, M.orderedVertex T 1} ≠
        ({M.orderedVertex T 1, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 1} : Set M.Vertex) =
        {M.orderedVertex T 1, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h01 h'.1) (fun h' => h02 h'.1)
  have hEdge02Edge12 :
      {M.orderedVertex T 0, M.orderedVertex T 2} ≠
        ({M.orderedVertex T 1, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 2} : Set M.Vertex) =
        {M.orderedVertex T 1, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h01 h'.1) (fun h' => h02 h'.1)
  have hEdge01Edge02 :
      {M.orderedVertex T 0, M.orderedVertex T 1} ≠
        ({M.orderedVertex T 0, M.orderedVertex T 2} : Finset M.Vertex) := by
    intro h
    have hs : ({M.orderedVertex T 0, M.orderedVertex T 1} : Set M.Vertex) =
        {M.orderedVertex T 0, M.orderedVertex T 2} := by
      simpa using congrArg (fun d : Finset M.Vertex => (d : Set M.Vertex)) h
    rw [Set.pair_eq_pair_iff] at hs
    exact hs.elim (fun h' => h12 h'.2) (fun h' => h02 h'.1)
  have hcarrier (a b : M.Vertex) :
      convexHull ℝ (M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position a) (M.position b) := by
    rw [show M.position '' (({a, b} : Finset M.Vertex) : Set M.Vertex) =
      {M.position a, M.position b} by ext p; simp]
    exact convexHull_pair _ _
  have hUnion (a b : Finset M.Vertex) :
      (⋃ d ∈ ({a, b} : Finset (Finset M.Vertex)),
        convexHull ℝ (M.position '' (d : Set M.Vertex))) =
        convexHull ℝ (M.position '' (a : Set M.Vertex)) ∪
          convexHull ℝ (M.position '' (b : Set M.Vertex)) := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_union]
    constructor
    · rintro ⟨d, rfl | rfl, hp⟩
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨a, Or.inl rfl, hp⟩
      · exact ⟨b, Or.inr rfl, hp⟩
  refine ⟨k, Or.inr ?_⟩
  rw [IsTwoEdgeFreeTriangle,
    M.frontier_inter_triangleCarrier_eq_boundaryEdges T.2 hvertices, hboundary]
  fin_cases k
  · have he : e = {M.orderedVertex T 1, M.orderedVertex T 2} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (0 : Fin 3)) = _
      rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 1, M.orderedVertex T 2} =
          {{M.orderedVertex T 0, M.orderedVertex T 1},
            {M.orderedVertex T 0, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hne rfl).elim
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge12, Or.inl rfl⟩
        · exact ⟨hEdge02Edge12, Or.inr (Or.inl rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp [freeTriangleOrder, segment_symm, Equiv.swap_apply_def, Set.union_comm]
  · have he : e = {M.orderedVertex T 0, M.orderedVertex T 2} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (1 : Fin 3)) = _
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 0, M.orderedVertex T 2} =
          {{M.orderedVertex T 0, M.orderedVertex T 1},
            {M.orderedVertex T 1, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact (hne rfl).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge02, Or.inl rfl⟩
        · exact ⟨hEdge02Edge12.symm, Or.inr (Or.inr rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp only [freeTriangleOrder]
    simp only [Equiv.swap_apply_def]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.mk_one, zero_ne_one]
    rw [segment_symm ℝ (M.position (M.orderedVertex T 0))
      (M.position (M.orderedVertex T 1))]
    rw [segment_symm ℝ (M.position (M.orderedVertex T 1))
      (M.position (M.orderedVertex T 2))]
  · have he : e = {M.orderedVertex T 0, M.orderedVertex T 1} := by
      apply Finset.image_injective M.position_injective
      rw [← hedge]
      change Finset.image (M.position ∘ M.orderedVertex T)
          (Finset.univ.erase (2 : Fin 3)) = _
      rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
      simp
    rw [he, M.triangleEdges_eq_orderedEdges T]
    have herase :
        ({{M.orderedVertex T 0, M.orderedVertex T 1},
          {M.orderedVertex T 0, M.orderedVertex T 2},
          {M.orderedVertex T 1, M.orderedVertex T 2}} : Finset (Finset M.Vertex)).erase
            {M.orderedVertex T 0, M.orderedVertex T 1} =
          {{M.orderedVertex T 0, M.orderedVertex T 2},
            {M.orderedVertex T 1, M.orderedVertex T 2}} := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact (hne rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hEdge01Edge02.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hEdge01Edge12.symm, Or.inr (Or.inr rfl)⟩
    rw [herase]
    rw [hUnion]
    rw [hcarrier, hcarrier]
    simp [freeTriangleOrder]

/-- The finite conclusion used by Moise's cutting induction.  Once a weakly free triangle has
an edge-neighbor and no isolated frontier vertex, its frontier trace is one of the two
configurations in Figure 3.3. -/
theorem isGeometricallyFreeTriangle_of_isFreeTriangle
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hvertices : M.HasNoIsolatedFrontierVertex T.1) :
    M.IsGeometricallyFreeTriangle T := by
  have hnonempty := M.boundaryEdges_nonempty_of_isFreeTriangle hfree
  have hle : (M.boundaryEdges T.1).card ≤ 2 :=
    M.card_boundaryEdges_le_two_of_neighbor T.2 U.2 hne hneighbors
  have hcases : (M.boundaryEdges T.1).card = 1 ∨
      (M.boundaryEdges T.1).card = 2 := by
    have hpos : 0 < (M.boundaryEdges T.1).card := Finset.card_pos.mpr hnonempty
    omega
  rcases hcases with hcard | hcard
  · exact M.isGeometricallyFreeTriangle_of_boundaryEdges_card_one T hvertices hcard
  · exact M.isGeometricallyFreeTriangle_of_boundaryEdges_card_two T hvertices hcard

/-- The exact diagonal configuration in the hard branch of Moise Chapter 3, Theorem 3.  If a
weakly free triangle is not one of the Figure 3.3 configurations, it has one boundary edge and
an isolated opposite boundary vertex; the other two edges are the cutting diagonals. -/
theorem exists_cutting_diagonal_configuration
    (T U : M.Triangle) (hfree : M.IsFreeTriangle T.1)
    (hne : T.1 ≠ U.1) (hneighbors : M.AreEdgeNeighbors T.1 U.1)
    (hnot : ¬M.HasNoIsolatedFrontierVertex T.1) :
    ∃ a b v : M.Vertex,
      a ≠ b ∧ v ≠ a ∧ v ≠ b ∧
      T.1 = {a, b, v} ∧ M.boundaryEdges T.1 = {{a, b}} ∧
      M.position v ∈ frontier M.toPlaneComplex.support := by
  rw [HasNoIsolatedFrontierVertex] at hnot
  push Not at hnot
  obtain ⟨v, hvFrontier, hvTriangle, hvBoundary⟩ := hnot
  have hvT : v ∈ T.1 :=
    M.vertex_mem_triangle_of_frontier_not_mem_boundaryEdges T v hvFrontier hvTriangle hvBoundary
  have hnonempty := M.boundaryEdges_nonempty_of_isFreeTriangle hfree
  have hle : (M.boundaryEdges T.1).card ≤ 2 :=
    M.card_boundaryEdges_le_two_of_neighbor T.2 U.2 hne hneighbors
  have hcardCases : (M.boundaryEdges T.1).card = 1 ∨
      (M.boundaryEdges T.1).card = 2 := by
    have hpos : 0 < (M.boundaryEdges T.1).card := Finset.card_pos.mpr hnonempty
    omega
  have hcard : (M.boundaryEdges T.1).card = 1 := by
    rcases hcardCases with hcard | hcard
    · exact hcard
    · exfalso
      obtain ⟨e, f, hef, hboundary⟩ := Finset.card_eq_two.mp hcard
      have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
      have hfMem : f ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
      have heData := M.mem_boundaryEdges_iff.mp heMem
      have hfData := M.mem_boundaryEdges_iff.mp hfMem
      have hvNotE : v ∉ e := by
        intro hve
        exact hvBoundary e heMem (subset_convexHull ℝ _ ⟨v, hve, rfl⟩)
      have hvNotF : v ∉ f := by
        intro hvf
        exact hvBoundary f hfMem (subset_convexHull ℝ _ ⟨v, hvf, rfl⟩)
      have heraseCard : (T.1.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hvT, M.card_triangle T.1 T.2]
      have heErase : e = T.1.erase v :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨fun hwv => hvNotE (hwv ▸ hw), heData.1 hw⟩)
          (by rw [heData.2.1, heraseCard])
      have hfErase : f = T.1.erase v :=
        Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨fun hwv => hvNotF (hwv ▸ hw), hfData.1 hw⟩)
          (by rw [hfData.2.1, heraseCard])
      exact hef (heErase.trans hfErase.symm)
  obtain ⟨e, hboundary⟩ := Finset.card_eq_one.mp hcard
  have heMem : e ∈ M.boundaryEdges T.1 := by rw [hboundary]; simp
  have heData := M.mem_boundaryEdges_iff.mp heMem
  have hvNotE : v ∉ e := by
    intro hve
    exact hvBoundary e heMem (subset_convexHull ℝ _ ⟨v, hve, rfl⟩)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp heData.2.1
  have hva : v ≠ a := fun h => hvNotE (h ▸ by simp)
  have hvb : v ≠ b := fun h => hvNotE (h ▸ by simp)
  have htriangle : T.1 = {a, b, v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact heData.1 (by simp)
      · exact heData.1 (by simp)
      · exact hvT
    · rw [M.card_triangle T.1 T.2]
      have hcardTriple : ({a, b, v} : Finset M.Vertex).card = 3 := by
        simp [hab, Ne.symm hva, Ne.symm hvb]
      omega
  exact ⟨a, b, v, hab, hva, hvb, htriangle, hboundary, hvFrontier⟩

/-- Affine coordinates taking the normalized kite triangle to `T`. -/
noncomputable def freeTriangleAffineEquiv (T : M.Triangle) (k : Fin 3) : Plane ≃ᵃ[ℝ] Plane :=
  triangleAffineEquiv kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k)

@[simp] theorem freeTriangleAffineEquiv_apply_vertex (T : M.Triangle) (k i : Fin 3) :
    M.freeTriangleAffineEquiv T k (kiteTrianglePosition i) = M.freeTriangleOrder T k i := by
  exact triangleAffineEquiv_apply kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k) i

theorem freeTriangleAffineEquiv_image_triangle (T : M.Triangle) (k : Fin 3) :
    M.freeTriangleAffineEquiv T k '' convexHull ℝ (Set.range kiteTrianglePosition) =
      M.triangleCarrier T.1 := by
  rw [triangleCarrier, ← M.range_freeTriangleOrder T k]
  exact triangleAffineEquiv_image_convexHull kiteTrianglePosition (M.freeTriangleOrder T k)
    kiteTrianglePosition_affineIndependent (M.freeTriangleOrder_affineIndependent T k)

/-- Every boundary edge other than the base of a one-edge move is avoided by all sufficiently
thin transported kites, except possibly at the two base endpoints. -/
theorem exists_transportedThinKitePatch_inter_boundaryEdge_subset_baseEndpoints
    (T : M.Triangle) (k : Fin 3)
    (htrace : frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1))
    (e : Finset M.Vertex) (he : M.IsBoundaryEdge e)
    (hne : e ≠ M.freeTriangleBaseEdge T k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      transportedThinKitePatch (M.freeTriangleAffineEquiv T k) δ ∩
          convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
        {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} := by
  classical
  let E := M.freeTriangleAffineEquiv T k
  have hecard := M.card_of_mem_edges he.1
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hecard
  let a := E.symm (M.position v)
  let b := E.symm (M.position w)
  have hab : a ≠ b := by
    intro hab
    apply hvw
    apply M.position_injective
    simpa [a, b] using congrArg E hab
  have hcarrier :
      convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) =
        segment ℝ (M.position v) (M.position w) := by
    rw [show M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex) =
      {M.position v, M.position w} by ext p; simp]
    exact convexHull_pair _ _
  have hsegmentImage : E '' segment ℝ a b =
      segment ℝ (M.position v) (M.position w) := by
    calc
      E '' segment ℝ a b = segment ℝ (E a) (E b) :=
        image_segment ℝ E.toAffineMap a b
      _ = segment ℝ (M.position v) (M.position w) := by simp [a, b]
  have hbaseEdge := M.freeTriangleBaseEdge_mem_edges T k
  have hcommonCard :
      (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).card ≤ 1 := by
    by_contra hcard
    have hcardTwo :
        (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).card = 2 := by
      have hle := Finset.card_le_card
        (Finset.inter_subset_left : ({v, w} : Finset M.Vertex) ∩
          M.freeTriangleBaseEdge T k ⊆ {v, w})
      simp [hvw] at hle
      omega
    have heqLeft : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k = {v, w} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simp [hvw, hcardTwo])
    have heqRight : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k =
        M.freeTriangleBaseEdge T k :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
        rw [hcardTwo, M.freeTriangleBaseEdge_card T k])
    exact hne (heqLeft.symm.trans heqRight)
  have hinter : segment ℝ a b ∩ convexHull ℝ (Set.range kiteTrianglePosition) ⊆
      {planePoint (-1) 0, planePoint 1 0} := by
    intro p hp
    have hpEdge : E p ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage]
      exact ⟨p, hp.1, rfl⟩
    have hpTriangle : E p ∈ M.triangleCarrier T.1 := by
      rw [← M.freeTriangleAffineEquiv_image_triangle T k]
      exact ⟨p, hp.2, rfl⟩
    have hpFrontier := M.boundaryEdgeCarrier_subset_frontier he hpEdge
    have hpBase : E p ∈ convexHull ℝ
        (M.position '' (M.freeTriangleBaseEdge T k : Set M.Vertex)) := by
      rw [M.freeTriangleBaseEdge_carrier T k, ← htrace]
      exact ⟨hpFrontier, hpTriangle⟩
    have hpCommon : E p ∈ convexHull ℝ
        (M.position '' ((({v, w} : Finset M.Vertex) ∩
          M.freeTriangleBaseEdge T k : Finset M.Vertex) : Set M.Vertex)) := by
      rw [← M.edgeCarrier_inter_edgeCarrier he.1 hbaseEdge]
      exact ⟨hpEdge, hpBase⟩
    obtain hempty | hnonempty :=
        (({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k).eq_empty_or_nonempty
    · rw [hempty] at hpCommon
      simp at hpCommon
    · obtain ⟨x, hx⟩ := hnonempty
      have hsingle : ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k = {x} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hx, fun y hy => ?_⟩
        by_contra hyx
        have hpair : ({x, y} : Finset M.Vertex) ⊆
            ({v, w} : Finset M.Vertex) ∩ M.freeTriangleBaseEdge T k := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hpair
        have hxy : x ≠ y := Ne.symm hyx
        have hcardPair : ({x, y} : Finset M.Vertex).card = 2 := by simp [hxy]
        rw [hcardPair] at this
        omega
      rw [hsingle] at hpCommon
      have hpEq : E p = M.position x := by simpa using hpCommon
      have hxBase : x ∈ M.freeTriangleBaseEdge T k := Finset.inter_subset_right hx
      have hxImage : M.position x ∈
          ({M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1} : Set Plane) := by
        rw [← M.image_freeTriangleBaseEdge T k]
        exact ⟨x, hxBase, rfl⟩
      rcases hxImage with hx0 | hx1
      · left
        apply E.injective
        rw [hpEq, hx0]
        simpa [E, kiteTrianglePosition] using
          (M.freeTriangleAffineEquiv_apply_vertex T k 0).symm
      · right
        apply E.injective
        rw [hpEq, hx1]
        simpa [E, kiteTrianglePosition] using
          (M.freeTriangleAffineEquiv_apply_vertex T k 1).symm
  let v0 := M.orderedVertex T ((Equiv.swap 2 k) 0)
  let v1 := M.orderedVertex T ((Equiv.swap 2 k) 1)
  have hE0 : E (planePoint (-1) 0) = M.position v0 := by
    calc
      E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
        simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
      _ = M.position v0 := rfl
  have hE1 : E (planePoint 1 0) = M.position v1 := by
    calc
      E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
        simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
      _ = M.position v1 := rfl
  have hleftEndpoint : planePoint (-1) 0 ∈ segment ℝ a b →
      a = planePoint (-1) 0 ∨ b = planePoint (-1) 0 := by
    intro hleft
    have hpEdge : M.position v0 ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage, ← hE0]
      exact ⟨planePoint (-1) 0, hleft, rfl⟩
    have hv0 : v0 ∈ ({v, w} : Finset M.Vertex) :=
      M.vertex_mem_edge_of_position_mem_edgeCarrier T.2 (M.orderedVertex_mem T _) he.1 hpEdge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
    rcases hv0 with hv0 | hv0
    · left
      apply E.injective
      simp [a, hv0, hE0]
    · right
      apply E.injective
      simp [b, hv0, hE0]
  have hrightEndpoint : planePoint 1 0 ∈ segment ℝ a b →
      a = planePoint 1 0 ∨ b = planePoint 1 0 := by
    intro hright
    have hpEdge : M.position v1 ∈
        convexHull ℝ (M.position '' (({v, w} : Finset M.Vertex) : Set M.Vertex)) := by
      rw [hcarrier, ← hsegmentImage, ← hE1]
      exact ⟨planePoint 1 0, hright, rfl⟩
    have hv1 : v1 ∈ ({v, w} : Finset M.Vertex) :=
      M.vertex_mem_edge_of_position_mem_edgeCarrier T.2 (M.orderedVertex_mem T _) he.1 hpEdge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with hv1 | hv1
    · left
      apply E.injective
      simp [a, hv1, hE1]
    · right
      apply E.injective
      simp [b, hv1, hE1]
  have hnotBoth : ¬(planePoint (-1) 0 ∈ segment ℝ a b ∧
      planePoint 1 0 ∈ segment ℝ a b) := by
    have hLR : planePoint (-1) 0 ≠ planePoint 1 0 := by
      intro h
      have := congrArg (fun p : Plane => p 0) h
      norm_num [planePoint] at this
    rintro ⟨hleft, hright⟩
    rcases hleftEndpoint hleft with ha0 | hb0
    · rcases hrightEndpoint hright with ha1 | hb1
      · exact hLR (ha0.symm.trans ha1)
      · have hv0 : v = v0 := by
          apply M.position_injective
          rw [← hE0, ← ha0]
          simp [a]
        have hw1 : w = v1 := by
          apply M.position_injective
          rw [← hE1, ← hb1]
          simp [b]
        apply hne
        rw [M.freeTriangleBaseEdge_eq_orderedPair T k, hv0, hw1]
    · rcases hrightEndpoint hright with ha1 | hb1
      · have hw0 : w = v0 := by
          apply M.position_injective
          rw [← hE0, ← hb0]
          simp [b]
        have hv1 : v = v1 := by
          apply M.position_injective
          rw [← hE1, ← ha1]
          simp [a]
        apply hne
        rw [M.freeTriangleBaseEdge_eq_orderedPair T k, hw0, hv1, Finset.pair_comm]
      · exact hLR (hb0.symm.trans hb1)
  obtain ⟨ε, hε, havoid⟩ := exists_thinKitePatch_inter_segment_subset_baseEndpoints
    hab hinter hleftEndpoint hrightEndpoint hnotBoth
  refine ⟨ε, hε, fun δ hδ hδε p hp => ?_⟩
  have hpEdge := hp.2
  obtain ⟨q, hqPatch, rfl⟩ := hp.1
  have hqSegment : q ∈ segment ℝ a b := by
    have : E q ∈ segment ℝ (M.position v) (M.position w) := by
      rwa [← hcarrier]
    rw [← hsegmentImage] at this
    obtain ⟨r, hr, hEq⟩ := this
    exact E.injective hEq ▸ hr
  rcases havoid δ hδ hδε ⟨hqPatch, hqSegment⟩ with hq | hq
  · left
    rw [hq]
    exact hE0
  · right
    rw [hq]
    exact hE1

private theorem exists_pos_uniform_finset {α : Type*}
    (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ x ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → P x δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → δ < ε → P x δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | @insert x s hxs ih =>
      obtain ⟨εx, hεx, hx⟩ := hP x (Finset.mem_insert_self x s)
      obtain ⟨εs, hεs, hs⟩ := ih fun y hy => hP y (Finset.mem_insert_of_mem hy)
      refine ⟨min εx εs, lt_min hεx hεs, ?_⟩
      intro y hy δ hδ hδε
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hx δ hδ (hδε.trans_le (min_le_left _ _))
      · exact hs y hy δ hδ (hδε.trans_le (min_le_right _ _))

/-- The one-edge Figure 3.3 push can be made relative both to a prescribed open set and to
the entire old boundary carrier away from the deleted triangle. -/
theorem exists_supported_triangle_push_fixing_boundaryCarrier
    (T : M.Triangle) (k : Fin 3)
    (htrace : frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 =
      segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1))
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      Set.EqOn (transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ)
          id Uᶜ ∧
        Set.EqOn (transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ)
          id (M.boundaryCarrier \ M.triangleCarrier T.1) ∧
        transportedThinKiteHomeomorph (M.freeTriangleAffineEquiv T k) δ hδ ''
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  classical
  let E := M.freeTriangleAffineEquiv T k
  obtain ⟨εU, hεU, hpatchU⟩ :=
      exists_eventually_transportedThinKitePatch_subset_open E U hU (by
    rw [M.freeTriangleAffineEquiv_image_triangle T k]
    exact hTU)
  let movingEdges := M.allBoundaryEdges.erase (M.freeTriangleBaseEdge T k)
  let P : Finset M.Vertex → ℝ → Prop := fun e δ =>
    transportedThinKitePatch E δ ∩
        convexHull ℝ (M.position '' (e : Set M.Vertex)) ⊆
      {M.freeTriangleOrder T k 0, M.freeTriangleOrder T k 1}
  have hlocal : ∀ e ∈ movingEdges, ∃ ε : ℝ, 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → δ < ε → P e δ := by
    intro e he
    have heData := Finset.mem_erase.mp he
    exact M.exists_transportedThinKitePatch_inter_boundaryEdge_subset_baseEndpoints
      T k htrace e (M.mem_allBoundaryEdges_iff.mp heData.2) heData.1
  obtain ⟨εB, hεB, hpatchB⟩ := exists_pos_uniform_finset movingEdges P hlocal
  let δ := min εU εB / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδU : δ < εU := by
    dsimp [δ]
    have hmin := min_le_left εU εB
    nlinarith [lt_min hεU hεB]
  have hδB : δ < εB := by
    dsimp [δ]
    have hmin := min_le_right εU εB
    nlinarith [lt_min hεU hεB]
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl E δ hδ
    intro hmem
    exact hp (hpatchU δ hδ hδU hmem)
  · intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl E δ hδ
    intro hpPatch
    have hpBoundary := hp.1
    change p ∈ ⋃ e ∈ M.allBoundaryEdges,
      convexHull ℝ (M.position '' (e : Set M.Vertex)) at hpBoundary
    obtain ⟨e, hpBoundary⟩ := Set.mem_iUnion.mp hpBoundary
    obtain ⟨heBoundary, hpEdge⟩ := Set.mem_iUnion.mp hpBoundary
    by_cases heBase : e = M.freeTriangleBaseEdge T k
    · subst e
      apply hp.2
      exact convexHull_mono (Set.image_mono (M.freeTriangleBaseEdge_subset T k)) hpEdge
    · have heMoving : e ∈ movingEdges :=
        Finset.mem_erase.mpr ⟨heBase, heBoundary⟩
      have hpEndpoint := hpatchB e heMoving δ hδ hδB ⟨hpPatch, hpEdge⟩
      apply hp.2
      rcases hpEndpoint with rfl | rfl
      · exact subset_convexHull ℝ _ ⟨M.orderedVertex T ((Equiv.swap 2 k) 0),
          M.orderedVertex_mem T _, rfl⟩
      · exact subset_convexHull ℝ _ ⟨M.orderedVertex T ((Equiv.swap 2 k) 1),
          M.orderedVertex_mem T _, rfl⟩
  · have hmove := transportedThinKiteHomeomorph_image_baseSegment E δ hδ
    have h0 : E (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 0
    have h1 : E (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 1
    have h2 : E (planePoint 0 1) = M.freeTriangleOrder T k 2 := by
      simpa [E, kiteTrianglePosition] using M.freeTriangleAffineEquiv_apply_vertex T k 2
    simpa only [E, h0, h1, h2] using hmove

/-- Moise's Figure 3.3 move in an arbitrary free triangle coordinate system, with support in a
prescribed open neighborhood of that triangle. -/
theorem exists_supported_triangle_push (T : M.Triangle) (k : Fin 3)
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ h : Plane ≃ₜ Plane,
      Set.EqOn h id Uᶜ ∧
        h '' segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
          segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2) := by
  let e := M.freeTriangleAffineEquiv T k
  obtain ⟨δ, hδ, hpatch⟩ := exists_thinKitePatch_subset_open e U hU (by
    rw [M.freeTriangleAffineEquiv_image_triangle T k]
    exact hTU)
  let h := transportedThinKiteHomeomorph e δ hδ
  refine ⟨h, ?_, ?_⟩
  · intro p hp
    apply transportedThinKiteHomeomorph_eqOn_compl e δ hδ
    intro hmem
    exact hp (hpatch hmem)
  · have hmove := transportedThinKiteHomeomorph_image_baseSegment e δ hδ
    have h0 : e (planePoint (-1) 0) = M.freeTriangleOrder T k 0 := by
      simpa [e, kiteTrianglePosition] using
        M.freeTriangleAffineEquiv_apply_vertex T k 0
    have h1 : e (planePoint 1 0) = M.freeTriangleOrder T k 1 := by
      simpa [e, kiteTrianglePosition] using
        M.freeTriangleAffineEquiv_apply_vertex T k 1
    have h2 : e (planePoint 0 1) = M.freeTriangleOrder T k 2 := by
      simpa [e, kiteTrianglePosition] using
        M.freeTriangleAffineEquiv_apply_vertex T k 2
    simpa only [h, h0, h1, h2] using hmove

/-- The inverse Figure 3.3 move removes a triangle whose two apex edges lie on the frontier. -/
theorem exists_supported_triangle_pull (T : M.Triangle) (k : Fin 3)
    (U : Set Plane) (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ h : Plane ≃ₜ Plane,
      Set.EqOn h id Uᶜ ∧
        h '' (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
          segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) =
            segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) := by
  obtain ⟨g, hgfix, hgmove⟩ := M.exists_supported_triangle_push T k U hU hTU
  refine ⟨g.symm, ?_, ?_⟩
  · intro p hp
    have hgp : g p = p := hgfix hp
    exact g.symm_apply_eq.mpr hgp.symm
  · rw [← hgmove, Set.image_image]
    simp

end TriangleMesh

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FreeTriangleMove.lean ======

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ConeExtension.lean ======
section


/-!
# Coning a subdivided triangle boundary

This file contains the finite geometry used in Moise Chapter 5.  The central observation is
that radial segments from an interior point of a convex set meet only as dictated by their
endpoints on the frontier.  It is the face-to-face lemma behind the cone extension of a PL map
on a triangle boundary.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

open Filter
open scoped Pointwise _root_.Topology

/-- A nondegenerate plane triangle has infinitely many interior points. -/
theorem IsTriangle.infinite_interior {C : Set Plane} (hC : IsTriangle C) :
    (interior C).Infinite := by
  obtain ⟨p, hp, rfl⟩ := hC
  have hspan : affineSpan ℝ (Set.range p) = ⊤ :=
    (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [Plane])
  have hne : (interior (convexHull ℝ (Set.range p))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  obtain ⟨c, hc⟩ := hne
  have hp01 : p 0 ≠ p 1 := hp.injective.ne (by decide)
  let q := if p 0 = c then p 1 else p 0
  have hqc : q ≠ c := by
    dsimp [q]
    split_ifs with h
    · intro h1
      exact hp01 (h.trans h1.symm)
    · exact h
  have hqC : q ∈ convexHull ℝ (Set.range p) := by
    apply subset_convexHull ℝ
    dsimp [q]
    split_ifs <;> exact Set.mem_range_self _
  let m := midpoint ℝ c q
  have hmopen : m ∈ openSegment ℝ c q := midpoint_mem_openSegment c q
  have hm : m ∈ interior (convexHull ℝ (Set.range p)) :=
    (convex_convexHull ℝ (Set.range p)).openSegment_interior_self_subset_interior hc hqC hmopen
  have hmc : m ≠ c := by
    intro h
    have ht : (2 : ℝ)⁻¹ = 0 := by
      apply AffineMap.lineMap_injective ℝ hqc.symm
      simpa [m, midpoint] using h
    norm_num at ht
  exact (convex_convexHull ℝ (Set.range p)).interior.isPreconnected.infinite_of_nontrivial
    ⟨c, hc, m, hm, fun h => hmc h.symm⟩

theorem IsTriangle.convex {C : Set Plane} (hC : IsTriangle C) : Convex ℝ C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact convex_convexHull ℝ (Set.range p)

theorem IsTriangle.isCompact {C : Set Plane} (hC : IsTriangle C) : IsCompact C := by
  obtain ⟨p, -, rfl⟩ := hC
  exact (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)

theorem IsTriangle.frontier_nonempty {C : Set Plane} (hC : IsTriangle C) :
    (frontier C).Nonempty := by
  obtain ⟨p, -, rfl⟩ := hC
  apply nonempty_frontier_iff.mpr
  constructor
  · exact ⟨p 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  · intro h
    have hb := ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isBounded
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ Plane hb

/-- An interior cone point can be chosen away from any prescribed finite family of points. -/
theorem IsTriangle.exists_interior_not_mem_range {C : Set Plane} (hC : IsTriangle C)
    {ι : Type*} [Finite ι] (p : ι → Plane) :
    ∃ c ∈ interior C, c ∉ Set.range p := by
  exact hC.infinite_interior.exists_notMem_finite (Set.toFinite (Set.range p))

/-- Every point of a compact convex body lies on a radial segment from an interior point to the
frontier. -/
theorem exists_frontier_endpoint {S : Set Plane} (hS : Convex ℝ S) (hcompact : IsCompact S)
    {c x : Plane} (hc : c ∈ interior S) (hx : x ∈ S)
    (hfrontier : (frontier S).Nonempty) :
    ∃ y ∈ frontier S, x ∈ segment ℝ c y := by
  let T : Set Plane := (-c) +ᵥ S
  have hTconv : Convex ℝ T := hS.vadd (-c)
  have hTcompact : IsCompact T := hcompact.vadd (-c)
  have hzero : 0 ∈ interior T := by
    change 0 ∈ interior ((-c) +ᵥ S)
    rw [interior_vadd]
    exact ⟨c, hc, by simp⟩
  have hTnhds : T ∈ nhds 0 := mem_interior_iff_mem_nhds.mp hzero
  have hTabs : Absorbent ℝ T := absorbent_nhds_zero hTnhds
  have hTbounded : Bornology.IsVonNBounded ℝ T :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hTcompact.isBounded
  let v : Plane := x - c
  have hvT : v ∈ T := by
    exact ⟨x, hx, by simp [v, sub_eq_add_neg, add_comm]⟩
  by_cases hv : v = 0
  · obtain ⟨y, hy⟩ := hfrontier
    refine ⟨y, hy, ?_⟩
    have hxc : x = c := sub_eq_zero.mp hv
    rw [hxc]
    exact left_mem_segment ℝ c y
  · let g : ℝ := gauge T v
    have hgpos : 0 < g := (gauge_pos hTabs hTbounded).mpr hv
    have hgle : g ≤ 1 := gauge_le_one_of_mem hvT
    let y0 : Plane := g⁻¹ • v
    have hyGauge : gauge T y0 = 1 := by
      change gauge T (g⁻¹ • v) = 1
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgpos.le)]
      simp [g, hgpos.ne']
    have hy0 : y0 ∈ frontier T :=
      mem_frontier_of_gauge_eq_one hTconv (mem_of_mem_nhds hTnhds) hTabs hyGauge
    let y : Plane := c + y0
    have himage : (Homeomorph.addLeft c : Plane ≃ₜ Plane) '' T = S := by
      ext z
      simp only [Homeomorph.coe_addLeft, Set.mem_image, T, Set.mem_vadd_set]
      constructor
      · rintro ⟨w, ⟨q, hq, hqw⟩, rfl⟩
        simpa [← hqw] using hq
      · intro hz
        exact ⟨-c + z, ⟨z, hz, by simp⟩, by simp⟩
    have hy : y ∈ frontier S := by
      have hfront := (Homeomorph.addLeft c : Plane ≃ₜ Plane).image_frontier T
      rw [himage] at hfront
      rw [← hfront]
      exact ⟨y0, hy0, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [segment_eq_image_lineMap]
    refine ⟨g, ⟨hgpos.le, hgle⟩, ?_⟩
    simp [y, y0, v, AffineMap.lineMap_apply_module, g, hgpos.ne']
    module

/-- Two radial segments from an interior point of a convex set cannot share a non-central point
unless their frontier endpoints agree. -/
theorem eq_of_mem_segment_interior_frontier {S : Set Plane} (hS : Convex ℝ S)
    {c x y z : Plane} (hc : c ∈ interior S) (hx : x ∈ frontier S)
    (hy : y ∈ frontier S) (hzx : z ∈ segment ℝ c x) (hzy : z ∈ segment ℝ c y)
    (hzc : z ≠ c) : x = y := by
  have hcx : c ≠ x := by
    intro h
    subst x
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hx⟩
  have hcy : c ≠ y := by
    intro h
    subst y
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hy⟩
  have hzx' : Wbtw ℝ c z x := mem_segment_iff_wbtw.mp hzx
  have hzy' : Wbtw ℝ c z y := mem_segment_iff_wbtw.mp hzy
  have hzv : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have hxyRay : SameRay ℝ (x -ᵥ c) (y -ᵥ c) :=
    (hzx'.sameRay_vsub_left.symm.trans hzy'.sameRay_vsub_left fun hz =>
      (hzv hz).elim)
  rcases wbtw_total_of_sameRay_vsub_left hxyRay with hxy | hyx
  · by_contra hne
    have hsbtw : Sbtw ℝ c x y := ⟨hxy, hcx.symm, hne⟩
    have hxopen : x ∈ openSegment ℝ c y := by
      rw [openSegment_eq_image_lineMap]
      exact hsbtw.mem_image_Ioo
    have hxint : x ∈ interior S :=
      hS.openSegment_interior_closure_subset_interior hc (frontier_subset_closure hy) hxopen
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hxint, hx⟩
  · by_contra hne
    have hsbtw : Sbtw ℝ c y x := ⟨hyx, hcy.symm, fun h => hne h.symm⟩
    have hyopen : y ∈ openSegment ℝ c x := by
      rw [openSegment_eq_image_lineMap]
      exact hsbtw.mem_image_Ioo
    have hyint : y ∈ interior S :=
      hS.openSegment_interior_closure_subset_interior hc (frontier_subset_closure hx) hyopen
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hyint, hy⟩

/-- Coning preserves a face-to-face intersection when the base faces lie in the frontier of a
convex set and the cone point lies in its interior. -/
theorem convexHull_insert_inter_convexHull_insert {S A B : Set Plane}
    (hS : Convex ℝ S) (hA : A.Nonempty) (hB : B.Nonempty) {c : Plane}
    (hc : c ∈ interior S) (hAS : convexHull ℝ A ⊆ frontier S)
    (hBS : convexHull ℝ B ⊆ frontier S)
    (hface : convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B)) :
    convexHull ℝ (insert c A) ∩ convexHull ℝ (insert c B) =
      convexHull ℝ (insert c (A ∩ B)) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzA, hzB⟩
    rw [convexHull_insert hA, convexJoin_singleton_left] at hzA
    rw [convexHull_insert hB, convexJoin_singleton_left] at hzB
    simp only [Set.mem_iUnion] at hzA hzB
    obtain ⟨a, ha, hza⟩ := hzA
    obtain ⟨b, hb, hzb⟩ := hzB
    by_cases hzc : z = c
    · subst z
      exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · have hab : a = b := eq_of_mem_segment_interior_frontier hS hc
        (hAS ha) (hBS hb) hza hzb hzc
      have haInter : a ∈ convexHull ℝ (A ∩ B) := by
        rw [← hface]
        exact ⟨ha, hab ▸ hb⟩
      exact (convex_convexHull ℝ (insert c (A ∩ B))).segment_subset
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (convexHull_mono (Set.subset_insert c (A ∩ B)) haInter) hza
  · intro z hz
    have hleft : insert c (A ∩ B) ⊆ insert c A := by
      rintro x (rfl | ⟨hx, -⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hx
    have hright : insert c (A ∩ B) ⊆ insert c B := by
      rintro x (rfl | ⟨-, hx⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hx
    exact ⟨convexHull_mono hleft hz, convexHull_mono hright hz⟩

/-- The mixed cone/base face intersection used when exactly one face contains the cone point. -/
theorem convexHull_insert_inter_convexHull {S A B : Set Plane}
    (hS : Convex ℝ S) (hA : A.Nonempty) {c : Plane}
    (hc : c ∈ interior S) (hAS : convexHull ℝ A ⊆ frontier S)
    (hBS : convexHull ℝ B ⊆ frontier S)
    (hface : convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B)) :
    convexHull ℝ (insert c A) ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzA, hzB⟩
    rw [convexHull_insert hA, convexJoin_singleton_left] at hzA
    simp only [Set.mem_iUnion] at hzA
    obtain ⟨a, ha, hza⟩ := hzA
    have hzFrontier : z ∈ frontier S := hBS hzB
    have hzc : z ≠ c := by
      intro h
      subst z
      exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hzFrontier⟩
    have haz : a = z := eq_of_mem_segment_interior_frontier hS hc
      (hAS ha) hzFrontier hza (right_mem_segment ℝ c z) hzc
    rw [← hface]
    exact ⟨haz ▸ ha, hzB⟩
  · intro z hz
    have hzA : z ∈ convexHull ℝ A := convexHull_mono Set.inter_subset_left hz
    have hzB : z ∈ convexHull ℝ B := convexHull_mono Set.inter_subset_right hz
    exact ⟨convexHull_mono (Set.subset_insert c A) hzA, hzB⟩

/-- Cone/cone intersection, including the degenerate case where one base face is empty. -/
theorem convexHull_insert_inter_convexHull_insert' {S A B : Set Plane}
    (hS : Convex ℝ S) {c : Plane} (hc : c ∈ interior S)
    (hAS : convexHull ℝ A ⊆ frontier S) (hBS : convexHull ℝ B ⊆ frontier S)
    (hface : convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B)) :
    convexHull ℝ (insert c A) ∩ convexHull ℝ (insert c B) =
      convexHull ℝ (insert c (A ∩ B)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hcone : convexHull ℝ (insert c (∅ : Set Plane)) = {c} := by simp
    rw [hcone]
    simp only [Set.empty_inter, hcone]
    apply Set.Subset.antisymm
    · exact Set.inter_subset_left
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨rfl, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hcone : convexHull ℝ (insert c (∅ : Set Plane)) = {c} := by simp
    rw [hcone]
    simp only [Set.inter_empty, hcone]
    apply Set.Subset.antisymm
    · exact Set.inter_subset_right
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact ⟨subset_convexHull ℝ _ (Set.mem_insert _ _), rfl⟩
  exact convexHull_insert_inter_convexHull_insert hS hA hB hc hAS hBS hface

/-- Cone/base intersection, including an empty cone base. -/
theorem convexHull_insert_inter_convexHull' {S A B : Set Plane}
    (hS : Convex ℝ S) {c : Plane} (hc : c ∈ interior S)
    (hAS : convexHull ℝ A ⊆ frontier S) (hBS : convexHull ℝ B ⊆ frontier S)
    (hface : convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B)) :
    convexHull ℝ (insert c A) ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hcone : convexHull ℝ (insert c (∅ : Set Plane)) = {c} := by simp
    rw [hcone]
    simp only [Set.empty_inter, convexHull_empty]
    ext z
    constructor
    · rintro ⟨hz, hzB⟩
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hBS hzB⟩
    · simp
  exact convexHull_insert_inter_convexHull hS hA hc hAS hBS hface

/-- An interior point and the endpoints of a nondegenerate frontier segment are not collinear. -/
theorem not_collinear_interior_frontier_segment {S : Set Plane} (hS : Convex ℝ S)
    {c a b : Plane} (hc : c ∈ interior S) (ha : a ∈ frontier S)
    (hb : b ∈ frontier S) (hab : a ≠ b) (hsegment : segment ℝ a b ⊆ frontier S) :
    ¬Collinear ℝ ({c, a, b} : Set Plane) := by
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with hcab | habc | hcba
  · have hac : a ≠ c := by
      intro h
      subst a
      exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, ha⟩
    have hs : Sbtw ℝ c a b := ⟨hcab, hac, hab⟩
    have haOpen : a ∈ openSegment ℝ c b := by
      rw [openSegment_eq_image_lineMap]
      exact hs.mem_image_Ioo
    have haInt := hS.openSegment_interior_closure_subset_interior hc
      (frontier_subset_closure hb) haOpen
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨haInt, ha⟩
  · have hba : b ≠ a := hab.symm
    have hbc : b ≠ c := by
      intro h
      subst b
      exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hb⟩
    have hs : Sbtw ℝ a b c := ⟨habc, hba, hbc⟩
    have hbOpen : b ∈ openSegment ℝ a c := by
      rw [openSegment_eq_image_lineMap]
      exact hs.mem_image_Ioo
    have hbInt := hS.openSegment_closure_interior_subset_interior
      (frontier_subset_closure ha) hc hbOpen
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hbInt, hb⟩
  · have hcFrontier : c ∈ frontier S := hsegment (Wbtw.mem_segment hcba.symm)
    exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, hcFrontier⟩

/-- Adding an interior cone point to at most two affinely independent frontier vertices preserves
affine independence. -/
theorem affineIndependent_insert_interior_of_card_le_two {S : Set Plane} (hS : Convex ℝ S)
    {A : Finset Plane} (hAcard : A.card ≤ 2)
    (hAI : AffineIndependent ℝ ((↑) : A → Plane))
    (hAS : convexHull ℝ (A : Set Plane) ⊆ frontier S) {c : Plane}
    (hc : c ∈ interior S) :
    AffineIndependent ℝ ((↑) : ↥(insert c A) → Plane) := by
  interval_cases hcard : A.card
  · have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
    subst A
    simp only [Finset.insert_empty]
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have haFrontier : a ∈ frontier S := by
      apply hAS
      simpa only [Finset.coe_singleton] using
        subset_convexHull ℝ ({a} : Set Plane) (Set.mem_singleton a)
    have hca : c ≠ a := by
      intro h
      subst a
      exact (disjoint_interior_frontier (s := S)).le_bot ⟨hc, haFrontier⟩
    have hpair : AffineIndependent ℝ ![c, a] := affineIndependent_of_ne (k := ℝ) hca
    apply affineIndependent_finset_coe hpair
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have haFrontier : a ∈ frontier S := by
      apply hAS
      exact subset_convexHull ℝ (↑({a, b} : Finset Plane) : Set Plane) (by simp)
    have hbFrontier : b ∈ frontier S := by
      apply hAS
      exact subset_convexHull ℝ (↑({a, b} : Finset Plane) : Set Plane) (by simp)
    have hsegment : segment ℝ a b ⊆ frontier S := by
      simpa [convexHull_pair] using hAS
    have htriple : AffineIndependent ℝ ![c, a, b] :=
      affineIndependent_iff_not_collinear_set.mpr
        (not_collinear_interior_frontier_segment hS hc haFrontier hbFrontier hab hsegment)
    apply affineIndependent_finset_coe htriple
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

namespace PlaneComplex

variable (K : PlaneComplex)

/-- Vertices which actually occur in the geometric support.  Passing to this subtype removes
irrelevant vertices that a `PlaneComplex` is allowed to carry. -/
abbrev ActiveVertex := {v : K.Vertex // K.position v ∈ K.support}

noncomputable instance activeVertexFintype : Fintype K.ActiveVertex := Fintype.ofFinite _

/-- The `activeEmbedding` declaration. -/
def activeEmbedding : K.ActiveVertex ↪ K.Vertex := Function.Embedding.subtype _

/-- The `activeSimplexes` declaration. -/
noncomputable def activeSimplexes : Finset (Finset K.ActiveVertex) :=
  Finset.univ.filter fun s => s.map K.activeEmbedding ∈ K.simplexes

@[simp] theorem mem_activeSimplexes {s : Finset K.ActiveVertex} :
    s ∈ K.activeSimplexes ↔ s.map K.activeEmbedding ∈ K.simplexes := by
  simp [activeSimplexes]

theorem active_position_image (s : Finset K.ActiveVertex) :
    (fun v : K.ActiveVertex => K.position v.1) '' (s : Set K.ActiveVertex) =
      K.position '' ((s.map K.activeEmbedding : Finset K.Vertex) : Set K.Vertex) := by
  ext x
  simp [activeEmbedding]

/-- Delete all unused vertices without changing the support or any face geometry. -/
noncomputable def active : PlaneComplex where
  Vertex := K.ActiveVertex
  position := fun v => K.position v.1
  position_injective := fun v w h => Subtype.ext (K.position_injective h)
  simplexes := K.activeSimplexes
  nonempty_of_mem := by
    intro s hs
    have hne := K.nonempty_of_mem _ (K.mem_activeSimplexes.mp hs)
    simpa using hne
  card_le_three := by
    intro s hs
    rw [← Finset.card_map K.activeEmbedding]
    exact K.card_le_three _ (K.mem_activeSimplexes.mp hs)
  down_closed := by
    intro s hs t hts htne
    apply K.mem_activeSimplexes.mpr
    apply K.down_closed _ (K.mem_activeSimplexes.mp hs)
    · exact Finset.map_subset_map.mpr hts
    · simpa using htne
  affineIndependent := by
    intro s hs
    have h := K.affineIndependent (s.map K.activeEmbedding) (K.mem_activeSimplexes.mp hs)
    let e : s ↪ (s.map K.activeEmbedding) :=
      { toFun := fun v => ⟨v.1.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        inj' := by
          intro v w hvw
          have hval : v.1.1 = w.1.1 :=
            congrArg (fun q : (s.map K.activeEmbedding) => q.1) hvw
          exact Subtype.ext (Subtype.ext hval) }
    exact h.comp_embedding e
  face_inter := by
    intro s hs t ht
    have h := K.face_inter (s.map K.activeEmbedding) (K.mem_activeSimplexes.mp hs)
      (t.map K.activeEmbedding) (K.mem_activeSimplexes.mp ht)
    rw [← Finset.map_inter] at h
    simpa only [K.active_position_image] using h

theorem active_cellCarrier (s : Finset K.ActiveVertex) :
    (active K).cellCarrier s = K.cellCarrier (s.map K.activeEmbedding) := by
  exact congrArg (convexHull ℝ) (K.active_position_image s)

theorem active_support : (active K).support = K.support := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [PlaneComplex.support] at hx ⊢
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s.map K.activeEmbedding, K.mem_activeSimplexes.mp hs,
      (K.active_cellCarrier s).le hxs⟩
  · intro x hx
    rw [PlaneComplex.support] at hx ⊢
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    let t : Finset K.ActiveVertex := Finset.univ.filter fun v => v.1 ∈ s
    have hmap : t.map K.activeEmbedding = s := by
      apply Finset.Subset.antisymm
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hw).2
      · intro v hv
        have hvCarrier : K.position v ∈ K.cellCarrier s :=
          subset_convexHull ℝ _ ⟨v, hv, rfl⟩
        let w : K.ActiveVertex := ⟨v, K.cellCarrier_subset_support hs hvCarrier⟩
        exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have ht : t ∈ K.activeSimplexes := K.mem_activeSimplexes.mpr (hmap ▸ hs)
    refine ⟨t, ht, ?_⟩
    rw [K.active_cellCarrier, hmap]
    exact hxs

/-- Removing unused vertices preserves purity of a two-dimensional complex. -/
theorem IsPure2.active (hpure : K.IsPure2) : (active K).IsPure2 := by
  intro s hs
  obtain ⟨t, ht, hst, htcard⟩ := hpure (s.map K.activeEmbedding)
    (K.mem_activeSimplexes.mp hs)
  let t' := (Finset.univ : Finset K.ActiveVertex).filter fun v => v.1 ∈ t
  have hmap : t'.map K.activeEmbedding = t := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro v hv
      have hvCarrier : K.position v ∈ K.cellCarrier t :=
        subset_convexHull ℝ _ ⟨v, hv, rfl⟩
      let w : K.ActiveVertex := ⟨v, K.cellCarrier_subset_support ht hvCarrier⟩
      exact Finset.mem_map.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  refine ⟨t', K.mem_activeSimplexes.mpr (hmap ▸ ht), ?_, ?_⟩
  · intro v hv
    have hvmap : K.activeEmbedding v ∈ t :=
      hst (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvmap⟩
  · have hcardmap : (t'.map K.activeEmbedding).card = t'.card :=
      Finset.card_map K.activeEmbedding
    rw [hmap, htcard] at hcardmap
    exact hcardmap.symm

/-- A plane complex supported on the frontier of a closed set has no two-dimensional face. -/
theorem card_le_two_of_support_eq_frontier {S : Set Plane} (hSclosed : IsClosed S)
    (hsupport : K.support = frontier S) {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    s.card ≤ 2 := by
  by_contra hnot
  have hcard : s.card = 3 := by
    have hle := K.card_le_three s hs
    omega
  have hspan : affineSpan ℝ (Set.range (fun v : s => K.position v)) = ⊤ :=
    ((K.affineIndependent s hs).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
      simp [hcard, Plane])
  have hne : (interior (K.cellCarrier s)).Nonempty := by
    rw [PlaneComplex.cellCarrier]
    have himage : Set.range (fun v : s => K.position v) =
        K.position '' (s : Set K.Vertex) := by
      ext x
      simp
    rw [← himage]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have hsubset : interior (K.cellCarrier s) ⊆ interior (frontier S) :=
    interior_mono ((K.cellCarrier_subset_support hs).trans_eq hsupport)
  rw [interior_frontier hSclosed] at hsubset
  exact hne.not_subset_empty hsubset

theorem active_subdivides_left {L K : PlaneComplex} (h : L.Subdivides K) :
    (active L).Subdivides K := by
  constructor
  · rw [L.active_support, h.1]
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h.2 (s.map L.activeEmbedding) (L.mem_activeSimplexes.mp hs)
    exact ⟨t, ht, (L.active_cellCarrier s).le.trans hst⟩

/-- Vertices which occur in at least one abstract face.  Unlike `ActiveVertex`, this removes a
vertex whose geometric position happens to lie in the support without being part of any face. -/
abbrev UsedVertex := {v : K.Vertex // ∃ s ∈ K.simplexes, v ∈ s}

noncomputable instance usedVertexFintype : Fintype K.UsedVertex := Fintype.ofFinite _

/-- The `usedEmbedding` declaration. -/
def usedEmbedding : K.UsedVertex ↪ K.Vertex := Function.Embedding.subtype _

/-- The `usedSimplexes` declaration. -/
noncomputable def usedSimplexes : Finset (Finset K.UsedVertex) :=
  Finset.univ.filter fun s => s.map K.usedEmbedding ∈ K.simplexes

@[simp] theorem mem_usedSimplexes {s : Finset K.UsedVertex} :
    s ∈ K.usedSimplexes ↔ s.map K.usedEmbedding ∈ K.simplexes := by
  simp [usedSimplexes]

theorem used_position_image (s : Finset K.UsedVertex) :
    (fun v : K.UsedVertex => K.position v.1) '' (s : Set K.UsedVertex) =
      K.position '' ((s.map K.usedEmbedding : Finset K.Vertex) : Set K.Vertex) := by
  ext x
  simp [usedEmbedding]

/-- Delete vertices unused by every face, without changing the represented complex. -/
noncomputable def used : PlaneComplex where
  Vertex := K.UsedVertex
  position := fun v => K.position v.1
  position_injective := fun v w h => Subtype.ext (K.position_injective h)
  simplexes := K.usedSimplexes
  nonempty_of_mem := by
    intro s hs
    have hne := K.nonempty_of_mem _ (K.mem_usedSimplexes.mp hs)
    simpa using hne
  card_le_three := by
    intro s hs
    rw [← Finset.card_map K.usedEmbedding]
    exact K.card_le_three _ (K.mem_usedSimplexes.mp hs)
  down_closed := by
    intro s hs t hts htne
    apply K.mem_usedSimplexes.mpr
    apply K.down_closed _ (K.mem_usedSimplexes.mp hs)
    · exact Finset.map_subset_map.mpr hts
    · simpa using htne
  affineIndependent := by
    intro s hs
    have h := K.affineIndependent (s.map K.usedEmbedding) (K.mem_usedSimplexes.mp hs)
    let e : s ↪ (s.map K.usedEmbedding) :=
      { toFun := fun v => ⟨v.1.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        inj' := by
          intro v w hvw
          have hval : v.1.1 = w.1.1 := congrArg (fun q => q.1) hvw
          exact Subtype.ext (Subtype.ext hval) }
    exact h.comp_embedding e
  face_inter := by
    intro s hs t ht
    have h := K.face_inter (s.map K.usedEmbedding) (K.mem_usedSimplexes.mp hs)
      (t.map K.usedEmbedding) (K.mem_usedSimplexes.mp ht)
    rw [← Finset.map_inter] at h
    simpa only [K.used_position_image] using h

theorem used_cellCarrier (s : Finset K.UsedVertex) :
    (used K).cellCarrier s = K.cellCarrier (s.map K.usedEmbedding) := by
  exact congrArg (convexHull ℝ) (K.used_position_image s)

theorem used_support : (used K).support = K.support := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [PlaneComplex.support] at hx ⊢
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s.map K.usedEmbedding, K.mem_usedSimplexes.mp hs,
      (K.used_cellCarrier s).le hxs⟩
  · intro x hx
    rw [PlaneComplex.support] at hx ⊢
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    let t : Finset K.UsedVertex := Finset.univ.filter fun v => v.1 ∈ s
    have hmap : t.map K.usedEmbedding = s := by
      apply Finset.Subset.antisymm
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
        exact (Finset.mem_filter.mp hw).2
      · intro v hv
        let w : K.UsedVertex := ⟨v, s, hs, hv⟩
        exact Finset.mem_map.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have ht : t ∈ K.usedSimplexes := K.mem_usedSimplexes.mpr (hmap ▸ hs)
    refine ⟨t, ht, ?_⟩
    rw [K.used_cellCarrier, hmap]
    exact hxs

theorem used_vertex_face (v : K.UsedVertex) :
    ({v} : Finset (used K).Vertex) ∈ (used K).simplexes := by
  apply K.mem_usedSimplexes.mpr
  obtain ⟨s, hs, hvs⟩ := v.2
  apply K.down_closed s hs {v.1}
  · simpa [usedEmbedding] using hvs
  · exact Finset.singleton_nonempty _

/-- Every face of a complex is represented by an identical geometric face after unused vertices
are removed. -/
theorem exists_used_face_eq (s : Finset K.Vertex) (hs : s ∈ K.simplexes) :
    ∃ t : Finset (used K).Vertex, t ∈ (used K).simplexes ∧
      t.map K.usedEmbedding = s ∧ (used K).cellCarrier t = K.cellCarrier s := by
  classical
  let t : Finset K.UsedVertex := Finset.univ.filter fun v => v.1 ∈ s
  have hmap : t.map K.usedEmbedding = s := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro v hv
      let w : K.UsedVertex := ⟨v, s, hs, hv⟩
      exact Finset.mem_map.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  refine ⟨t, K.mem_usedSimplexes.mpr (hmap ▸ hs), hmap, ?_⟩
  rw [K.used_cellCarrier, hmap]

/-- Removing vertices unused by every face preserves two-dimensional purity. -/
theorem IsPure2.used (hpure : K.IsPure2) : (used K).IsPure2 := by
  intro s hs
  obtain ⟨t, ht, hst, htcard⟩ := hpure (s.map K.usedEmbedding)
    (K.mem_usedSimplexes.mp hs)
  let t' : Finset K.UsedVertex := Finset.univ.filter fun v => v.1 ∈ t
  have hmap : t'.map K.usedEmbedding = t := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro v hv
      let w : K.UsedVertex := ⟨v, t, ht, hv⟩
      exact Finset.mem_map.mpr
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  refine ⟨t', K.mem_usedSimplexes.mpr (hmap ▸ ht), ?_, ?_⟩
  · intro v hv
    have hvmap : K.usedEmbedding v ∈ t :=
      hst (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvmap⟩
  · have hcardmap : (t'.map K.usedEmbedding).card = t'.card :=
      Finset.card_map K.usedEmbedding
    rw [hmap, htcard] at hcardmap
    exact hcardmap.symm

theorem used_subdivides_left {L K : PlaneComplex} (h : L.Subdivides K) :
    (used L).Subdivides K := by
  constructor
  · rw [L.used_support, h.1]
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h.2 (s.map L.usedEmbedding) (L.mem_usedSimplexes.mp hs)
    exact ⟨t, ht, (L.used_cellCarrier s).le.trans hst⟩

/-- Values prescribed on an affinely independent family extend to an affine map of the plane. -/
theorem exists_affineMap_eqOn_affineIndependent {ι : Type*} [Nonempty ι]
    (p q : ι → Plane) (hp : AffineIndependent ℝ p) :
    ∃ g : Plane →ᵃ[ℝ] Plane, ∀ i, g (p i) = q i := by
  classical
  let e : ι ≃ Set.range p := Equiv.ofBijective
    (fun i => ⟨p i, Set.mem_range_self i⟩)
    ⟨fun i j h => hp.injective (congrArg Subtype.val h), by
      rintro ⟨x, i, rfl⟩
      exact ⟨i, rfl⟩⟩
  have hRange : AffineIndependent ℝ ((↑) : Set.range p → Plane) := by
    apply (affineIndependent_equiv e).mp
    exact hp
  obtain ⟨T, hsub, hTI, hspan⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top hRange
  let b : AffineBasis T ℝ Plane :=
    ⟨((↑) : T → Plane), hTI, by
      have hrange : Set.range ((↑) : T → Plane) = T := by ext x; simp
      rw [hrange]
      exact hspan⟩
  let embed : ι → T := fun i => ⟨p i, hsub (Set.mem_range_self i)⟩
  let Q : T → Plane := fun z =>
    if hz : (z : Plane) ∈ Set.range p then q (e.symm ⟨z, hz⟩) else 0
  let i0 : T := embed (Classical.choice inferInstance)
  let l : Plane →ₗ[ℝ] Plane :=
    (b.basisOf i0).constr ℝ (fun j => Q j - Q i0)
  let g : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => l (x - b i0) + Q i0
      linear := l
      map_vadd' := by
        intro x v
        simp only [vadd_eq_add, map_add, map_sub]
        module }
  have hgBasis (i : T) : g (b i) = Q i := by
    by_cases hi : i = i0
    · subst i
      simp [g]
    · let j : {j : T // j ≠ i0} := ⟨i, hi⟩
      change l (b i - b i0) + Q i0 = Q i
      have hl : l (b i - b i0) = Q i - Q i0 := by
        have hbasis : (b.basisOf i0) j = b i - b i0 := by
          exact b.basisOf_apply i0 j
        rw [← hbasis]
        rw [Module.Basis.constr_basis]
      rw [hl]
      abel
  refine ⟨g, fun i => ?_⟩
  have hb : b (embed i) = p i := rfl
  rw [← hb, hgBasis]
  simp only [Q, embed, dite_eq_left (Set.mem_range_self i)]
  exact congrArg q (e.symm_apply_apply i)

/-- Map a one-dimensional complex by a function affine on every face and injective on its
support. -/
noncomputable def mapGraph (f : Plane → Plane)
    (hvertex : ∀ v, K.position v ∈ K.support)
    (hinj : Set.InjOn f K.support)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) : PlaneComplex where
  Vertex := K.Vertex
  position := f ∘ K.position
  position_injective := fun v w h => K.position_injective
    (hinj (hvertex v) (hvertex w) h)
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := fun s hs => (hgraph s hs).trans (by omega)
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    let A : Finset Plane := s.image (f ∘ K.position)
    have hAcard : A.card ≤ 2 := by
      rw [Finset.card_image_of_injective]
      · exact hgraph s hs
      · intro v w h
        exact K.position_injective (hinj (hvertex v) (hvertex w) h)
    have hAI := affineIndependent_finset_of_card_le_two A hAcard
    let e : s ↪ A :=
      { toFun := fun v => ⟨f (K.position v), Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩
        inj' := by
          intro v w hvw
          have hval : f (K.position v.1) = f (K.position w.1) :=
            congrArg (fun q : A => q.1) hvw
          exact Subtype.ext (K.position_injective
            (hinj (hvertex v.1) (hvertex w.1) hval)) }
    exact hAI.comp_embedding e
  face_inter := by
    intro s hs t ht
    have hcarrier (u : Finset K.Vertex) (hu : u ∈ K.simplexes) :
        convexHull ℝ ((f ∘ K.position) '' (u : Set K.Vertex)) =
          f '' K.cellCarrier u := by
      rw [Set.image_comp]
      exact IsAffineOn.image_convexHull (haffine u hu)
    rw [hcarrier s hs, hcarrier t ht]
    rw [← hinj.image_inter (K.cellCarrier_subset_support hs)
      (K.cellCarrier_subset_support ht)]
    have hface : K.cellCarrier s ∩ K.cellCarrier t = K.cellCarrier (s ∩ t) := by
      simpa [PlaneComplex.cellCarrier] using K.face_inter s hs t ht
    rw [hface]
    by_cases hne : (s ∩ t).Nonempty
    · exact (hcarrier (s ∩ t) (K.down_closed s hs _ Finset.inter_subset_left hne)).symm
    · have hempty : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, PlaneComplex.cellCarrier]

theorem mapGraph_cellCarrier (f : Plane → Plane)
    (hvertex : ∀ v, K.position v ∈ K.support) (hinj : Set.InjOn f K.support)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    (K.mapGraph f hvertex hinj hgraph haffine).cellCarrier s = f '' K.cellCarrier s := by
  change convexHull ℝ ((f ∘ K.position) '' (s : Set K.Vertex)) = _
  rw [Set.image_comp]
  exact IsAffineOn.image_convexHull (haffine s hs)

theorem mapGraph_support (f : Plane → Plane)
    (hvertex : ∀ v, K.position v ∈ K.support) (hinj : Set.InjOn f K.support)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s)) :
    (K.mapGraph f hvertex hinj hgraph haffine).support = f '' K.support := by
  rw [PlaneComplex.support, PlaneComplex.support]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hxs⟩
    rw [K.mapGraph_cellCarrier f hvertex hinj hgraph haffine hs] at hxs
    obtain ⟨y, hy, rfl⟩ := hxs
    exact ⟨y, ⟨s, hs, hy⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, hy⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [K.mapGraph_cellCarrier f hvertex hinj hgraph haffine hs]
    exact ⟨y, hy, rfl⟩

theorem mapGraph_baryEval_eq (f : Plane → Plane)
    (hvertex : ∀ v, K.position v ∈ K.support) (hinj : Set.InjOn f K.support)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (haffine : ∀ s ∈ K.simplexes, IsAffineOn f (K.cellCarrier s))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) {z : K.Vertex → ℝ}
    (hzsupp : ∀ v ∉ s, z v = 0) (hz0 : ∀ v, 0 ≤ z v)
    (hzsum : ∑ v, z v = 1) :
    (K.mapGraph f hvertex hinj hgraph haffine).baryEval z = f (K.baryEval z) := by
  obtain ⟨g, hfg⟩ := haffine s hs
  have hsum : ∑ v ∈ s, z v = 1 := by
    rw [← K.sum_eq_sum_of_support hzsupp]
    exact hzsum
  have hsource : K.baryEval z = s.affineCombination ℝ K.position z := by
    rw [s.affineCombination_eq_linear_combination K.position z hsum]
    exact K.baryEval_eq_sum_of_support hzsupp
  have htarget : (K.mapGraph f hvertex hinj hgraph haffine).baryEval z =
      s.affineCombination ℝ (f ∘ K.position) z := by
    rw [s.affineCombination_eq_linear_combination (f ∘ K.position) z hsum]
    change (∑ v, z v • f (K.position v)) = ∑ v ∈ s, z v • f (K.position v)
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun v _ hv => by rw [hzsupp v hv, zero_smul])).symm
  rw [htarget, hsource]
  have hfgSource : f (s.affineCombination ℝ K.position z) =
      g (s.affineCombination ℝ K.position z) := by
    rw [← hsource]
    exact hfg (K.baryEval_mem_cellCarrier hzsupp hz0 hzsum)
  rw [hfgSource, s.map_affineCombination K.position z hsum g]
  have hfg' : ∀ v ∈ s, f (K.position v) = g (K.position v) := by
    intro v hv
    exact hfg (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
  have hcomb : s.affineCombination ℝ (f ∘ K.position) z =
      s.affineCombination ℝ (g ∘ K.position) z := by
    apply Finset.affineCombination_congr s (fun _ _ => rfl)
    intro v hv
    exact hfg' v hv
  rw [hcomb]

/-- The canonical barycentric homeomorphism using all simplexes, with no purity hypothesis. -/
noncomputable def realizationHomeomorphAll :
    GeometricRealization K.Vertex K.simplexes ≃ₜ K.support := by
  classical
  have hmem : ∀ x : GeometricRealization K.Vertex K.simplexes,
      K.baryEval x.1 ∈ K.support := by
    rintro ⟨x, ⟨h0, h1⟩, t, ht, hsupp⟩
    exact Set.mem_biUnion ht (K.baryEval_mem_cellCarrier hsupp h0 h1)
  let phi : GeometricRealization K.Vertex K.simplexes → K.support :=
    fun x => ⟨K.baryEval x.1, hmem x⟩
  have hcont : Continuous phi :=
    Continuous.subtype_mk (K.continuous_baryEval.comp continuous_subtype_val) _
  have hinj : Function.Injective phi := by
    rintro ⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩ ⟨y, ⟨hy0, hy1⟩, u, hu, hysupp⟩ heq
    have heval : K.baryEval x = K.baryEval y := congrArg Subtype.val heq
    have hpx := K.baryEval_mem_cellCarrier hxsupp hx0 hx1
    have hpy := K.baryEval_mem_cellCarrier hysupp hy0 hy1
    have hpint : K.baryEval x ∈ K.cellCarrier (t ∩ u) := by
      have hfi := K.face_inter t ht u hu
      have hp : K.baryEval x ∈ K.cellCarrier t ∩ K.cellCarrier u :=
        ⟨hpx, by rw [heval]; exact hpy⟩
      change K.baryEval x ∈ convexHull ℝ (K.position '' (t : Set K.Vertex)) ∩
        convexHull ℝ (K.position '' (u : Set K.Vertex)) at hp
      rw [hfi] at hp
      exact hp
    obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hpint
    have hzt : ∀ v ∉ t, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_left hmem)
    have hzu : ∀ v ∉ u, z v = 0 := fun v hv =>
      hzsupp v fun hmem => hv (Finset.mem_of_mem_inter_right hmem)
    have hxz : x = z := K.baryEval_injOn_face ht hxsupp hzt hx1 hz1 (by rw [hzeval])
    have hyz : y = z := K.baryEval_injOn_face hu hysupp hzu hy1 hz1
      (by rw [hzeval, ← heval])
    exact Subtype.ext (hxz.trans hyz.symm)
  have hsurj : Function.Surjective phi := by
    rintro ⟨p, hp⟩
    rw [PlaneComplex.support, Set.mem_iUnion₂] at hp
    obtain ⟨t, ht, hpt⟩ := hp
    obtain ⟨x, hxsupp, hx0, hx1, hxeval⟩ := K.exists_weights_of_mem_cellCarrier hpt
    exact ⟨⟨x, ⟨hx0, hx1⟩, t, ht, hxsupp⟩, Subtype.ext hxeval⟩
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective phi ⟨hinj, hsurj⟩) hcont

@[simp] theorem realizationHomeomorphAll_apply
    (x : GeometricRealization K.Vertex K.simplexes) :
    (K.realizationHomeomorphAll x).1 = K.baryEval x.1 := rfl

/-- Reposition a plane complex while retaining its abstract simplexes. -/
noncomputable def reposition (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    PlaneComplex where
  Vertex := K.Vertex
  position := position'
  position_injective := hinj
  simplexes := K.simplexes
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := haff
  face_inter := hface

/-- Preserve barycentric coordinates under a repositioning of a complex. -/
noncomputable def repositionHomeomorphAll (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    K.support ≃ₜ (K.reposition position' hinj haff hface).support :=
  K.realizationHomeomorphAll.symm.trans
    (K.reposition position' hinj haff hface).realizationHomeomorphAll

/-- The ambient function underlying barycentric repositioning, set to zero off the source
support. -/
noncomputable def repositionMap (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    Plane → Plane := by
  classical
  exact fun x =>
    if hx : x ∈ K.support then
      (K.repositionHomeomorphAll position' hinj haff hface ⟨x, hx⟩).1
    else 0

theorem repositionMap_apply_realization (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    (x : GeometricRealization K.Vertex K.simplexes) :
    K.repositionMap position' hinj haff hface (K.baryEval x.1) =
      (K.reposition position' hinj haff hface).baryEval x.1 := by
  have hxmem : K.baryEval x.1 ∈ K.support :=
    (K.realizationHomeomorphAll x).2
  simp only [repositionMap, dite_eq_left hxmem, repositionHomeomorphAll]
  change ((K.reposition position' hinj haff hface).realizationHomeomorphAll
    (K.realizationHomeomorphAll.symm ⟨K.baryEval x.1, hxmem⟩)).1 = _
  have heq : K.realizationHomeomorphAll.symm ⟨K.baryEval x.1, hxmem⟩ = x := by
    apply K.realizationHomeomorphAll.injective
    apply Subtype.ext
    simp
  rw [heq]
  rfl

/-- Barycentric repositioning sends every vertex which occurs as a zero-face to its prescribed
new position. -/
theorem repositionMap_position (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    (v : K.Vertex) (hv : ({v} : Finset K.Vertex) ∈ K.simplexes) :
    K.repositionMap position' hinj haff hface (K.position v) = position' v := by
  classical
  let w : K.Vertex → ℝ := fun u => if u = v then 1 else 0
  have hw0 : ∀ u, 0 ≤ w u := by intro u; simp only [w]; split <;> positivity
  have hw1 : ∑ u, w u = 1 := by simp [w]
  have hwsupp : ∀ u ∉ ({v} : Finset K.Vertex), w u = 0 := by
    intro u hu
    simp only [Finset.mem_singleton] at hu
    simp [w, hu]
  let x : GeometricRealization K.Vertex K.simplexes :=
    ⟨w, ⟨hw0, hw1⟩, {v}, hv, hwsupp⟩
  have hsource : K.baryEval w = K.position v := by
    simp [PlaneComplex.baryEval, w]
  have htarget : (K.reposition position' hinj haff hface).baryEval w = position' v := by
    simp only [PlaneComplex.baryEval, PlaneComplex.reposition, w, ite_smul,
      one_smul, zero_smul]
    exact @Fintype.sum_ite_eq' K.Vertex Plane _
      (K.reposition position' hinj haff hface).vertexFintype K.vertexDecidableEq
      v position'
  rw [← hsource, K.repositionMap_apply_realization position' hinj haff hface x,
    htarget]

/-- Barycentric repositioning is affine on each original face. -/
theorem repositionMap_affineOn_face (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    {s : Finset K.Vertex} (hs : s ∈ K.simplexes) :
    IsAffineOn (K.repositionMap position' hinj haff hface) (K.cellCarrier s) := by
  classical
  have hsne := K.nonempty_of_mem s hs
  let : Nonempty s := ⟨⟨hsne.choose, hsne.choose_spec⟩⟩
  let p : s → Plane := fun v => K.position v
  let q : s → Plane := fun v => position' v
  obtain ⟨g, hg⟩ := exists_affineMap_eqOn_affineIndependent p q (K.affineIndependent s hs)
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hx
  let xr : GeometricRealization K.Vertex K.simplexes :=
    ⟨z, ⟨hz0, hz1⟩, s, hs, hzsupp⟩
  have hmap : K.repositionMap position' hinj haff hface x =
      (K.reposition position' hinj haff hface).baryEval z := by
    rw [← hzeval]
    exact K.repositionMap_apply_realization position' hinj haff hface xr
  rw [hmap]
  have hsum : ∑ v ∈ s, z v = 1 := by
    rw [← K.sum_eq_sum_of_support hzsupp]
    exact hz1
  have hxcomb : s.affineCombination ℝ K.position z = x := by
    rw [s.affineCombination_eq_linear_combination K.position z hsum]
    exact (K.baryEval_eq_sum_of_support hzsupp).symm.trans hzeval
  rw [← hxcomb, s.map_affineCombination K.position z hsum g]
  have htarget : (K.reposition position' hinj haff hface).baryEval z =
      s.affineCombination ℝ position' z := by
    rw [s.affineCombination_eq_linear_combination position' z hsum]
    change (∑ v, z v • position' v) = ∑ v ∈ s, z v • position' v
    exact (Finset.sum_subset (Finset.subset_univ s)
      (fun v _ hv => by rw [hzsupp v hv, zero_smul])).symm
  rw [htarget]
  change s.affineCombination ℝ position' z =
    s.affineCombination ℝ (g ∘ K.position) z
  apply Finset.affineCombination_congr s (fun _ _ => rfl)
  intro v hv
  exact (hg ⟨v, hv⟩).symm

/-- Barycentric repositioning is PL on the original complex. -/
theorem repositionMap_isPL (position' : K.Vertex → Plane)
    (hinj : Function.Injective position')
    (haff : ∀ s ∈ K.simplexes, AffineIndependent ℝ fun v : s => position' v)
    (hface : ∀ s ∈ K.simplexes, ∀ t ∈ K.simplexes,
      convexHull ℝ (position' '' (s : Set K.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set K.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex))) :
    IsPLOn K (K.repositionMap position' hinj haff hface) := by
  refine ⟨K, PlaneComplex.Subdivides.refl K, ?_⟩
  intro s hs
  exact K.repositionMap_affineOn_face position' hinj haff hface hs

/-- Vertex positions for the cone on `K`, with `none` as the cone vertex. -/
def conePosition (c : Plane) : Option K.Vertex → Plane
  | none => c
  | some v => K.position v

/-- The `coneWeights` declaration. -/
def coneWeights (z : K.Vertex → ℝ) : Option K.Vertex → ℝ
  | none => 0
  | some v => z v

@[simp] theorem coneWeights_none (z : K.Vertex → ℝ) : K.coneWeights z none = 0 := rfl

@[simp] theorem coneWeights_some (z : K.Vertex → ℝ) (v : K.Vertex) :
    K.coneWeights z (some v) = z v := rfl

theorem sum_coneWeights (z : K.Vertex → ℝ) :
    ∑ v, K.coneWeights z v = ∑ v, z v := by
  simp

/-- Lift a base face to the non-cone vertices. -/
def liftFace (s : Finset K.Vertex) : Finset (Option K.Vertex) :=
  s.map Function.Embedding.some

/-- Remove the cone vertex from a cone face. -/
def baseFace (t : Finset (Option K.Vertex)) : Finset K.Vertex :=
  t.filterMap id (by
    intro a a' b ha ha'
    simpa only [id_eq, Option.mem_def] using ha.trans ha'.symm)

@[simp] theorem mem_baseFace {t : Finset (Option K.Vertex)} {v : K.Vertex} :
    v ∈ K.baseFace t ↔ some v ∈ t := by
  simp [baseFace]

@[simp] theorem baseFace_liftFace (s : Finset K.Vertex) :
    K.baseFace (K.liftFace s) = s := by
  ext v
  simp [liftFace]

@[simp] theorem baseFace_inter (t u : Finset (Option K.Vertex)) :
    K.baseFace (t ∩ u) = K.baseFace t ∩ K.baseFace u := by
  ext v
  simp

theorem position_image_inter (s t : Finset K.Vertex) :
    K.position '' (s : Set K.Vertex) ∩ K.position '' (t : Set K.Vertex) =
      K.position '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex) := by
  rw [← Set.image_inter K.position_injective, ← Finset.coe_inter]

theorem conePosition_image_eq_of_not_mem_none {c : Plane}
    {t : Finset (Option K.Vertex)} (ht : none ∉ t) :
    K.conePosition c '' (t : Set (Option K.Vertex)) =
      K.position '' (K.baseFace t : Set K.Vertex) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_baseFace]
  constructor
  · rintro ⟨v, hv, rfl⟩
    cases v with
    | none => exact (ht hv).elim
    | some v => exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨some v, hv, rfl⟩

theorem conePosition_image_eq_of_mem_none {c : Plane}
    {t : Finset (Option K.Vertex)} (ht : none ∈ t) :
    K.conePosition c '' (t : Set (Option K.Vertex)) =
      insert c (K.position '' (K.baseFace t : Set K.Vertex)) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_baseFace, Set.mem_insert_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    cases v with
    | none => exact Or.inl rfl
    | some v => exact Or.inr ⟨v, hv, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨none, ht, rfl⟩
    · exact ⟨some v, hv, rfl⟩

theorem conePosition_injective {c : Plane} (hc : c ∉ Set.range K.position) :
    Function.Injective (K.conePosition c) := by
  intro v w h
  cases v with
  | none =>
      cases w with
      | none => rfl
      | some w =>
          apply (hc ⟨w, ?_⟩).elim
          exact h.symm
  | some v =>
      cases w with
      | none => exact (hc ⟨v, h⟩).elim
      | some w => exact congrArg some (K.position_injective h)

/-- All nonempty faces of cones on the faces of `K`. -/
def coneSimplexes : Finset (Finset (Option K.Vertex)) :=
  K.simplexes.biUnion fun s =>
    (insert none (K.liftFace s)).powerset.filter (·.Nonempty)

theorem mem_coneSimplexes_iff {t : Finset (Option K.Vertex)} :
    t ∈ K.coneSimplexes ↔
      t.Nonempty ∧ ∃ s ∈ K.simplexes, t ⊆ insert none (K.liftFace s) := by
  simp only [coneSimplexes, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_powerset]
  aesop

theorem baseFace_subset_of_subset_cone {s : Finset K.Vertex}
    {t : Finset (Option K.Vertex)} (ht : t ⊆ insert none (K.liftFace s)) :
    K.baseFace t ⊆ s := by
  intro v hv
  have hsv := ht (K.mem_baseFace.mp hv)
  simpa [liftFace] using hsv

theorem baseFace_mem_of_nonempty {t : Finset (Option K.Vertex)}
    (ht : t ∈ K.coneSimplexes) (hne : (K.baseFace t).Nonempty) :
    K.baseFace t ∈ K.simplexes := by
  obtain ⟨-, s, hs, hts⟩ := K.mem_coneSimplexes_iff.mp ht
  exact K.down_closed s hs (K.baseFace t) (K.baseFace_subset_of_subset_cone hts) hne

theorem baseCarrier_subset_support {t : Finset (Option K.Vertex)}
    (ht : t ∈ K.coneSimplexes) :
    convexHull ℝ (K.position '' (K.baseFace t : Set K.Vertex)) ⊆ K.support := by
  rcases (K.baseFace t).eq_empty_or_nonempty with h | h
  · rw [h]
    simp
  · simpa [PlaneComplex.cellCarrier] using
      K.cellCarrier_subset_support (K.baseFace_mem_of_nonempty ht h)

theorem baseCarrier_inter {t u : Finset (Option K.Vertex)}
    (ht : t ∈ K.coneSimplexes) (hu : u ∈ K.coneSimplexes) :
    convexHull ℝ (K.position '' (K.baseFace t : Set K.Vertex)) ∩
        convexHull ℝ (K.position '' (K.baseFace u : Set K.Vertex)) =
      convexHull ℝ (K.position '' ((K.baseFace t ∩ K.baseFace u : Finset K.Vertex) :
        Set K.Vertex)) := by
  rcases (K.baseFace t).eq_empty_or_nonempty with h | htne
  · rw [h]
    simp
  rcases (K.baseFace u).eq_empty_or_nonempty with h | hune
  · rw [h]
    simp
  exact K.face_inter _ (K.baseFace_mem_of_nonempty ht htne) _
    (K.baseFace_mem_of_nonempty hu hune)

/-- Cone a finite one-dimensional complex supported on the frontier of a convex set. -/
noncomputable def cone (S : Set Plane) (hS : Convex ℝ S) (c : Plane)
    (hc : c ∈ interior S) (havoid : c ∉ Set.range K.position)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (hsupport : K.support = frontier S) : PlaneComplex where
  Vertex := Option K.Vertex
  position := K.conePosition c
  position_injective := K.conePosition_injective havoid
  simplexes := K.coneSimplexes
  nonempty_of_mem := fun t ht => (K.mem_coneSimplexes_iff.mp ht).1
  card_le_three := by
    intro t ht
    obtain ⟨-, s, hs, hts⟩ := K.mem_coneSimplexes_iff.mp ht
    have hsCard := hgraph s hs
    refine (Finset.card_le_card hts).trans ?_
    calc
      (insert none (K.liftFace s)).card ≤ (K.liftFace s).card + 1 := Finset.card_insert_le _ _
      _ = s.card + 1 := by simp [liftFace]
      _ ≤ 3 := by omega
  down_closed := by
    intro t ht u hut hune
    obtain ⟨-, s, hs, hts⟩ := K.mem_coneSimplexes_iff.mp ht
    exact K.mem_coneSimplexes_iff.mpr ⟨hune, s, hs, hut.trans hts⟩
  affineIndependent := by
    intro t ht
    obtain ⟨-, s, hs, hts⟩ := K.mem_coneSimplexes_iff.mp ht
    let A : Finset Plane := s.image K.position
    have hAI : AffineIndependent ℝ ((↑) : A → Plane) := by
      apply affineIndependent_finset_coe (K.affineIndependent s hs)
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨⟨v, hv⟩, rfl⟩
    have hAcard : A.card ≤ 2 := by
      rw [Finset.card_image_of_injective _ K.position_injective]
      exact hgraph s hs
    have hAS : convexHull ℝ (A : Set Plane) ⊆ frontier S := by
      rw [← hsupport]
      simpa [A, Finset.coe_image, PlaneComplex.cellCarrier] using
        K.cellCarrier_subset_support hs
    have hparent : AffineIndependent ℝ ((↑) : ↥(insert c A) → Plane) :=
      affineIndependent_insert_interior_of_card_le_two hS hAcard hAI hAS hc
    let e : t ↪ ↥(insert c A) :=
      { toFun := fun ⟨v, hv⟩ => ⟨K.conePosition c v, by
          cases v with
          | none => exact Finset.mem_insert_self _ _
          | some v =>
              apply Finset.mem_insert_of_mem
              apply Finset.mem_image.mpr
              refine ⟨v, ?_, rfl⟩
              exact K.baseFace_subset_of_subset_cone hts
                (K.mem_baseFace.mpr hv)⟩
        inj' := fun v w h => Subtype.ext
          ((K.conePosition_injective havoid) (congrArg Subtype.val h)) }
    exact hparent.comp_embedding e
  face_inter := by
    intro t ht u hu
    have htBase : convexHull ℝ (K.position '' (K.baseFace t : Set K.Vertex)) ⊆
        frontier S := by
      rw [← hsupport]
      exact K.baseCarrier_subset_support ht
    have huBase : convexHull ℝ (K.position '' (K.baseFace u : Set K.Vertex)) ⊆
        frontier S := by
      rw [← hsupport]
      exact K.baseCarrier_subset_support hu
    have hinter := K.baseCarrier_inter ht hu
    have hinterSet :
        convexHull ℝ (K.position '' (K.baseFace t : Set K.Vertex)) ∩
            convexHull ℝ (K.position '' (K.baseFace u : Set K.Vertex)) =
          convexHull ℝ ((K.position '' (K.baseFace t : Set K.Vertex)) ∩
            K.position '' (K.baseFace u : Set K.Vertex)) := by
      rw [K.position_image_inter]
      exact hinter
    by_cases ht0 : none ∈ t
    · rw [K.conePosition_image_eq_of_mem_none ht0]
      by_cases hu0 : none ∈ u
      · rw [K.conePosition_image_eq_of_mem_none hu0]
        have htu0 : none ∈ t ∩ u := Finset.mem_inter.mpr ⟨ht0, hu0⟩
        rw [K.conePosition_image_eq_of_mem_none htu0, K.baseFace_inter]
        simpa [K.position_image_inter] using
          convexHull_insert_inter_convexHull_insert' hS hc htBase huBase hinterSet
      · rw [K.conePosition_image_eq_of_not_mem_none hu0]
        have htu0 : none ∉ t ∩ u := fun h => hu0 (Finset.mem_inter.mp h).2
        rw [K.conePosition_image_eq_of_not_mem_none htu0, K.baseFace_inter]
        simpa [K.position_image_inter] using
          convexHull_insert_inter_convexHull' hS hc htBase huBase hinterSet
    · rw [K.conePosition_image_eq_of_not_mem_none ht0]
      by_cases hu0 : none ∈ u
      · rw [K.conePosition_image_eq_of_mem_none hu0]
        have htu0 : none ∉ t ∩ u := fun h => ht0 (Finset.mem_inter.mp h).1
        rw [K.conePosition_image_eq_of_not_mem_none htu0, K.baseFace_inter]
        have hinterRev :
            convexHull ℝ (K.position '' (K.baseFace u : Set K.Vertex)) ∩
                convexHull ℝ (K.position '' (K.baseFace t : Set K.Vertex)) =
              convexHull ℝ ((K.position '' (K.baseFace u : Set K.Vertex)) ∩
                K.position '' (K.baseFace t : Set K.Vertex)) := by
          rw [K.position_image_inter]
          exact K.baseCarrier_inter hu ht
        have hrev := convexHull_insert_inter_convexHull' hS hc huBase htBase hinterRev
        simpa [Set.inter_comm, Finset.inter_comm, K.position_image_inter] using hrev
      · rw [K.conePosition_image_eq_of_not_mem_none hu0]
        have htu0 : none ∉ t ∩ u := fun h => ht0 (Finset.mem_inter.mp h).1
        rw [K.conePosition_image_eq_of_not_mem_none htu0, K.baseFace_inter]
        exact hinter

theorem cone_baryEval_coneWeights (S : Set Plane) (hS : Convex ℝ S) (c : Plane)
    (hc : c ∈ interior S) (havoid : c ∉ Set.range K.position)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (hsupport : K.support = frontier S) (z : K.Vertex → ℝ) :
    (K.cone S hS c hc havoid hgraph hsupport).baryEval (K.coneWeights z) =
      K.baryEval z := by
  simp only [PlaneComplex.baryEval, cone]
  change (∑ x : Option K.Vertex, K.coneWeights z x • K.conePosition c x) =
    ∑ v, z v • K.position v
  rw [Fintype.sum_option]
  simp [coneWeights, conePosition]

theorem cone_support_eq (S : Set Plane) (hS : Convex ℝ S) (hcompact : IsCompact S)
    (c : Plane) (hc : c ∈ interior S) (havoid : c ∉ Set.range K.position)
    (hgraph : ∀ s ∈ K.simplexes, s.card ≤ 2)
    (hsupport : K.support = frontier S) (hfrontier : (frontier S).Nonempty) :
    (K.cone S hS c hc havoid hgraph hsupport).support = S := by
  change (⋃ t ∈ K.coneSimplexes,
      convexHull ℝ (K.conePosition c '' (t : Set (Option K.Vertex)))) = S
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨-, s, hs, hts⟩ := K.mem_coneSimplexes_iff.mp ht
    have hcarrier :
        convexHull ℝ (K.conePosition c '' (t : Set (Option K.Vertex))) ⊆
          convexHull ℝ (insert c (K.position '' (s : Set K.Vertex))) := by
      apply convexHull_mono
      rintro z ⟨v, hv, rfl⟩
      have hvParent := hts hv
      cases v with
      | none => exact Set.mem_insert _ _
      | some v =>
          apply Set.mem_insert_of_mem
          refine ⟨v, ?_, rfl⟩
          simpa [liftFace] using hvParent
    apply hcarrier at hxt
    exact (convexHull_min (by
      rintro z (rfl | ⟨v, hv, rfl⟩)
      · exact interior_subset hc
      · have hvCarrier : K.position v ∈ K.cellCarrier s :=
          subset_convexHull ℝ _ ⟨v, hv, rfl⟩
        have hvSupport := K.cellCarrier_subset_support hs hvCarrier
        rw [hsupport] at hvSupport
        exact hcompact.isClosed.frontier_subset hvSupport) hS) hxt
  · intro x hx
    obtain ⟨y, hyFrontier, hxy⟩ :=
      exists_frontier_endpoint hS hcompact hc hx hfrontier
    have hySupport : y ∈ K.support := by simpa [hsupport] using hyFrontier
    rw [PlaneComplex.support] at hySupport
    simp only [Set.mem_iUnion] at hySupport
    obtain ⟨s, hs, hys⟩ := hySupport
    let t : Finset (Option K.Vertex) := insert none (K.liftFace s)
    have ht : t ∈ K.coneSimplexes := by
      apply K.mem_coneSimplexes_iff.mpr
      exact ⟨⟨none, Finset.mem_insert_self _ _⟩, s, hs, subset_rfl⟩
    simp only [Set.mem_iUnion]
    refine ⟨t, ht, ?_⟩
    have ht0 : none ∈ t := Finset.mem_insert_self _ _
    rw [K.conePosition_image_eq_of_mem_none ht0]
    have hbase : K.baseFace t = s := by
      ext v
      simp [t, liftFace]
    rw [hbase]
    exact (convex_convexHull ℝ (insert c (K.position '' (s : Set K.Vertex)))).segment_subset
      (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (convexHull_mono (Set.subset_insert c _) hys) hxy

end PlaneComplex

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/ConeExtension.lean ======

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FinitePLHomeomorph.lean ======
section


/-!
# Finite PL homeomorphisms on compact plane polyhedra

This is the concrete PL category needed by Moise Chapters 5 and 6.  A witness records a pure
finite source complex on which an ambient homeomorphism is affine facewise.  Common subdivision
and pullback make these witnesses closed under symmetry and composition.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- An ambient homeomorphism is finitely PL on `A`, with an explicit pure source complex. -/
structure FinitePLHomeomorphOn (h : Plane ≃ₜ Plane) (A : Set Plane) where
  /-- The `complex` declaration. -/
  complex : PlaneComplex
  support_eq : complex.support = A
  pure : complex.IsPure2
  affineOn : ∀ s ∈ complex.simplexes, IsAffineOn h (complex.cellCarrier s)

/-- A finite PL homeomorphism between two compact plane polyhedra.

The underlying function need not be meaningful, continuous, or injective away from `A`; all
geometric data is deliberately relative to the source support. -/
structure FinitePLHomeomorphBetween (f : Plane → Plane) (A B : Set Plane) where
  /-- The `complex` declaration. -/
  complex : PlaneComplex
  support_eq : complex.support = A
  pure : complex.IsPure2
  vertex_mem_support : ∀ v : complex.Vertex, complex.position v ∈ complex.support
  affineOn : ∀ s ∈ complex.simplexes, IsAffineOn f (complex.cellCarrier s)
  injOn : Set.InjOn f A
  image_eq : f '' A = B

namespace FinitePLHomeomorphBetween

variable {f g : Plane → Plane} {A B C : Set Plane}

/-- Forget the explicit pure witness. -/
theorem isPLOnSet (F : FinitePLHomeomorphBetween f A B) : IsPLOnSet A f := by
  exact ⟨F.complex, F.support_eq, F.complex, PlaneComplex.Subdivides.refl F.complex,
    F.affineOn⟩

theorem continuousOn (F : FinitePLHomeomorphBetween f A B) : ContinuousOn f A := by
  rw [← F.support_eq]
  exact (show IsPLOn F.complex f from
    ⟨F.complex, PlaneComplex.Subdivides.refl F.complex, F.affineOn⟩).continuousOn

/-- Reindex the certified target along a set equality. -/
def congrTarget (F : FinitePLHomeomorphBetween f A B) {C : Set Plane} (hBC : B = C) :
    FinitePLHomeomorphBetween f A C where
  complex := F.complex
  support_eq := F.support_eq
  pure := F.pure
  vertex_mem_support := F.vertex_mem_support
  affineOn := F.affineOn
  injOn := F.injOn
  image_eq := F.image_eq.trans hBC

/-- The target complex obtained by mapping every source face. -/
noncomputable def targetComplex (F : FinitePLHomeomorphBetween f A B) : PlaneComplex :=
  F.complex.mapComplexOn f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn

theorem targetComplex_support (F : FinitePLHomeomorphBetween f A B) :
    F.targetComplex.support = B := by
  rw [targetComplex, F.complex.mapComplexOn_support f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn, F.support_eq, F.image_eq]

theorem targetComplex_pure (F : FinitePLHomeomorphBetween f A B) :
    F.targetComplex.IsPure2 :=
  PlaneComplex.IsPure2.mapComplexOn F.complex F.pure f F.vertex_mem_support
    (by simpa only [F.support_eq] using F.injOn) F.affineOn

theorem targetComplex_vertex_mem_support (F : FinitePLHomeomorphBetween f A B)
    (v : F.targetComplex.Vertex) :
    F.targetComplex.position v ∈ F.targetComplex.support := by
  rw [F.targetComplex_support]
  change f (F.complex.position v) ∈ B
  apply (Set.ext_iff.mp F.image_eq (f (F.complex.position v))).mp
  exact ⟨F.complex.position v,
    (Set.ext_iff.mp F.support_eq (F.complex.position v)).mp
      (F.vertex_mem_support v), rfl⟩

/-- A set-theoretic inverse, used only on the certified target polyhedron. -/
noncomputable def inverseOn (F : FinitePLHomeomorphBetween f A B) : Plane → Plane :=
  by
    classical
    exact fun y => if hy : y ∈ B then
      Classical.choose (show ∃ x ∈ A, f x = y by
        rw [← F.image_eq] at hy
        exact hy)
    else 0

theorem inverseOn_mem (F : FinitePLHomeomorphBetween f A B) {y : Plane} (hy : y ∈ B) :
    F.inverseOn y ∈ A := by
  simp only [inverseOn, dite_eq_left hy]
  exact (Classical.choose_spec (show ∃ x ∈ A, f x = y by
    rw [← F.image_eq] at hy
    exact hy)).1

theorem apply_inverseOn (F : FinitePLHomeomorphBetween f A B) {y : Plane} (hy : y ∈ B) :
    f (F.inverseOn y) = y := by
  simp only [inverseOn, dite_eq_left hy]
  exact (Classical.choose_spec (show ∃ x ∈ A, f x = y by
    rw [← F.image_eq] at hy
    exact hy)).2

theorem inverseOn_apply (F : FinitePLHomeomorphBetween f A B) {x : Plane} (hx : x ∈ A) :
    F.inverseOn (f x) = x := by
  have hfx : f x ∈ B := by
    rw [← F.image_eq]
    exact ⟨x, hx, rfl⟩
  apply F.injOn (F.inverseOn_mem hfx) hx
  rw [F.apply_inverseOn hfx]

theorem inverseOn_injOn (F : FinitePLHomeomorphBetween f A B) :
    Set.InjOn F.inverseOn B := by
  intro x hx y hy hxy
  calc
    x = f (F.inverseOn x) := (F.apply_inverseOn hx).symm
    _ = f (F.inverseOn y) := congrArg f hxy
    _ = y := F.apply_inverseOn hy

/-- On a subdivision of the target complex, the certified inverse is affine facewise. -/
theorem inverseOn_affineOn_of_subdivides_targetComplex
    (F : FinitePLHomeomorphBetween f A B) {R : PlaneComplex}
    (hR : R.Subdivides F.targetComplex) :
    ∀ s ∈ R.simplexes, IsAffineOn F.inverseOn (R.cellCarrier s) := by
  intro s hs
  obtain ⟨u, hu, hsu⟩ := hR.2 s hs
  obtain ⟨t, ht, hut, htcard⟩ := F.pure u hu
  have hutCarrier : F.targetComplex.cellCarrier u ⊆
      F.targetComplex.cellCarrier t := convexHull_mono (Set.image_mono hut)
  have hinjSupport : Set.InjOn f F.complex.support := by
    simpa only [F.support_eq] using F.injOn
  have hsTarget : R.cellCarrier s ⊆ f '' F.complex.cellCarrier t := by
    exact hsu.trans (hutCarrier.trans_eq
      (F.complex.mapComplexOn_cellCarrier f F.vertex_mem_support hinjSupport
        F.affineOn ht))
  obtain ⟨a, hfa⟩ := F.affineOn t ht
  have hinterior : (interior (F.complex.cellCarrier t)).Nonempty := by
    rw [PlaneComplex.cellCarrier]
    have hrange : Set.range (fun v : t => F.complex.position v) =
        F.complex.position '' (t : Set F.complex.Vertex) := by
      ext x
      simp
    rw [← hrange]
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact ((F.complex.affineIndependent t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr
      (by simp [htcard, Plane])
  have haInjOn : Set.InjOn a (F.complex.cellCarrier t) := by
    intro x hx y hy hxy
    apply F.injOn
    · rw [← F.support_eq]
      exact F.complex.cellCarrier_subset_support ht hx
    · rw [← F.support_eq]
      exact F.complex.cellCarrier_subset_support ht hy
    · rw [hfa hx, hfa hy]
      exact hxy
  have haInj : Function.Injective a :=
    affineMap_injective_of_injOn_of_interior_nonempty a hinterior haInjOn
  have haLinearInj : Function.Injective a.linear := a.linear_injective_iff.mpr haInj
  have haLinearSurj : Function.Surjective a.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp haLinearInj
  have haBij : Function.Bijective a := a.linear_bijective_iff.mp
    ⟨haLinearInj, haLinearSurj⟩
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.ofBijective haBij
  refine ⟨e.symm.toAffineMap, fun y hy => ?_⟩
  obtain ⟨x, hxt, rfl⟩ := hsTarget hy
  have hxA : x ∈ A := by
    rw [← F.support_eq]
    exact F.complex.cellCarrier_subset_support ht hxt
  change F.inverseOn (f x) = e.symm (f x)
  rw [F.inverseOn_apply hxA, hfa hxt]
  exact (e.symm_apply_apply x).symm

/-- A common target refinement together with all data needed to pull it back through a finite
PL homeomorphism.  This is the relative-subdivision package used when a prescribed target mesh
introduces new vertices on the boundary of a polygonal face. -/
structure PullbackSubdivision (F : FinitePLHomeomorphBetween f A B)
    (R : PlaneComplex) where
  /-- The `target` declaration. -/
  target : PlaneComplex
  target_support : target.support = B
  target_pure : target.IsPure2
  target_subdivides_certificate : target.Subdivides F.targetComplex
  target_subdivides_given : target.Subdivides R
  target_vertex_mem_support : ∀ v : target.Vertex,
    target.position v ∈ target.support
  inverseAffine : ∀ s ∈ target.simplexes,
    IsAffineOn F.inverseOn (target.cellCarrier s)

/-- Pull a prescribed pure finite target mesh back through a certified finite PL
homeomorphism.  A common refinement is taken first, so no compatibility between the supplied
mesh and the certificate's original target complex is required. -/
noncomputable def pullbackSubdivision
    (F : FinitePLHomeomorphBetween f A B) (R : PlaneComplex)
    (hRpure : R.IsPure2) (hRsupport : R.support = B) :
    PullbackSubdivision F R := by
  let common := PlaneComplex.exists_common_subdivision F.targetComplex_pure hRpure
    (F.targetComplex_support.trans hRsupport.symm)
  let T₀ : PlaneComplex := common.choose.toPlaneComplex
  let T : PlaneComplex := PlaneComplex.active T₀
  have hTcert : T.Subdivides F.targetComplex :=
    PlaneComplex.active_subdivides_left common.choose_spec.1
  have hTgiven : T.Subdivides R :=
    PlaneComplex.active_subdivides_left common.choose_spec.2
  have hTpure : T.IsPure2 :=
    PlaneComplex.IsPure2.active T₀ common.choose.toPlaneComplex_isPure2
  have hTsupport : T.support = B := hTcert.1.trans F.targetComplex_support
  have hTvertex : ∀ v : T.Vertex, T.position v ∈ T.support := by
    intro v
    change T₀.position v.1 ∈ T.support
    rw [T₀.active_support]
    exact v.2
  exact
    { target := T
      target_support := hTsupport
      target_pure := hTpure
      target_subdivides_certificate := hTcert
      target_subdivides_given := hTgiven
      target_vertex_mem_support := hTvertex
      inverseAffine := F.inverseOn_affineOn_of_subdivides_targetComplex hTcert }

namespace PullbackSubdivision

variable {f : Plane → Plane} {A B : Set Plane}
  {F : FinitePLHomeomorphBetween f A B} {R : PlaneComplex}
  (P : PullbackSubdivision F R)

theorem inverseOn_injOn_target : Set.InjOn F.inverseOn P.target.support := by
  rw [P.target_support]
  exact F.inverseOn_injOn

/-- The actual source complex obtained by mapping the common target refinement through the
certified inverse.  It has the same vertex and simplex labels as the target refinement. -/
noncomputable def source : PlaneComplex :=
  P.target.mapComplexOn F.inverseOn P.target_vertex_mem_support
    P.inverseOn_injOn_target P.inverseAffine

@[simp] theorem source_simplexes : P.source.simplexes = P.target.simplexes := rfl

theorem inverseOn_image_target : F.inverseOn '' B = A := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact F.inverseOn_mem hy
  · intro x hx
    refine ⟨f x, ?_, F.inverseOn_apply hx⟩
    rw [← F.image_eq]
    exact ⟨x, hx, rfl⟩

theorem source_support : P.source.support = A := by
  rw [source, P.target.mapComplexOn_support F.inverseOn
    P.target_vertex_mem_support P.inverseOn_injOn_target P.inverseAffine,
    P.target_support, inverseOn_image_target (F := F)]

theorem source_pure : P.source.IsPure2 :=
  PlaneComplex.IsPure2.mapComplexOn P.target P.target_pure F.inverseOn
    P.target_vertex_mem_support P.inverseOn_injOn_target P.inverseAffine

theorem source_cellCarrier (s : Finset P.target.Vertex)
    (hs : s ∈ P.target.simplexes) :
    P.source.cellCarrier s = F.inverseOn '' P.target.cellCarrier s := by
  exact P.target.mapComplexOn_cellCarrier F.inverseOn P.target_vertex_mem_support
    P.inverseOn_injOn_target P.inverseAffine hs

/-- Corresponding source and target faces are carried exactly onto one another by the
original map. -/
theorem image_source_cellCarrier (s : Finset P.target.Vertex)
    (hs : s ∈ P.target.simplexes) :
    f '' P.source.cellCarrier s = P.target.cellCarrier s := by
  rw [P.source_cellCarrier s hs]
  apply Set.Subset.antisymm
  · rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hzB : z ∈ B := by
      rw [← P.target_support]
      exact P.target.cellCarrier_subset_support hs hz
    simpa only [F.apply_inverseOn hzB] using hz
  · intro y hy
    have hyB : y ∈ B := by
      rw [← P.target_support]
      exact P.target.cellCarrier_subset_support hs hy
    exact ⟨F.inverseOn y, ⟨y, hy, rfl⟩, F.apply_inverseOn hyB⟩

end PullbackSubdivision

/-- Postcomposition by an ambient finite PL homeomorphism preserves finite PL cell
homeomorphisms.  A common target subdivision is pulled back through the first map. -/
noncomputable def transAmbient (F : FinitePLHomeomorphBetween f A B)
    {h : Plane ≃ₜ Plane} (G : FinitePLHomeomorphOn h B) :
    FinitePLHomeomorphBetween (h ∘ f) A (h '' B) := by
  let common := PlaneComplex.exists_common_subdivision F.targetComplex_pure G.pure
    (F.targetComplex_support.trans G.support_eq.symm)
  let R₀ : PlaneComplex := common.choose.toPlaneComplex
  let R : PlaneComplex := PlaneComplex.active R₀
  have hRtarget : R.Subdivides F.targetComplex :=
    PlaneComplex.active_subdivides_left common.choose_spec.1
  have hRG : R.Subdivides G.complex :=
    PlaneComplex.active_subdivides_left common.choose_spec.2
  have hRpure : R.IsPure2 :=
    PlaneComplex.IsPure2.active R₀ common.choose.toPlaneComplex_isPure2
  have hRsupport : R.support = B :=
    hRtarget.1.trans F.targetComplex_support
  have hRvertex : ∀ v : R.Vertex, R.position v ∈ R.support := by
    intro v
    change R₀.position v.1 ∈ R.support
    rw [R₀.active_support]
    exact v.2
  have hinverseAffine : ∀ s ∈ R.simplexes,
      IsAffineOn F.inverseOn (R.cellCarrier s) :=
    F.inverseOn_affineOn_of_subdivides_targetComplex hRtarget
  have hinverseInj : Set.InjOn F.inverseOn R.support := by
    rw [hRsupport]
    exact F.inverseOn_injOn
  have hinverseImage : F.inverseOn '' B = A := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact F.inverseOn_mem hy
    · intro x hx
      refine ⟨f x, ?_, F.inverseOn_apply hx⟩
      rw [← F.image_eq]
      exact ⟨x, hx, rfl⟩
  let Finv : FinitePLHomeomorphBetween F.inverseOn B A :=
    { complex := R
      support_eq := hRsupport
      pure := hRpure
      vertex_mem_support := hRvertex
      affineOn := hinverseAffine
      injOn := F.inverseOn_injOn
      image_eq := hinverseImage }
  let S : PlaneComplex := Finv.targetComplex
  have hSsupport : S.support = A := Finv.targetComplex_support
  have hSpure : S.IsPure2 := Finv.targetComplex_pure
  have hfLikeAffine : ∀ s ∈ S.simplexes,
      IsAffineOn Finv.inverseOn (S.cellCarrier s) :=
    Finv.inverseOn_affineOn_of_subdivides_targetComplex
      (PlaneComplex.Subdivides.refl S)
  have hfLike_eq : Set.EqOn Finv.inverseOn f A := by
    intro x hx
    have hfxB : f x ∈ B := by
      rw [← F.image_eq]
      exact ⟨x, hx, rfl⟩
    have hfinvB : Finv.inverseOn x ∈ B := Finv.inverseOn_mem hx
    apply F.inverseOn_injOn hfinvB hfxB
    rw [Finv.apply_inverseOn hx, F.inverseOn_apply hx]
  have hfAffine : ∀ s ∈ S.simplexes, IsAffineOn f (S.cellCarrier s) := by
    intro s hs
    obtain ⟨a, ha⟩ := hfLikeAffine s hs
    refine ⟨a, fun x hx => ?_⟩
    rw [← hfLike_eq (hSsupport ▸ S.cellCarrier_subset_support hs hx)]
    exact ha hx
  have hgAffine : ∀ s ∈ R.simplexes, IsAffineOn h (R.cellCarrier s) := by
    intro s hs
    obtain ⟨u, hu, hsu⟩ := hRG.2 s hs
    exact (G.affineOn u hu).mono hsu
  have hmaps : ∀ s ∈ S.simplexes,
      Set.MapsTo f (S.cellCarrier s) (R.cellCarrier s) := by
    intro s hs x hx
    have hsR : s ∈ R.simplexes := hs
    have hcell : S.cellCarrier s = F.inverseOn '' R.cellCarrier s := by
      exact R.mapComplexOn_cellCarrier F.inverseOn hRvertex hinverseInj
        hinverseAffine hsR
    rw [hcell] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyB : y ∈ B := by
      rw [← hRsupport]
      exact R.cellCarrier_subset_support hsR hy
    rw [F.apply_inverseOn hyB]
    exact hy
  refine {
    complex := S
    support_eq := hSsupport
    pure := hSpure
    vertex_mem_support := ?_
    affineOn := ?_
    injOn := fun x hx y hy hxy => F.injOn hx hy (h.injective hxy)
    image_eq := ?_ }
  · intro v
    exact Finv.targetComplex_vertex_mem_support v
  · intro s hs
    exact (hgAffine s hs).comp (hfAffine s hs) (hmaps s hs)
  · rw [Set.image_comp, F.image_eq]

end FinitePLHomeomorphBetween

namespace FinitePLHomeomorphOn

variable {h g : Plane ≃ₜ Plane} {A : Set Plane}

/-- Reindex a finite PL witness along an equality of its underlying polyhedron. -/
def congrSet (F : FinitePLHomeomorphOn h A) {B : Set Plane} (hAB : A = B) :
    FinitePLHomeomorphOn h B where
  complex := F.complex
  support_eq := F.support_eq.trans hAB
  pure := F.pure
  affineOn := F.affineOn

/-- Reindex a certificate along equality of ambient homeomorphisms. -/
def congrHomeomorph (F : FinitePLHomeomorphOn h A) {g : Plane ≃ₜ Plane} (hg : h = g) :
    FinitePLHomeomorphOn g A := hg ▸ F

/-- Forget the explicit pure witness and retain the ordinary finite PL-on-set predicate. -/
theorem isPLOnSet (F : FinitePLHomeomorphOn h A) : IsPLOnSet A h := by
  exact ⟨F.complex, F.support_eq, F.complex, PlaneComplex.Subdivides.refl F.complex,
    F.affineOn⟩

/-- The geometric target complex obtained by mapping source vertices and faces. -/
noncomputable def targetComplex (F : FinitePLHomeomorphOn h A) : PlaneComplex :=
  F.complex.mapComplex h h.injective F.affineOn

theorem targetComplex_support (F : FinitePLHomeomorphOn h A) :
    F.targetComplex.support = h '' A := by
  rw [targetComplex, F.complex.mapComplex_support h h.injective F.affineOn, F.support_eq]

theorem targetComplex_pure (F : FinitePLHomeomorphOn h A) :
    F.targetComplex.IsPure2 :=
  PlaneComplex.IsPure2.mapComplex F.complex F.pure h h.injective F.affineOn

/-- The inverse homeomorphism is PL on the exact image polyhedron. -/
noncomputable def symm (F : FinitePLHomeomorphOn h A) :
    FinitePLHomeomorphOn h.symm (h '' A) where
  complex := F.targetComplex
  support_eq := F.targetComplex_support
  pure := F.targetComplex_pure
  affineOn := F.complex.inverse_affineOn_of_subdivides_mapComplex F.pure h F.affineOn
    (PlaneComplex.Subdivides.refl F.targetComplex)

/-- Identity is affine on every face of an explicit pure complex. -/
def refl (K : PlaneComplex) (hpure : K.IsPure2) :
    FinitePLHomeomorphOn (Homeomorph.refl Plane) K.support where
  complex := K
  support_eq := rfl
  pure := hpure
  affineOn := by
    intro s hs
    exact ⟨AffineMap.id ℝ Plane, fun _ _ => rfl⟩

/-- Finite PL witnesses compose.  The proof takes a common target subdivision, pulls it back
through the first homeomorphism, and composes the two affine witnesses face by face. -/
noncomputable def trans (F : FinitePLHomeomorphOn h A)
    (G : FinitePLHomeomorphOn g (h '' A)) :
    FinitePLHomeomorphOn (h.trans g) A := by
  let P := F.targetComplex
  have hPG : P.support = G.complex.support :=
    F.targetComplex_support.trans G.support_eq.symm
  let common := PlaneComplex.exists_common_subdivision F.targetComplex_pure G.pure hPG
  let Rmesh := common.choose
  have hRP := common.choose_spec.1
  have hRG := common.choose_spec.2
  let R := Rmesh.toPlaneComplex
  have hRpure : R.IsPure2 := Rmesh.toPlaneComplex_isPure2
  have hinvAffine : ∀ s ∈ R.simplexes, IsAffineOn h.symm (R.cellCarrier s) :=
    F.complex.inverse_affineOn_of_subdivides_mapComplex F.pure h F.affineOn hRP
  let Q : PlaneComplex := R.mapComplex h.symm h.symm.injective hinvAffine
  have hQsupport : Q.support = A := by
    change (R.mapComplex h.symm h.symm.injective hinvAffine).support = A
    rw [R.mapComplex_support h.symm h.symm.injective hinvAffine,
      hRP.1, F.targetComplex_support]
    ext x
    simp
  have hQpure : Q.IsPure2 :=
    PlaneComplex.IsPure2.mapComplex R hRpure h.symm h.symm.injective hinvAffine
  have hhAffine : ∀ s ∈ Q.simplexes, IsAffineOn h (Q.cellCarrier s) := by
    exact R.inverse_affineOn_of_subdivides_mapComplex hRpure h.symm hinvAffine
      (PlaneComplex.Subdivides.refl Q)
  refine {
    complex := Q
    support_eq := hQsupport
    pure := hQpure
    affineOn := ?_ }
  intro s hs
  obtain ⟨u, hu, hsu⟩ := hRG.2 s hs
  have hgAffine : IsAffineOn g (R.cellCarrier s) := (G.affineOn u hu).mono hsu
  have hmaps : Set.MapsTo h (Q.cellCarrier s) (R.cellCarrier s) := by
    intro x hx
    change x ∈ (R.mapComplex h.symm h.symm.injective hinvAffine).cellCarrier s at hx
    rw [R.mapComplex_cellCarrier h.symm h.symm.injective hinvAffine hs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  exact hgAffine.comp (hhAffine s hs) hmaps

/-- A finite PL homeomorphism supported on a compact patch is finite PL on every finite plane
polyhedron.  The source is cut by all barycentric lines of the patch.  A resulting triangle
which meets the patch interior lies in one patch triangle; on every other triangle continuity
extends the identity from its interior to its closure. -/
noncomputable def extendByIdentity (F : FinitePLHomeomorphOn h A)
    (hfix : Set.EqOn h id Aᶜ) (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn h K.support := by
  let source := K.toTriangleMesh
  let target := F.complex.toTriangleMesh
  let R := source.refineTo target
  have htargetSupport : target.toPlaneComplex.support = A := by
    exact (F.complex.toTriangleMesh_support F.pure).trans F.support_eq
  refine {
    complex := R.toPlaneComplex
    support_eq := (source.refineTo_support target).trans (K.toTriangleMesh_support hKpure)
    pure := R.toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  obtain ⟨-, t, ht, hst⟩ := R.mem_faces_iff.mp hs
  let T : R.Triangle := ⟨t, ht⟩
  by_cases hhit : (interior (R.triangleCarrier T.1) ∩
      target.toPlaneComplex.support).Nonempty
  · obtain ⟨U, hTU⟩ :=
      source.exists_target_triangle_of_refineTo_of_interior_inter_support target T hhit
    have hUcell : U.1 ∈ F.complex.cells := U.2
    have hUsimplex : U.1 ∈ F.complex.simplexes :=
      F.complex.mem_simplexes_of_mem_cells hUcell
    apply (F.affineOn U.1 hUsimplex).mono
    exact (convexHull_mono (Set.image_mono hst)).trans hTU
  · have heqInterior : Set.EqOn h id (interior (R.triangleCarrier T.1)) := by
      intro x hx
      apply hfix
      rw [Set.mem_compl_iff]
      intro hxA
      apply hhit
      exact ⟨x, hx, htargetSupport.symm ▸ hxA⟩
    have heqTriangle : Set.EqOn h id (R.triangleCarrier T.1) := by
      rw [← R.closure_interior_triangleCarrier T]
      exact heqInterior.closure h.continuous continuous_id
    exact ⟨AffineMap.id ℝ Plane,
      heqTriangle.mono (convexHull_mono (Set.image_mono hst))⟩

end FinitePLHomeomorphOn

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/FinitePLHomeomorph.lean ======

-- ====== begin DifferentialGeometry/External/ClassificationOfSurfaces/Moise/PLMoves.lean ======
section


/-!
# PL certificates for the elementary Schoenflies moves

The topological homeomorphisms used by the Chapter 3 ear shelling were constructed earlier by
barycentric repositioning.  This file records the missing PL certificates used in Chapter 5.
-/

namespace LeanEval
namespace Topology
namespace ClassificationOfSurfaces
namespace Moise

/-- Extending a self-homeomorphism of a closed patch by the identity preserves that patch
setwise. -/
theorem extendHomeomorphByIdentity_image {P : Set Plane} (hP : IsClosed P)
    (e : P ≃ₜ P)
    (hfrontier : ∀ x (hx : x ∈ frontier P), (e ⟨x, hP.frontier_subset hx⟩).1 = x) :
    extendHomeomorphByIdentity hP e hfrontier '' P = P := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [extendHomeomorphByIdentity_apply_mem hP e hfrontier hx]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    let x : P := e.symm ⟨y, hy⟩
    refine ⟨x, x.property, ?_⟩
    rw [extendHomeomorphByIdentity_apply_mem hP e hfrontier x.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

/-- An affine equivalence is finite PL on the support of any explicit pure complex. -/
def affineEquivHomeomorphFinitePL (e : Plane ≃ᵃ[ℝ] Plane)
    (K : PlaneComplex) (hpure : K.IsPure2) :
    FinitePLHomeomorphOn (affineEquivHomeomorph e) K.support where
  complex := K
  support_eq := rfl
  pure := hpure
  affineOn := by
    intro s hs
    exact ⟨e.toAffineMap, fun _ _ => rfl⟩

namespace TriangleMesh

variable (M : TriangleMesh)

/-- All nonempty faces of the incidence-one edges of a triangle mesh. -/
noncomputable def boundaryFaces : Finset (Finset M.Vertex) := by
  classical
  exact M.allBoundaryEdges.biUnion fun e => e.powerset.filter (·.Nonempty)

theorem mem_boundaryFaces_iff {s : Finset M.Vertex} :
    s ∈ M.boundaryFaces ↔ s.Nonempty ∧ ∃ e ∈ M.allBoundaryEdges, s ⊆ e := by
  classical
  simp [boundaryFaces, and_assoc, and_comm]

/-- The incidence-one edges and their faces form a finite one-dimensional plane complex. -/
noncomputable def boundaryComplex : PlaneComplex where
  Vertex := M.Vertex
  position := M.position
  position_injective := M.position_injective
  simplexes := M.boundaryFaces
  nonempty_of_mem := fun s hs => (M.mem_boundaryFaces_iff.mp hs).1
  card_le_three := by
    intro s hs
    obtain ⟨-, e, he, hse⟩ := M.mem_boundaryFaces_iff.mp hs
    have hecard : e.card = 2 :=
      M.card_of_mem_edges (M.mem_allBoundaryEdges_iff.mp he).1
    exact (Finset.card_le_card hse).trans (by omega)
  down_closed := by
    intro s hs t hts ht
    obtain ⟨-, e, he, hse⟩ := M.mem_boundaryFaces_iff.mp hs
    exact M.mem_boundaryFaces_iff.mpr ⟨ht, e, he, hts.trans hse⟩
  affineIndependent := by
    intro s hs
    obtain ⟨-, e, he, hse⟩ := M.mem_boundaryFaces_iff.mp hs
    obtain ⟨u, hu, heu⟩ :=
      Finset.mem_biUnion.mp (M.mem_allBoundaryEdges_iff.mp he).1
    exact (M.affineIndependent_triangle u hu).comp_embedding
      ⟨fun v : s => (⟨v.1, (Finset.mem_powersetCard.mp heu).1 (hse v.2)⟩ : u), by
        intro v w hvw
        apply Subtype.ext
        exact congrArg (fun q : u => q.1) hvw⟩
  face_inter := by
    intro s hs t ht
    obtain ⟨hsne, es, hes, hses⟩ := M.mem_boundaryFaces_iff.mp hs
    obtain ⟨htne, et, het, htet⟩ := M.mem_boundaryFaces_iff.mp ht
    have hsM : s ∈ M.toPlaneComplex.simplexes := by
      apply M.mem_faces_iff.mpr
      obtain ⟨u, hu, heu⟩ :=
        Finset.mem_biUnion.mp (M.mem_allBoundaryEdges_iff.mp hes).1
      exact ⟨hsne, u, hu, hses.trans (Finset.mem_powersetCard.mp heu).1⟩
    have htM : t ∈ M.toPlaneComplex.simplexes := by
      apply M.mem_faces_iff.mpr
      obtain ⟨u, hu, heu⟩ :=
        Finset.mem_biUnion.mp (M.mem_allBoundaryEdges_iff.mp het).1
      exact ⟨htne, u, hu, htet.trans (Finset.mem_powersetCard.mp heu).1⟩
    exact M.toPlaneComplex.face_inter s hsM t htM

theorem boundaryComplex_support :
    M.boundaryComplex.support = M.boundaryCarrier := by
  classical
  rw [PlaneComplex.support, boundaryCarrier]
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨-, e, he, hse⟩ := M.mem_boundaryFaces_iff.mp hs
    exact ⟨e, he, convexHull_mono (Set.image_mono hse) hxs⟩
  · intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨e, he, hxe⟩ := hx
    have hene : e.Nonempty := Finset.card_pos.mp (by
      rw [M.card_of_mem_edges (M.mem_allBoundaryEdges_iff.mp he).1]
      omega)
    exact ⟨e, M.mem_boundaryFaces_iff.mpr ⟨hene, e, he, subset_rfl⟩, hxe⟩

/-- Every boundary-complex face is a face of the full mesh complex. -/
theorem boundaryComplex_simplex_mem_toPlaneComplex {s : Finset M.Vertex}
    (hs : s ∈ M.boundaryComplex.simplexes) :
    s ∈ M.toPlaneComplex.simplexes := by
  obtain ⟨hsne, e, he, hse⟩ := M.mem_boundaryFaces_iff.mp hs
  obtain ⟨u, hu, heu⟩ :=
    Finset.mem_biUnion.mp (M.mem_allBoundaryEdges_iff.mp he).1
  exact M.mem_faces_iff.mpr
    ⟨hsne, u, hu, hse.trans (Finset.mem_powersetCard.mp heu).1⟩

/-- On its closed patch, an ambient barycentric repositioning agrees with the facewise-affine
`PlaneComplex.repositionMap`. -/
theorem ambientRepositionHomeomorph_eq_repositionMap_on_support
    (position' : M.Vertex → Plane)
    (hinj : Function.Injective position')
    (haffTriangle : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (hinterTriangle : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.support =
        M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hinj haffTriangle hinterTriangle).trans
        (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x) :
    Set.EqOn
      (M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
        hsupport hfrontier)
      (M.toPlaneComplex.repositionMap position' hinj
        (fun s hs =>
          (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.affineIndependent
            s hs)
        (fun s hs t ht =>
          (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.face_inter
            s hs t ht))
      M.toPlaneComplex.support := by
  classical
  let K := M.toPlaneComplex
  let N := M.reposition position' hinj haffTriangle hinterTriangle
  have hKpure : K.IsPure2 := by
    simpa only [K] using M.toPlaneComplex_isPure2
  let haff : ∀ s : Finset M.Vertex, s ∈ K.simplexes →
      AffineIndependent ℝ fun v : s => position' v := by
    intro s hs
    exact N.toPlaneComplex.affineIndependent s hs
  let hface : ∀ s : Finset M.Vertex, s ∈ K.simplexes →
      ∀ t : Finset M.Vertex, t ∈ K.simplexes →
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)) :=
    fun s hs t ht => N.toPlaneComplex.face_inter s hs t ht
  intro x hx
  have hxK : x ∈ K.support := by simpa only [K] using hx
  rw [PlaneComplex.support] at hxK
  simp only [Set.mem_iUnion] at hxK
  obtain ⟨s, hs, hxs⟩ := hxK
  obtain ⟨z, hzsupp, hz0, hz1, hzeval⟩ := K.exists_weights_of_mem_cellCarrier hxs
  obtain ⟨u, hu, hsu, hucard⟩ := hKpure s hs
  have hucell : u ∈ K.cells := Finset.mem_filter.mpr ⟨hu, hucard⟩
  have hzu : ∀ v ∉ u, z v = 0 := fun v hv => hzsupp v (fun hvs => hv (hsu hvs))
  let xa : GeometricRealization K.Vertex K.simplexes :=
    ⟨z, ⟨hz0, hz1⟩, s, hs, hzsupp⟩
  let xc : GeometricRealization K.Vertex K.cells :=
    ⟨z, ⟨hz0, hz1⟩, u, hucell, hzu⟩
  have hrmap : K.repositionMap position' hinj haff hface x =
      (K.reposition position' hinj haff hface).baryEval z := by
    rw [← hzeval]
    exact K.repositionMap_apply_realization position' hinj haff hface xa
  have hambient :
      M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
          hsupport hfrontier x = N.toPlaneComplex.baryEval z := by
    rw [ambientRepositionHomeomorph,
      extendHomeomorphByIdentity_apply_mem _ _ _ (by simpa only [K] using hx)]
    have hxc :
        (K.realizationHomeomorph hKpure).symm
          ⟨x, by simpa only [K] using hx⟩ = xc := by
      apply (K.realizationHomeomorph hKpure).injective
      apply Subtype.ext
      simpa [xc] using hzeval.symm
    rw [TriangleMesh.coe_repositionHomeomorph_trans_setCongr_apply, hxc]
  rw [hrmap, hambient]
  rfl

/-- An ambient barycentric repositioning is affine on every face of its source mesh. -/
theorem ambientRepositionHomeomorph_affineOn
    (position' : M.Vertex → Plane)
    (hinj : Function.Injective position')
    (haffTriangle : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (hinterTriangle : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.support =
        M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hinj haffTriangle hinterTriangle).trans
        (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x)
    {s : Finset M.Vertex} (hs : s ∈ M.toPlaneComplex.simplexes) :
    IsAffineOn
      (M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
        hsupport hfrontier)
      (M.toPlaneComplex.cellCarrier s) := by
  let haff : ∀ u : Finset M.Vertex, u ∈ M.toPlaneComplex.simplexes →
      AffineIndependent ℝ fun v : u => position' v :=
    fun u hu =>
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.affineIndependent
        u hu
  let hface : ∀ u : Finset M.Vertex, u ∈ M.toPlaneComplex.simplexes →
      ∀ v : Finset M.Vertex, v ∈ M.toPlaneComplex.simplexes →
      convexHull ℝ (position' '' (u : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (v : Set M.Vertex)) =
        convexHull ℝ (position' '' ((u ∩ v : Finset M.Vertex) : Set M.Vertex)) :=
    fun u hu v hv =>
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.face_inter
        u hu v hv
  obtain ⟨g, hg⟩ := M.toPlaneComplex.repositionMap_affineOn_face
    position' hinj haff hface hs
  refine ⟨g, fun x hx => ?_⟩
  exact (M.ambientRepositionHomeomorph_eq_repositionMap_on_support position' hinj
    haffTriangle hinterTriangle hsupport hfrontier
      (M.toPlaneComplex.cellCarrier_subset_support hs hx)).trans (hg hx)

/-- An ambient barycentric repositioning, together with its original mesh, is a finite PL
homeomorphism on the closed patch. -/
noncomputable def ambientRepositionHomeomorphFinitePL
    (position' : M.Vertex → Plane)
    (hinj : Function.Injective position')
    (haffTriangle : ∀ t ∈ M.triangles,
      AffineIndependent ℝ fun v : t => position' v)
    (hinterTriangle : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (position' '' (s : Set M.Vertex)) ∩
          convexHull ℝ (position' '' (t : Set M.Vertex)) =
        convexHull ℝ (position' '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    (hsupport :
      (M.reposition position' hinj haffTriangle hinterTriangle).toPlaneComplex.support =
        M.toPlaneComplex.support)
    (hfrontier : ∀ x (hx : x ∈ frontier M.toPlaneComplex.support),
      (((M.repositionHomeomorph position' hinj haffTriangle hinterTriangle).trans
        (Homeomorph.setCongr hsupport))
          ⟨x, M.toPlaneComplex.isCompact_support.isClosed.frontier_subset hx⟩).1 = x) :
    FinitePLHomeomorphOn
      (M.ambientRepositionHomeomorph position' hinj haffTriangle hinterTriangle
        hsupport hfrontier)
      M.toPlaneComplex.support where
  complex := M.toPlaneComplex
  support_eq := rfl
  pure := M.toPlaneComplex_isPure2
  affineOn := by
    intro s hs
    exact M.ambientRepositionHomeomorph_affineOn position' hinj haffTriangle
      hinterTriangle hsupport hfrontier hs

end TriangleMesh

/-- The elementary diamond fan move is a finite PL homeomorphism on the diamond. -/
noncomputable def diamondFanAmbientHomeomorphFinitePL (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    FinitePLHomeomorphOn (diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1)
      diamondPatch := by
  refine {
    complex := (diamondFanMesh a ha0 ha1).toPlaneComplex
    support_eq := diamondFanMesh_support a ha0 ha1
    pure := (diamondFanMesh a ha0 ha1).toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  exact (diamondFanMesh a ha0 ha1).ambientRepositionHomeomorph_affineOn
    (diamondFanPosition b) (diamondFanPosition_injective hb0 hb1)
    (diamondFanMesh b hb0 hb1).affineIndependent_triangle
    (diamondFanMesh b hb0 hb1).triangle_inter
    (diamondFanReposition_support_eq_source a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1) hs

theorem diamondFanAmbientHomeomorph_image (a b : ℝ)
    (ha0 : -2 < a) (ha1 : a < 2) (hb0 : -2 < b) (hb1 : b < 2) :
    diamondFanAmbientHomeomorph a b ha0 ha1 hb0 hb1 '' diamondPatch = diamondPatch := by
  rw [← diamondFanMesh_support a ha0 ha1]
  exact extendHomeomorphByIdentity_image
    (diamondFanMesh a ha0 ha1).toPlaneComplex.isCompact_support.isClosed
    (diamondFanPatchHomeomorph a b ha0 ha1 hb0 hb1)
    (diamondFanPatchHomeomorph_fixed_frontier a b ha0 ha1 hb0 hb1)

/-! ## The outer kite coordinate change -/

/-- The affine formula for `thinKiteMap` on the left half-plane. -/
noncomputable def thinKiteLeftAffine (δ : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi ![cartesianX,
      thinKiteScale δ • cartesianY + (2 : ℝ)⁻¹ • cartesianX +
        AffineMap.const ℝ Plane (2 : ℝ)⁻¹])

/-- The affine formula for `thinKiteMap` on the right half-plane. -/
noncomputable def thinKiteRightAffine (δ : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toAffineMap.comp
    (AffineMap.pi ![cartesianX,
      thinKiteScale δ • cartesianY - (2 : ℝ)⁻¹ • cartesianX +
        AffineMap.const ℝ Plane (2 : ℝ)⁻¹])

theorem thinKiteMap_eq_leftAffine (δ : ℝ) {p : Plane} (hp : p 0 ≤ 0) :
    thinKiteMap δ p = thinKiteLeftAffine δ p := by
  apply plane_ext
  · simp [thinKiteMap, thinKiteLeftAffine]
  · simp only [thinKiteMap, planePoint_apply_one]
    rw [show |p 0| = -p 0 from abs_of_nonpos hp]
    simp [thinKiteLeftAffine]
    ring

theorem thinKiteMap_eq_rightAffine (δ : ℝ) {p : Plane} (hp : 0 ≤ p 0) :
    thinKiteMap δ p = thinKiteRightAffine δ p := by
  apply plane_ext
  · simp [thinKiteMap, thinKiteRightAffine]
  · simp only [thinKiteMap, planePoint_apply_one]
    rw [show |p 0| = p 0 from abs_of_nonneg hp]
    simp [thinKiteRightAffine]
    ring

theorem nonpos_zero_of_mem_axisKite_left {lo hi : ℝ} {p : Plane}
    (hp : p ∈ convexHull ℝ
      (axisKitePosition lo hi '' (({0, 2, 3} : Finset (Fin 4)) : Set _))) :
    p 0 ≤ 0 := by
  have hp' : p ∈ {q : Plane | cartesianX q ∈ Set.Iic (0 : ℝ)} := by
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage cartesianX) hp
    rintro q ⟨v, hv, rfl⟩
    fin_cases v <;> simp [axisKitePosition] at hv ⊢
  exact hp'

theorem nonneg_zero_of_mem_axisKite_right {lo hi : ℝ} {p : Plane}
    (hp : p ∈ convexHull ℝ
      (axisKitePosition lo hi '' (({1, 2, 3} : Finset (Fin 4)) : Set _))) :
    0 ≤ p 0 := by
  have hp' : p ∈ {q : Plane | cartesianX q ∈ Set.Ici (0 : ℝ)} := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage cartesianX) hp
    rintro q ⟨v, hv, rfl⟩
    fin_cases v <;> simp [axisKitePosition] at hv ⊢
  exact hp'

/-- The explicit global change from the fixed diamond to a thin kite is finite PL on the
diamond's two-triangle mesh. -/
noncomputable def thinKiteGlobalHomeomorphFinitePL (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (thinKiteGlobalHomeomorph δ hδ) diamondPatch := by
  refine {
    complex := (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).toPlaneComplex
    support_eq := (axisKiteMesh_support (-2) 2 (by norm_num) (by norm_num)).trans
      axisKitePatch_negTwo_two
    pure := (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).toPlaneComplex_isPure2
    affineOn := ?_ }
  intro s hs
  obtain ⟨-, t, ht, hst⟩ :=
    (axisKiteMesh (-2) 2 (by norm_num) (by norm_num)).mem_faces_iff.mp hs
  change Finset (Fin 4) at t
  change t ∈ axisKiteTriangles at ht
  have ht' : t = {0, 2, 3} ∨ t = {1, 2, 3} := by
    simpa [axisKiteTriangles] using ht
  rcases ht' with ht' | ht'
  · subst t
    refine ⟨thinKiteLeftAffine δ, fun p hp => ?_⟩
    change thinKiteMap δ p = thinKiteLeftAffine δ p
    apply thinKiteMap_eq_leftAffine
    apply nonpos_zero_of_mem_axisKite_left
    exact convexHull_mono (Set.image_mono hst) hp
  · subst t
    refine ⟨thinKiteRightAffine δ, fun p hp => ?_⟩
    change thinKiteMap δ p = thinKiteRightAffine δ p
    apply thinKiteMap_eq_rightAffine
    apply nonneg_zero_of_mem_axisKite_right
    exact convexHull_mono (Set.image_mono hst) hp

theorem thinKiteGlobalHomeomorph_image (δ : ℝ) (hδ : 0 < δ) :
    thinKiteGlobalHomeomorph δ hδ '' diamondPatch = thinKitePatch δ := by
  rfl

/-- The normalized thin-kite shelling move is finite PL on its kite patch. -/
noncomputable def thinKiteAmbientHomeomorphFinitePL (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (thinKiteAmbientHomeomorph δ hδ) (thinKitePatch δ) := by
  let outer := thinKiteGlobalHomeomorph δ hδ
  let move := diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  let Fouter := thinKiteGlobalHomeomorphFinitePL δ hδ
  let Fmove := diamondFanAmbientHomeomorphFinitePL
    (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  have houter : outer '' diamondPatch = thinKitePatch δ :=
    thinKiteGlobalHomeomorph_image δ hδ
  have hpull : outer.symm '' thinKitePatch δ = diamondPatch := by
    rw [← houter]
    ext p
    simp
  have hmove : move '' diamondPatch = diamondPatch :=
    diamondFanAmbientHomeomorph_image
      (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  let Fpull := Fouter.symm |>.congrSet houter
  let Fmove' := Fmove.congrSet hpull.symm
  let Ffirst := Fpull.trans Fmove'
  have hfirst : (outer.symm.trans move) '' thinKitePatch δ = diamondPatch := by
    change (fun p => move (outer.symm p)) '' thinKitePatch δ = diamondPatch
    rw [← Set.image_image, hpull, hmove]
  let Fouter' := Fouter.congrSet hfirst.symm
  let Ftotal := Ffirst.trans Fouter'
  apply Ftotal.congrHomeomorph
  apply Homeomorph.ext
  intro p
  rfl

theorem thinKiteAmbientHomeomorph_image (δ : ℝ) (hδ : 0 < δ) :
    thinKiteAmbientHomeomorph δ hδ '' thinKitePatch δ = thinKitePatch δ := by
  let outer := thinKiteGlobalHomeomorph δ hδ
  let move := diamondFanAmbientHomeomorph (thinKiteSource δ) (thinKiteTarget δ)
    (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
    (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  have houter : outer '' diamondPatch = thinKitePatch δ :=
    thinKiteGlobalHomeomorph_image δ hδ
  have hpull : outer.symm '' thinKitePatch δ = diamondPatch := by
    rw [← houter]
    ext p
    simp
  have hmove : move '' diamondPatch = diamondPatch :=
    diamondFanAmbientHomeomorph_image
      (thinKiteSource δ) (thinKiteTarget δ)
      (thinKiteSource_lower hδ) (thinKiteSource_upper hδ)
      (thinKiteTarget_lower hδ) (thinKiteTarget_upper hδ)
  change (fun p => outer (move (outer.symm p))) '' thinKitePatch δ =
    thinKitePatch δ
  rw [← Set.image_image outer (fun p => move (outer.symm p)),
    ← Set.image_image move outer.symm, hpull, hmove, houter]

/-- Affine transport preserves the finite-PL certificate for the local thin-kite move. -/
noncomputable def transportedThinKiteHomeomorphFinitePL
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ)
      (transportedThinKitePatch e δ) := by
  let affine := affineEquivHomeomorph e
  let thin := thinKiteAmbientHomeomorph δ hδ
  let Fthin := thinKiteAmbientHomeomorphFinitePL δ hδ
  let Faff := (affineEquivHomeomorphFinitePL e Fthin.complex Fthin.pure).congrSet
    Fthin.support_eq
  have hpull : affine.symm '' (affine '' thinKitePatch δ) = thinKitePatch δ := by
    ext p
    simp [affine]
  have hthin : thin '' thinKitePatch δ = thinKitePatch δ :=
    thinKiteAmbientHomeomorph_image δ hδ
  let Fpull := Faff.symm
  let Fthin' := Fthin.congrSet hpull.symm
  let Ffirst := Fpull.trans Fthin'
  have hfirst : (affine.symm.trans thin) '' (affine '' thinKitePatch δ) =
      thinKitePatch δ := by
    change (fun p => thin (affine.symm p)) '' (affine '' thinKitePatch δ) =
      thinKitePatch δ
    rw [← Set.image_image, hpull, hthin]
  let Faff' := Faff.congrSet hfirst.symm
  let Ftotal := Ffirst.trans Faff'
  have hhome : (affine.symm.trans thin).trans affine =
      transportedThinKiteHomeomorph e δ hδ := by
    apply Homeomorph.ext
    intro p
    rfl
  exact (Ftotal.congrHomeomorph hhome).congrSet rfl

theorem transportedThinKiteHomeomorph_image
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ) :
    transportedThinKiteHomeomorph e δ hδ '' transportedThinKitePatch e δ =
      transportedThinKitePatch e δ := by
  let affine := affineEquivHomeomorph e
  let thin := thinKiteAmbientHomeomorph δ hδ
  have hpull : affine.symm '' (affine '' thinKitePatch δ) = thinKitePatch δ := by
    ext p
    simp [affine]
  change (fun p => affine (thin (affine.symm p))) '' (affine '' thinKitePatch δ) =
    affine '' thinKitePatch δ
  rw [← Set.image_image affine (fun p => thin (affine.symm p)),
    ← Set.image_image thin affine.symm, hpull,
    thinKiteAmbientHomeomorph_image δ hδ]

/-- A transported local move is finite PL on any finite pure source polyhedron. -/
noncomputable def transportedThinKiteHomeomorphFinitePLOn
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ)
    (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ) K.support :=
  (transportedThinKiteHomeomorphFinitePL e δ hδ).extendByIdentity
    (transportedThinKiteHomeomorph_eqOn_compl e δ hδ) K hKpure

/-- The inverse transported local move is likewise finite PL on any finite pure polyhedron. -/
noncomputable def transportedThinKiteHomeomorphSymmFinitePLOn
    (e : Plane ≃ᵃ[ℝ] Plane) (δ : ℝ) (hδ : 0 < δ)
    (K : PlaneComplex) (hKpure : K.IsPure2) :
    FinitePLHomeomorphOn (transportedThinKiteHomeomorph e δ hδ).symm K.support := by
  let g := transportedThinKiteHomeomorph e δ hδ
  let P := transportedThinKitePatch e δ
  let F := transportedThinKiteHomeomorphFinitePL e δ hδ
  have himage : g '' P = P := transportedThinKiteHomeomorph_image e δ hδ
  let Finv := F.symm |>.congrSet himage
  have hfixInv : Set.EqOn g.symm id Pᶜ := by
    intro p hp
    apply g.symm_apply_eq.mpr
    exact (transportedThinKiteHomeomorph_eqOn_compl e δ hδ hp).symm
  exact Finv.extendByIdentity hfixInv K hKpure

end Moise
end ClassificationOfSurfaces
end Topology
end LeanEval
end
-- ====== end DifferentialGeometry/External/ClassificationOfSurfaces/Moise/PLMoves.lean ======
