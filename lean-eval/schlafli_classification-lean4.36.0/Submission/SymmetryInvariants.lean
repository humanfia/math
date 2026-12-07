import Submission.PolytopeFaces
import Submission.Similarity

noncomputable section


namespace Submission.SymmetryInvariants

open LeanEval.Geometry.SchlafliClassification
open Submission.Similarity

open scoped Topology

/-- Affine isometries transport exposed sets. Translation contributes
the same additive offset to the exposing functional at every point,
so it does not affect its maximizers. -/
theorem affineIsometry_image_isExposed {d : ℕ}
    (φ : ConvexPolytope.Isom d)
    {A F : Set (E d)} (hF : IsExposed ℝ A F) :
    IsExposed ℝ
      ((φ : E d → E d) '' A)
      ((φ : E d → E d) '' F) := by
  intro himageNonempty
  have hFne : F.Nonempty := by
    rcases himageNonempty with ⟨_, x, hx, rfl⟩
    exact ⟨x, hx⟩
  rcases hF hFne with ⟨l, hl⟩
  let l' : StrongDual ℝ (E d) :=
    l.comp φ.symm.linearIsometryEquiv.toContinuousLinearMap
  have hl' (x : E d) :
      l' (φ x) = l x - l (φ.symm 0) := by
    have hlinear :
        φ.symm.linearIsometryEquiv (φ x) =
          x - φ.symm 0 := by
      simpa using φ.symm.map_vsub (φ x) 0
    simp [l', hlinear]
  refine ⟨l', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl] at hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hl' y, hl' x]
    exact sub_le_sub_right (hx.2 y hy) _
  · rintro _ ⟨⟨x, hx, rfl⟩, hmax⟩
    refine ⟨x, ?_, rfl⟩
    rw [hl]
    refine ⟨hx, ?_⟩
    intro y hy
    have h := hmax (φ y) ⟨y, hy, rfl⟩
    rw [hl' y, hl' x] at h
    exact (sub_le_sub_iff_right _).mp h

/-- An affine isometry preserves affine dimension. -/
theorem affineIsometry_faceDim_image {d : ℕ}
    (φ : ConvexPolytope.Isom d) (F : Set (E d)) :
    ConvexPolytope.faceDim
        ((φ : E d → E d) '' F) =
      ConvexPolytope.faceDim F := by
  unfold ConvexPolytope.faceDim
  change
    Module.finrank ℝ
        (vectorSpan ℝ
          ((φ.toAffineEquiv.toAffineMap : E d → E d) '' F)) =
      Module.finrank ℝ (vectorSpan ℝ F)
  rw [← φ.toAffineEquiv.toAffineMap.map_vectorSpan]
  exact
    φ.linearIsometryEquiv.toLinearEquiv.finrank_map_eq
      (vectorSpan ℝ F)

/-- A symmetry of a convex polytope permutes its vertices. -/
theorem symmetry_image_vertices {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) :
    (φ : E d → E d) '' (P.vertices : Set (E d)) =
      (P.vertices : Set (E d)) := by
  calc
    (φ : E d → E d) '' (P.vertices : Set (E d)) =
        φ.toAffineEquiv ''
          Set.extremePoints ℝ P.toSet := by
      rw [P.vertices_eq_extremePoints]
      rfl
    _ = Set.extremePoints ℝ
          (φ.toAffineEquiv '' P.toSet) :=
      affineEquiv_image_extremePoints φ.toAffineEquiv P.toSet
    _ = Set.extremePoints ℝ P.toSet := by
      rw [show φ.toAffineEquiv '' P.toSet = P.toSet from hφ]
    _ = (P.vertices : Set (E d)) :=
      P.vertices_eq_extremePoints.symm

/-- Finset form of `symmetry_image_vertices`. -/
theorem symmetry_image_vertices_finset {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) :
    P.vertices.image φ = P.vertices := by
  classical
  apply Finset.coe_injective
  simpa using symmetry_image_vertices P φ hφ

/-- Full-dimensionality makes the vertex set affinely span the ambient
Euclidean space. -/
theorem affineSpan_vertices_eq_top {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) :
    affineSpan ℝ (P.vertices : Set (E d)) = ⊤ := by
  apply
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (E d) (E d)
      (Finset.coe_nonempty.mpr P.vertices_nonempty)).2
  apply Submodule.eq_top_of_finrank_eq
  have hspan :
      vectorSpan ℝ (P.vertices : Set (E d)) =
        vectorSpan ℝ P.toSet := by
    calc
      vectorSpan ℝ (P.vertices : Set (E d)) =
          (affineSpan ℝ
            (P.vertices : Set (E d))).direction :=
        (direction_affineSpan ℝ
          (P.vertices : Set (E d))).symm
      _ = (affineSpan ℝ P.toSet).direction := by
        rw [ConvexPolytope.toSet, affineSpan_convexHull]
      _ = vectorSpan ℝ P.toSet :=
        direction_affineSpan ℝ P.toSet
  rw [hspan]
  calc
    Module.finrank ℝ (vectorSpan ℝ P.toSet) = d := hP
    _ = Module.finrank ℝ (E d) := by simp

/-- Two affine isometries agreeing on all vertices of a
full-dimensional polytope are equal. -/
theorem affineIsometry_eq_of_eq_on_vertices {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (φ ψ : ConvexPolytope.Isom d)
    (h : ∀ v ∈ P.vertices, φ v = ψ v) :
    φ = ψ := by
  apply AffineIsometryEquiv.toAffineEquiv_injective
  apply AffineEquiv.ext_on
    (affineSpan_vertices_eq_top P hP)
  intro v hv
  exact h v hv

/-- The affine symmetries of a fixed polytope form a subgroup of the
ambient affine-isometry group. -/
def symmetrySubgroup {d : ℕ} (P : ConvexPolytope d) :
    Subgroup (ConvexPolytope.Isom d) where
  carrier := {φ | P.isSymmetry φ}
  one_mem' := by
    show P.isSymmetry 1
    rw [ConvexPolytope.isSymmetry]
    change (id : E d → E d) '' P.toSet = P.toSet
    exact Set.image_id P.toSet
  mul_mem' := by
    intro φ ψ hφ hψ
    show P.isSymmetry (φ * ψ)
    change (φ : E d → E d) '' P.toSet = P.toSet at hφ
    change (ψ : E d → E d) '' P.toSet = P.toSet at hψ
    rw [ConvexPolytope.isSymmetry, AffineIsometryEquiv.coe_mul]
    calc
      ((φ : E d → E d) ∘ (ψ : E d → E d)) '' P.toSet =
          (φ : E d → E d) ''
            ((ψ : E d → E d) '' P.toSet) :=
        by
          rw [Set.image_image]
          rfl
      _ = P.toSet := by rw [hψ, hφ]
  inv_mem' := by
    intro φ hφ
    show P.isSymmetry φ⁻¹
    change (φ : E d → E d) '' P.toSet = P.toSet at hφ
    change (φ.symm : E d → E d) '' P.toSet = P.toSet
    calc
      (φ.symm : E d → E d) '' P.toSet =
          (φ.symm : E d → E d) ''
            ((φ : E d → E d) '' P.toSet) := by
              rw [hφ]
      _ = P.toSet := by
        rw [Set.image_image]
        simp

/-- The type of affine symmetries of a fixed polytope. -/
abbrev Symmetry {d : ℕ} (P : ConvexPolytope d) :=
  symmetrySubgroup P

/-- The action of a symmetry on the finite vertex subtype. -/
noncomputable def symmetryVertexMap {d : ℕ}
    (P : ConvexPolytope d) :
    Symmetry P → (P.vertices → P.vertices) :=
  fun φ v =>
    ⟨φ.1 v, by
      classical
      have hmem :
          φ.1 v.1 ∈
            (φ.1 : E d → E d) ''
              (P.vertices : Set (E d)) :=
        ⟨v.1, v.2, rfl⟩
      exact
        (Set.ext_iff.mp
          (symmetry_image_vertices P φ.1 (show P.isSymmetry φ.1 from φ.2))
          (φ.1 v.1)).mp hmem⟩

/-- For a full-dimensional polytope, the vertex action faithfully
embeds its symmetry type in a finite function type. -/
theorem symmetryVertexMap_injective {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) :
    Function.Injective (symmetryVertexMap P) := by
  intro φ ψ hφψ
  apply Subtype.ext
  apply affineIsometry_eq_of_eq_on_vertices P hP
  intro v hv
  have h := congrFun hφψ ⟨v, hv⟩
  exact congrArg Subtype.val h

/-- A full-dimensional finite polytope has only finitely many affine
isometric symmetries. -/
theorem finite_symmetry {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) :
    Finite (Symmetry P) :=
  Finite.of_injective (symmetryVertexMap P)
    (symmetryVertexMap_injective P hP)

/-- The barycenter of the vertex set of a convex polytope. -/
noncomputable def vertexCentroid {d : ℕ}
    (P : ConvexPolytope d) : E d :=
  P.vertices.centroid ℝ id

private theorem affineIsometry_map_vertexCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d) :
    φ (vertexCentroid P) =
      P.vertices.centroid ℝ (fun x => φ x) := by
  change
    φ (P.vertices.affineCombination ℝ id
        (P.vertices.centroidWeights ℝ)) =
      P.vertices.affineCombination ℝ (fun x => φ x)
        (P.vertices.centroidWeights ℝ)
  calc
    φ (P.vertices.affineCombination ℝ id
        (P.vertices.centroidWeights ℝ)) =
        φ.toAffineEquiv
          (P.vertices.affineCombination ℝ id
            (P.vertices.centroidWeights ℝ)) := rfl
    _ = P.vertices.affineCombination ℝ
          (φ.toAffineEquiv ∘ id)
          (P.vertices.centroidWeights ℝ) :=
      P.vertices.map_affineCombination
        id (P.vertices.centroidWeights ℝ)
        (P.vertices.sum_centroidWeights_eq_one_of_nonempty
          ℝ P.vertices_nonempty)
        φ.toAffineEquiv.toAffineMap
    _ = P.vertices.affineCombination ℝ (fun x => φ x)
          (P.vertices.centroidWeights ℝ) := by
      congr 1

/-- Every symmetry fixes the barycenter of the vertices. -/
theorem symmetry_vertexCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) :
    φ (vertexCentroid P) = vertexCentroid P := by
  rw [affineIsometry_map_vertexCentroid]
  have himage :
      id '' (P.vertices : Set (E d)) =
        (fun x : E d => φ x) '' (P.vertices : Set (E d)) := by
    rw [Set.image_id, symmetry_image_vertices P φ hφ]
  have hcentroid :=
    P.vertices.centroid_eq_of_inj_on_of_image_eq
      (s₂ := P.vertices) ℝ
      (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => φ.injective h)
      himage
  exact hcentroid.symm

/-- Symmetries preserve distance from the vertex barycenter. -/
theorem symmetry_dist_vertexCentroid {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (x : E d) :
    dist (φ x) (vertexCentroid P) =
      dist x (vertexCentroid P) := by
  have hcentroid := symmetry_vertexCentroid P φ hφ
  calc
    dist (φ x) (vertexCentroid P) =
        dist (φ x) (φ (vertexCentroid P)) := by rw [hcentroid]
    _ = dist x (vertexCentroid P) :=
      φ.isometry.dist_eq x (vertexCentroid P)

/-- After translating the fixed vertex centroid to the origin, an affine
symmetry acts by its linear isometry. -/
theorem symmetry_centered_apply {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (x : E d) :
    φ.linearIsometryEquiv (x - vertexCentroid P) =
      φ x - vertexCentroid P := by
  calc
    φ.linearIsometryEquiv (x - vertexCentroid P) =
        φ x - φ (vertexCentroid P) :=
      φ.map_vsub x (vertexCentroid P)
    _ = φ x - vertexCentroid P := by
      rw [symmetry_vertexCentroid P φ hφ]

/-- A symmetry sends a face of a polytope to another face of the same
polytope. -/
theorem symmetry_image_isFace {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F : Set (E d)}
    (hF : P.IsFace F) :
    P.IsFace ((φ : E d → E d) '' F) := by
  refine ⟨?_, hF.2.image φ⟩
  rw [← hφ]
  exact affineIsometry_image_isExposed φ hF.1

/-- The image of a flag under a polytope symmetry. -/
noncomputable def mapFlag {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F : P.Flag) :
    P.Flag where
  face k := (φ : E d → E d) '' F.face k
  isFace k := symmetry_image_isFace P φ hφ (F.isFace k)
  dim_eq k := by
    rw [affineIsometry_faceDim_image, F.dim_eq k]
  strict_mono i j hij := by
    have hstrict := F.strict_mono i j hij
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨Set.image_mono hstrict.1, ?_⟩
    intro heq
    apply hstrict.2
    rw [φ.injective.image_injective heq]

@[simp]
theorem mapFlag_face {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F : P.Flag) (k : Fin d) :
    (mapFlag P φ hφ F).face k =
      (φ : E d → E d) '' F.face k :=
  rfl

end Submission.SymmetryInvariants
