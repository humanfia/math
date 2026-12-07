import Submission.CrossModels

noncomputable section

namespace Submission.CrossFaces

open LeanEval.Geometry.SchlafliClassification
open Submission.CrossModels
open Submission.PolytopeFaces

open scoped Topology

/-- Reverse the sign of a signed coordinate label. -/
def opposite {d : ℕ} (p : Fin d × Bool) :
    Fin d × Bool :=
  (p.1, !p.2)

@[simp]
theorem opposite_fst {d : ℕ} (p : Fin d × Bool) :
    (opposite p).1 = p.1 := rfl

@[simp]
theorem opposite_opposite {d : ℕ} (p : Fin d × Bool) :
    opposite (opposite p) = p := by
  cases p with
  | mk i b =>
      cases b <;> rfl

@[simp]
theorem opposite_ne {d : ℕ} (p : Fin d × Bool) :
    opposite p ≠ p := by
  cases p with
  | mk i b =>
      cases b <;> simp [opposite]

@[simp]
theorem signedBasisVertex_opposite {d : ℕ}
    (p : Fin d × Bool) :
    signedBasisVertex (opposite p) =
      -signedBasisVertex p := by
  ext j
  cases p with
  | mk i b =>
      cases b <;>
        by_cases hji : j = i <;>
          simp [opposite, signedBasisVertex, signValue, hji]

private theorem neg_image_crossVertices (d : ℕ) :
    (fun x : E d => -x) ''
      (crossVertices d : Set (E d)) =
      (crossVertices d : Set (E d)) := by
  simp only [coe_crossVertices]
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact
      ⟨opposite p,
        signedBasisVertex_opposite p⟩
  · rintro ⟨p, rfl⟩
    refine
      ⟨signedBasisVertex (opposite p),
        ⟨opposite p, rfl⟩, ?_⟩
    simp

/-- Central reflection maps the cross-polytope onto itself. -/
theorem neg_image_crossPolytope (d : ℕ) (hd : 0 < d) :
    (fun x : E d => -x) ''
        (crossPolytope d hd).toSet =
      (crossPolytope d hd).toSet := by
  rw [crossPolytope_toSet]
  calc
    (fun x : E d => -x) ''
        convexHull ℝ (crossVertices d : Set (E d)) =
        (LinearEquiv.neg ℝ).toLinearMap ''
          convexHull ℝ
            (crossVertices d : Set (E d)) := rfl
    _ = convexHull ℝ
        ((LinearEquiv.neg ℝ).toLinearMap ''
          (crossVertices d : Set (E d))) :=
      (LinearEquiv.neg ℝ).toLinearMap.image_convexHull _
    _ = convexHull ℝ
        ((fun x : E d => -x) ''
          (crossVertices d : Set (E d))) := rfl
    _ = convexHull ℝ
        (crossVertices d : Set (E d)) := by
      rw [neg_image_crossVertices]

theorem neg_mem_crossPolytope_iff {d : ℕ} (hd : 0 < d)
    (x : E d) :
    -x ∈ (crossPolytope d hd).toSet ↔
      x ∈ (crossPolytope d hd).toSet := by
  constructor
  · intro hx
    have hnegneg :
        -(-x) ∈ (crossPolytope d hd).toSet := by
      rw [← neg_image_crossPolytope d hd]
      exact ⟨-x, hx, rfl⟩
    simpa using hnegneg
  · intro hx
    rw [← neg_image_crossPolytope d hd]
    exact ⟨x, hx, rfl⟩

/-- A proper exposed face of a centrally symmetric cross-polytope cannot
contain a pair of opposite vertices. -/
theorem exposedFace_eq_toSet_of_opposite_vertices {d : ℕ}
    (hd : 0 < d)
    {F : Set (E d)}
    (hF : (crossPolytope d hd).IsFace F)
    {p : Fin d × Bool}
    (hp : signedBasisVertex p ∈ F)
    (hop : signedBasisVertex (opposite p) ∈ F) :
    F = (crossPolytope d hd).toSet := by
  rcases hF.1 hF.2 with ⟨l, hface⟩
  have hpData := hp
  have hopData := hop
  rw [hface] at hpData hopData
  have hvertex :
      signedBasisVertex p ∈
        (crossPolytope d hd).toSet :=
    hpData.1
  have hopVertex :
      signedBasisVertex (opposite p) ∈
        (crossPolytope d hd).toSet :=
    hopData.1
  have hle :
      l (signedBasisVertex (opposite p)) ≤
        l (signedBasisVertex p) :=
    hpData.2 _ hopVertex
  have hge :
      l (signedBasisVertex p) ≤
        l (signedBasisVertex (opposite p)) :=
    hopData.2 _ hvertex
  have hlzero :
      l (signedBasisVertex p) = 0 := by
    rw [signedBasisVertex_opposite, map_neg] at hle hge
    linarith
  have hallzero :
      ∀ x ∈ (crossPolytope d hd).toSet, l x = 0 := by
    intro x hx
    have hupper : l x ≤ 0 := by
      simpa only [hlzero] using hpData.2 x hx
    have hnegUpper : l (-x) ≤ 0 := by
      simpa only [hlzero] using
        hpData.2 (-x)
          ((neg_mem_crossPolytope_iff hd x).2 hx)
    rw [map_neg] at hnegUpper
    linarith
  rw [hface]
  apply Set.Subset.antisymm
  · exact fun _ hx => hx.1
  · intro x hx
    refine ⟨hx, ?_⟩
    intro y hy
    rw [hallzero x hx, hallzero y hy]

/-- Signed labels of the cross-polytope vertices contained in a set. -/
noncomputable def faceSignedIndices {d : ℕ}
    (F : Set (E d)) : Finset (Fin d × Bool) := by
  classical
  exact Finset.univ.filter fun p =>
    signedBasisVertex p ∈ F

@[simp]
theorem mem_faceSignedIndices {d : ℕ}
    (F : Set (E d)) (p : Fin d × Bool) :
    p ∈ faceSignedIndices F ↔
      signedBasisVertex p ∈ F := by
  classical
  simp [faceSignedIndices]

/-- The generic face-vertex finset agrees with the image of the signed
labels contained in the face. -/
theorem faceVertices_eq_image_faceSignedIndices {d : ℕ}
    (hd : 0 < d) (F : Set (E d)) :
    faceVertices (crossPolytope d hd) F =
      (faceSignedIndices F).image signedBasisVertex := by
  classical
  ext x
  simp only [mem_faceVertices, crossPolytope,
    Finset.mem_image, mem_faceSignedIndices]
  constructor
  · rintro ⟨hxVertices, hxF⟩
    rcases Finset.mem_image.mp hxVertices with
      ⟨p, _, rfl⟩
    exact ⟨p, hxF, rfl⟩
  · rintro ⟨p, hpF, rfl⟩
    exact
      ⟨Finset.mem_image.mpr
        ⟨p, Finset.mem_univ p, rfl⟩, hpF⟩

/-- A finite signed set contains no opposite pair. -/
def HasNoOpposites {d : ℕ}
    (s : Finset (Fin d × Bool)) : Prop :=
  ∀ p ∈ s, opposite p ∉ s

theorem coordinate_injective_of_noOpposites {d : ℕ}
    {s : Finset (Fin d × Bool)}
    (hs : HasNoOpposites s) :
    Function.Injective (fun p : s => p.1.1) := by
  rintro ⟨⟨i, b⟩, hib⟩ ⟨⟨j, c⟩, hjc⟩ hij
  simp only at hij
  subst j
  apply Subtype.ext
  cases b <;> cases c
  · rfl
  · exact
      (hs (i, false) hib
        (by simpa [opposite] using hjc)).elim
  · exact
      (hs (i, true) hib
        (by simpa [opposite] using hjc)).elim
  · rfl

/-- Signed basis vertices with no opposite pair form an orthonormal
family. -/
theorem orthonormal_signedBasisVertex_of_noOpposites {d : ℕ}
    {s : Finset (Fin d × Bool)}
    (hs : HasNoOpposites s) :
    Orthonormal ℝ
      (fun p : s => signedBasisVertex p.1) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  by_cases hpq : p = q
  · subst q
    rcases p with ⟨⟨i, b⟩, hib⟩
    cases b <;>
      simp [signedBasisVertex]
  · have hcoord : p.1.1 ≠ q.1.1 := by
      intro h
      exact hpq
        (coordinate_injective_of_noOpposites hs h)
    simp [signedBasisVertex,
      EuclideanSpace.inner_single_left, hcoord, hpq]

/-- Consequently, such a signed vertex set is affinely independent. -/
theorem affineIndependent_signedBasisVertex_of_noOpposites {d : ℕ}
    {s : Finset (Fin d × Bool)}
    (hs : HasNoOpposites s) :
    AffineIndependent ℝ
      (fun p : s => signedBasisVertex p.1) :=
  (orthonormal_signedBasisVertex_of_noOpposites hs).linearIndependent.affineIndependent

/-- Signed indices in any flag face contain no opposite pair. -/
theorem flagFaceSignedIndices_hasNoOpposites {d : ℕ}
    (hd : 0 < d)
    (F : (crossPolytope d hd).Flag) (k : Fin d) :
    HasNoOpposites (faceSignedIndices (F.face k)) := by
  intro p hp hop
  have hfaceEq :=
    exposedFace_eq_toSet_of_opposite_vertices hd
      (F.isFace k)
      ((mem_faceSignedIndices (F.face k) p).1 hp)
      ((mem_faceSignedIndices (F.face k)
        (opposite p)).1 hop)
  have hdim := F.dim_eq k
  rw [hfaceEq] at hdim
  have hfull :
      ConvexPolytope.faceDim
          (crossPolytope d hd).toSet = d :=
    crossPolytope_isFullDim d hd
  rw [hfull] at hdim
  omega

/-- Every flag face is the convex hull of its signed basis vertices. -/
theorem flagFace_eq_convexHull_signedVertices {d : ℕ}
    (hd : 0 < d)
    (F : (crossPolytope d hd).Flag) (k : Fin d) :
    F.face k =
      convexHull ℝ
        (((faceSignedIndices (F.face k)).image
          signedBasisVertex : Finset (E d)) : Set (E d)) := by
  rw [← faceVertices_eq_image_faceSignedIndices hd]
  exact exposedFace_eq_convexHull_faceVertices
    (crossPolytope d hd) (F.isFace k).1 (F.isFace k).2

/-- The face at rank `k` contains exactly `k+1` signed basis vertices. -/
theorem flagFaceSignedIndices_card {d : ℕ}
    (hd : 0 < d)
    (F : (crossPolytope d hd).Flag) (k : Fin d) :
    (faceSignedIndices (F.face k)).card = k.val + 1 := by
  classical
  let s := faceSignedIndices (F.face k)
  have hsNo : HasNoOpposites s :=
    flagFaceSignedIndices_hasNoOpposites hd F k
  have hsNonempty : s.Nonempty := by
    have hvertices :=
      faceVertices_nonempty (crossPolytope d hd)
        (F.isFace k).1 (F.isFace k).2
    rw [faceVertices_eq_image_faceSignedIndices hd] at hvertices
    exact Finset.image_nonempty.mp hvertices
  have hcardPos : 0 < s.card :=
    Finset.card_pos.mpr hsNonempty
  let n := s.card - 1
  have hcard : s.card = n + 1 := by
    dsimp only [n]
    omega
  have hfinrank :
      Module.finrank ℝ
          (vectorSpan ℝ
            ((s.image signedBasisVertex :
              Finset (E d)) : Set (E d))) = n := by
    let f : s → E d := fun p => signedBasisVertex p.1
    have hf : AffineIndependent ℝ f := by
      simpa only [f] using
        affineIndependent_signedBasisVertex_of_noOpposites hsNo
    have hrange :
        Set.range f =
          ((s.image signedBasisVertex :
            Finset (E d)) : Set (E d)) := by
      ext x
      simp [f]
    rw [← hrange]
    apply hf.finrank_vectorSpan
    simpa using hcard
  have hspan :
      vectorSpan ℝ (F.face k) =
        vectorSpan ℝ
          ((s.image signedBasisVertex :
            Finset (E d)) : Set (E d)) := by
    rw [flagFace_eq_convexHull_signedVertices hd F k]
    rw [← direction_affineSpan, ← direction_affineSpan,
      affineSpan_convexHull]
  have hdim := F.dim_eq k
  rw [ConvexPolytope.faceDim, hspan, hfinrank] at hdim
  change s.card = k.val + 1
  omega

/-- Face signed-index sets are nested along a flag. -/
theorem flagFaceSignedIndices_mono {d : ℕ}
    (hd : 0 < d)
    (F : (crossPolytope d hd).Flag)
    {i j : Fin d} (hij : i ≤ j) :
    faceSignedIndices (F.face i) ⊆
      faceSignedIndices (F.face j) := by
  intro p hp
  rw [mem_faceSignedIndices] at hp ⊢
  rcases hij.eq_or_lt with rfl | hlt
  · exact hp
  · exact (F.strict_mono i j hlt).1 hp

end Submission.CrossFaces
