import Submission.CoordinateChains

noncomputable section

namespace Submission.CubeRegular

open LeanEval.Geometry.SchlafliClassification
open Submission.CubeModels
open Submission.CubeFaces
open Submission.CubeFaceDimension
open Submission.CubeFlags
open Submission.CoordinateChains

/-- The one-dimensional sign choice matching the anchor vertices of two
cube flags after reindexing coordinates. -/
noncomputable def coordinateSign {d : ℕ}
    (F G : (cube d).Flag) (anchor i : Fin d) :
    ℝ ≃ₗᵢ[ℝ] ℝ :=
  if flagBase F anchor i =
      flagBase G anchor (flagCoordinateEquiv F G i) then
    LinearIsometryEquiv.refl ℝ ℝ
  else
    LinearIsometryEquiv.neg ℝ

private theorem neg_eq_of_distinct_signs {a b : ℝ}
    (ha : a ∈ ({-1, 1} : Set ℝ))
    (hb : b ∈ ({-1, 1} : Set ℝ))
    (hab : a ≠ b) :
    -a = b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · norm_num
  · rcases hb with rfl | rfl
    · norm_num
    · exact (hab rfl).elim

@[simp]
theorem coordinateSign_anchor {d : ℕ}
    (F G : (cube d).Flag) (anchor i : Fin d) :
    coordinateSign F G anchor i (flagBase F anchor i) =
      flagBase G anchor (flagCoordinateEquiv F G i) := by
  rw [coordinateSign]
  split_ifs with h
  · simpa using h
  · simpa using
      neg_eq_of_distinct_signs
        (flagBase_sign F anchor i)
        (flagBase_sign G anchor
          (flagCoordinateEquiv F G i)) h

theorem coordinateSign_mem_Icc {d : ℕ}
    (F G : (cube d).Flag) (anchor i : Fin d)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    coordinateSign F G anchor i x ∈
      Set.Icc (-1 : ℝ) 1 := by
  rw [coordinateSign]
  split_ifs
  · simpa
  · change -x ∈ Set.Icc (-1 : ℝ) 1
    exact And.intro (by linarith [hx.2]) (by linarith [hx.1])

@[simp]
theorem coordinateSign_involutive {d : ℕ}
    (F G : (cube d).Flag) (anchor i : Fin d)
    (x : ℝ) :
    coordinateSign F G anchor i
        (coordinateSign F G anchor i x) = x := by
  rw [coordinateSign]
  split_ifs <;> simp

/-- Independently flip the source coordinates to match the target anchor
vertex. -/
noncomputable def signIsometry {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d) :
    E d ≃ₗᵢ[ℝ] E d :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => coordinateSign F G anchor i)

/-- Flip signs and then apply the permutation induced by the two flags'
free-coordinate chains. -/
noncomputable def flagLinearIsometry {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d) :
    E d ≃ₗᵢ[ℝ] E d :=
  (signIsometry F G anchor).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (flagCoordinateEquiv F G))

@[simp]
theorem flagLinearIsometry_apply {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (x : E d) (j : Fin d) :
    flagLinearIsometry F G anchor x j =
      coordinateSign F G anchor
        ((flagCoordinateEquiv F G).symm j)
        (x ((flagCoordinateEquiv F G).symm j)) := by
  rfl

@[simp]
theorem flagLinearIsometry_functionToEuclidean_apply {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (x : Fin d → ℝ) (j : Fin d) :
    flagLinearIsometry F G anchor
        (functionToEuclidean d x) j =
      coordinateSign F G anchor
        ((flagCoordinateEquiv F G).symm j)
        (x ((flagCoordinateEquiv F G).symm j)) := by
  rfl

/-- The coordinate function underlying the signed permutation. -/
noncomputable def flagTransform {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j =>
    coordinateSign F G anchor
      ((flagCoordinateEquiv F G).symm j)
      (x ((flagCoordinateEquiv F G).symm j))

/-- The explicit inverse coordinate function. -/
noncomputable def flagInverseTransform {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i =>
    coordinateSign F G anchor i
      (y (flagCoordinateEquiv F G i))

@[simp]
theorem flagTransform_inverse {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (y : Fin d → ℝ) :
    flagTransform F G anchor
        (flagInverseTransform F G anchor y) = y := by
  funext j
  simp [flagTransform, flagInverseTransform]

@[simp]
theorem flagInverseTransform_transform {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (x : Fin d → ℝ) :
    flagInverseTransform F G anchor
        (flagTransform F G anchor x) = x := by
  funext i
  simp [flagTransform, flagInverseTransform]

theorem flagTransform_mem_functionBox {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    {x : Fin d → ℝ} (hx : x ∈ functionBox d) :
    flagTransform F G anchor x ∈ functionBox d := by
  rw [functionBox, Set.mem_univ_pi] at hx ⊢
  intro j
  exact coordinateSign_mem_Icc F G anchor _
    (hx ((flagCoordinateEquiv F G).symm j))

theorem flagInverseTransform_mem_functionBox {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    {y : Fin d → ℝ} (hy : y ∈ functionBox d) :
    flagInverseTransform F G anchor y ∈ functionBox d := by
  rw [functionBox, Set.mem_univ_pi] at hy ⊢
  intro i
  exact coordinateSign_mem_Icc F G anchor i
    (hy (flagCoordinateEquiv F G i))

private theorem anchor_face_subset {d : ℕ}
    (F : (cube d).Flag) (anchor : Fin d)
    (hanchor : anchor.val = 0) (k : Fin d) :
    F.face anchor ⊆ F.face k := by
  by_cases h : anchor = k
  · subst k
    exact Set.Subset.rfl
  · exact (F.strict_mono anchor k
      (Fin.mk_lt_mk.mpr (by omega))).1

private theorem flagBase_mem_coordinateFace {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    flagBase F k ∈
      coordinateFace (flagFree F k) (flagBase F k) := by
  have hbaseIcc :
      ∀ i, flagBase F k i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (flagBase_sign F k i)
  apply (mem_coordinateFace_iff hbaseIcc).2
  refine ⟨?_, fun _ _ => rfl⟩
  rw [functionBox, Set.mem_univ_pi]
  exact hbaseIcc

/-- Every later fixed sign in a flag agrees with the flag's rank-zero
anchor vertex. -/
theorem flagBase_eq_anchor_of_not_free {d : ℕ}
    (F : (cube d).Flag) (anchor : Fin d)
    (hanchor : anchor.val = 0) (k i : Fin d)
    (hi : i ∉ flagFree F k) :
    flagBase F k i = flagBase F anchor i := by
  have hanchorMem :
      functionToEuclidean d (flagBase F anchor) ∈
        F.face anchor := by
    rw [flagFace_eq F anchor]
    exact
      ⟨flagBase F anchor,
        flagBase_mem_coordinateFace F anchor, rfl⟩
  have hlaterMem :
      functionToEuclidean d (flagBase F anchor) ∈
        F.face k :=
    anchor_face_subset F anchor hanchor k hanchorMem
  rw [flagFace_eq F k] at hlaterMem
  rcases hlaterMem with ⟨x, hx, hxeq⟩
  have hxEqBase : x = flagBase F anchor :=
    (functionToEuclidean d).injective hxeq
  subst x
  exact
    (((mem_coordinateFace_iff
      (fun j => sign_mem_Icc (flagBase_sign F k j))).1 hx).2
        i hi).symm

theorem mem_flagFree_equiv_iff {d : ℕ}
    (F G : (cube d).Flag) (k i : Fin d) :
    flagCoordinateEquiv F G i ∈ flagFree G k ↔
      i ∈ flagFree F k := by
  rw [← image_flagFree_flagCoordinateEquiv F G k]
  simp

theorem mem_flagFree_symm_iff {d : ℕ}
    (F G : (cube d).Flag) (k j : Fin d) :
    (flagCoordinateEquiv F G).symm j ∈ flagFree F k ↔
      j ∈ flagFree G k := by
  rw [← mem_flagFree_equiv_iff F G k
    ((flagCoordinateEquiv F G).symm j)]
  simp

/-- The signed coordinate permutation sends every coordinate description
in the source flag into the corresponding description in the target
flag. -/
theorem flagTransform_mem_coordinateFace {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (hanchor : anchor.val = 0) (k : Fin d)
    {x : Fin d → ℝ}
    (hx : x ∈ coordinateFace (flagFree F k) (flagBase F k)) :
    flagTransform F G anchor x ∈
      coordinateFace (flagFree G k) (flagBase G k) := by
  have hxData :=
    (mem_coordinateFace_iff
      (fun i => sign_mem_Icc (flagBase_sign F k i))).1 hx
  apply (mem_coordinateFace_iff
    (fun j => sign_mem_Icc (flagBase_sign G k j))).2
  refine
    ⟨flagTransform_mem_functionBox F G anchor hxData.1, ?_⟩
  intro j hj
  let i := (flagCoordinateEquiv F G).symm j
  have hi : i ∉ flagFree F k := by
    intro hi
    exact hj ((mem_flagFree_symm_iff F G k j).mp hi)
  calc
    flagTransform F G anchor x j =
        coordinateSign F G anchor i (x i) := rfl
    _ = coordinateSign F G anchor i (flagBase F k i) := by
      rw [hxData.2 i hi]
    _ = coordinateSign F G anchor i
        (flagBase F anchor i) := by
      rw [flagBase_eq_anchor_of_not_free
        F anchor hanchor k i hi]
    _ = flagBase G anchor (flagCoordinateEquiv F G i) :=
      coordinateSign_anchor F G anchor i
    _ = flagBase G anchor j := by
      simp [i]
    _ = flagBase G k j :=
      (flagBase_eq_anchor_of_not_free
        G anchor hanchor k j hj).symm

/-- The explicit inverse transform sends a target flag face back into the
corresponding source flag face. -/
theorem flagInverseTransform_mem_coordinateFace {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (hanchor : anchor.val = 0) (k : Fin d)
    {y : Fin d → ℝ}
    (hy : y ∈ coordinateFace (flagFree G k) (flagBase G k)) :
    flagInverseTransform F G anchor y ∈
      coordinateFace (flagFree F k) (flagBase F k) := by
  have hyData :=
    (mem_coordinateFace_iff
      (fun j => sign_mem_Icc (flagBase_sign G k j))).1 hy
  apply (mem_coordinateFace_iff
    (fun i => sign_mem_Icc (flagBase_sign F k i))).2
  refine
    ⟨flagInverseTransform_mem_functionBox
      F G anchor hyData.1, ?_⟩
  intro i hi
  have htarget :
      flagCoordinateEquiv F G i ∉ flagFree G k := by
    intro hfree
    exact hi ((mem_flagFree_equiv_iff F G k i).mp hfree)
  calc
    flagInverseTransform F G anchor y i =
        coordinateSign F G anchor i
          (y (flagCoordinateEquiv F G i)) := rfl
    _ = coordinateSign F G anchor i
        (flagBase G k (flagCoordinateEquiv F G i)) := by
      rw [hyData.2 _ htarget]
    _ = coordinateSign F G anchor i
        (flagBase G anchor (flagCoordinateEquiv F G i)) := by
      rw [flagBase_eq_anchor_of_not_free
        G anchor hanchor k _ htarget]
    _ = coordinateSign F G anchor i
        (coordinateSign F G anchor i
          (flagBase F anchor i)) := by
      rw [coordinateSign_anchor]
    _ = flagBase F anchor i :=
      coordinateSign_involutive F G anchor i _
    _ = flagBase F k i :=
      (flagBase_eq_anchor_of_not_free
        F anchor hanchor k i hi).symm

@[simp]
theorem flagLinearIsometry_functionToEuclidean {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (x : Fin d → ℝ) :
    flagLinearIsometry F G anchor (functionToEuclidean d x) =
      functionToEuclidean d (flagTransform F G anchor x) := by
  ext j
  rfl

/-- The induced Euclidean isometry maps corresponding flag faces
exactly, not merely by inclusion. -/
theorem flagLinearIsometry_image_coordinateFace {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d)
    (hanchor : anchor.val = 0) (k : Fin d) :
    (flagLinearIsometry F G anchor : E d → E d) ''
        (functionToEuclidean d ''
          coordinateFace (flagFree F k) (flagBase F k)) =
      functionToEuclidean d ''
        coordinateFace (flagFree G k) (flagBase G k) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine
      ⟨flagTransform F G anchor x,
        flagTransform_mem_coordinateFace
          F G anchor hanchor k hx, ?_⟩
    exact flagLinearIsometry_functionToEuclidean
      F G anchor x
  · rintro ⟨y, hy, rfl⟩
    let x := flagInverseTransform F G anchor y
    refine
      ⟨functionToEuclidean d x,
        ⟨x, flagInverseTransform_mem_coordinateFace
          F G anchor hanchor k hy, rfl⟩, ?_⟩
    rw [flagLinearIsometry_functionToEuclidean]
    simp [x]

/-- The signed coordinate permutation maps the whole cube box onto
itself. -/
theorem flagLinearIsometry_image_functionBox {d : ℕ}
    (F G : (cube d).Flag) (anchor : Fin d) :
    (flagLinearIsometry F G anchor : E d → E d) ''
        (functionToEuclidean d '' functionBox d) =
      functionToEuclidean d '' functionBox d := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine
      ⟨flagTransform F G anchor x,
        flagTransform_mem_functionBox F G anchor hx, ?_⟩
    exact flagLinearIsometry_functionToEuclidean
      F G anchor x
  · rintro ⟨y, hy, rfl⟩
    let x := flagInverseTransform F G anchor y
    refine
      ⟨functionToEuclidean d x,
        ⟨x, flagInverseTransform_mem_functionBox
          F G anchor hy, rfl⟩, ?_⟩
    rw [flagLinearIsometry_functionToEuclidean]
    simp [x]

/-- Every coordinate hypercube is regular. -/
theorem regularCube_isRegular (d : ℕ) :
    (cube d).IsRegular := by
  refine ⟨cube_isFullDim d, ?_⟩
  intro F G
  by_cases hd : d = 0
  · subst d
    refine
      ⟨AffineIsometryEquiv.refl ℝ (E 0), ?_, ?_⟩
    · simp [ConvexPolytope.isSymmetry]
    · exact fun k => Fin.elim0 k
  · let anchor : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    let φ : ConvexPolytope.Isom d :=
      (flagLinearIsometry F G anchor).toAffineIsometryEquiv
    refine ⟨φ, ?_, ?_⟩
    · rw [ConvexPolytope.isSymmetry, cube_toSet]
      exact flagLinearIsometry_image_functionBox F G anchor
    · intro k
      rw [flagFace_eq F k, flagFace_eq G k]
      exact
        flagLinearIsometry_image_coordinateFace
          F G anchor rfl k

/-- The regular cube as an element of the benchmark's subtype. -/
noncomputable def regularCubeAsRegular (d : ℕ) :
    regularPolytopes d :=
  ⟨cube d, regularCube_isRegular d⟩

@[simp]
theorem regularCubeAsRegular_vertices_card (d : ℕ) :
    (regularCubeAsRegular d).1.vertices.card = 2 ^ d :=
  cube_vertices_card d

end Submission.CubeRegular
