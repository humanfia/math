import Submission.CubeFaceDimension

noncomputable section

namespace Submission.CubeFlags

open LeanEval.Geometry.SchlafliClassification
open Submission.CubeModels
open Submission.CubeFaces
open Submission.CubeFaceDimension

private theorem coordinateFace_subset_of_image_subset {d : ℕ}
    {freeA freeB : Finset (Fin d)}
    {baseA baseB : Fin d → ℝ}
    (hsubset :
      functionToEuclidean d '' coordinateFace freeA baseA ⊆
        functionToEuclidean d '' coordinateFace freeB baseB) :
    coordinateFace freeA baseA ⊆
      coordinateFace freeB baseB := by
  intro x hx
  rcases hsubset ⟨x, hx, rfl⟩ with ⟨y, hy, hey⟩
  have hyx : y = x :=
    (functionToEuclidean d).injective hey
  simpa [hyx] using hy

/-- Inclusion of coordinate faces forces inclusion of their free-coordinate
sets. -/
theorem free_subset_of_coordinateFace_image_subset {d : ℕ}
    {freeA freeB : Finset (Fin d)}
    {baseA baseB : Fin d → ℝ}
    (hbaseA : ∀ i, baseA i ∈ ({-1, 1} : Set ℝ))
    (hbaseB : ∀ i, baseB i ∈ ({-1, 1} : Set ℝ))
    (hsubset :
      functionToEuclidean d '' coordinateFace freeA baseA ⊆
        functionToEuclidean d '' coordinateFace freeB baseB) :
    freeA ⊆ freeB := by
  classical
  have hcoord :
      coordinateFace freeA baseA ⊆
        coordinateFace freeB baseB :=
    coordinateFace_subset_of_image_subset hsubset
  have hbaseAIcc :
      ∀ i, baseA i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (hbaseA i)
  have hbaseBIcc :
      ∀ i, baseB i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (hbaseB i)
  have hbaseABox : baseA ∈ functionBox d := by
    rw [functionBox, Set.mem_univ_pi]
    exact hbaseAIcc
  intro i hiA
  by_contra hiB
  have hupdatedBox :
      Function.update baseA i 0 ∈ functionBox d :=
    update_mem_functionBox hbaseABox i (by norm_num)
  have hupdatedA :
      Function.update baseA i 0 ∈
        coordinateFace freeA baseA := by
    apply (mem_coordinateFace_iff hbaseAIcc).2
    refine ⟨hupdatedBox, ?_⟩
    intro j hj
    have hji : j ≠ i := by
      intro h
      subst j
      exact hj hiA
    simp [Function.update, hji]
  have hfixedB :=
    ((mem_coordinateFace_iff hbaseBIcc).1
      (hcoord hupdatedA)).2 i hiB
  have hzero : baseB i = 0 := by
    simpa using hfixedB.symm
  have hsign := hbaseB i
  rw [hzero] at hsign
  norm_num at hsign

/-- Strict inclusion of coordinate faces forces strict inclusion of their
free-coordinate sets. -/
theorem free_ssubset_of_coordinateFace_image_ssubset {d : ℕ}
    {freeA freeB : Finset (Fin d)}
    {baseA baseB : Fin d → ℝ}
    (hbaseA : ∀ i, baseA i ∈ ({-1, 1} : Set ℝ))
    (hbaseB : ∀ i, baseB i ∈ ({-1, 1} : Set ℝ))
    (hstrict :
      functionToEuclidean d '' coordinateFace freeA baseA ⊂
        functionToEuclidean d '' coordinateFace freeB baseB) :
    freeA ⊂ freeB := by
  classical
  have hfreeSubset :
      freeA ⊆ freeB :=
    free_subset_of_coordinateFace_image_subset
      hbaseA hbaseB hstrict.1
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hfreeSubset, ?_⟩
  intro hfree
  have hcoord :
      coordinateFace freeA baseA ⊆
        coordinateFace freeB baseB :=
    coordinateFace_subset_of_image_subset hstrict.1
  have hbaseAIcc :
      ∀ i, baseA i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (hbaseA i)
  have hbaseBIcc :
      ∀ i, baseB i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (hbaseB i)
  have hbaseABox : baseA ∈ functionBox d := by
    rw [functionBox, Set.mem_univ_pi]
    exact hbaseAIcc
  have hbaseAFace :
      baseA ∈ coordinateFace freeA baseA :=
    (mem_coordinateFace_iff hbaseAIcc).2
      ⟨hbaseABox, fun _ _ => rfl⟩
  have hcoordEq :
      coordinateFace freeA baseA =
        coordinateFace freeB baseB := by
    apply Set.Subset.antisymm hcoord
    intro x hxB
    have hxBData :=
      (mem_coordinateFace_iff hbaseBIcc).1 hxB
    apply (mem_coordinateFace_iff hbaseAIcc).2
    refine ⟨hxBData.1, ?_⟩
    intro i hiA
    have hiB : i ∉ freeB := by
      rw [← hfree]
      exact hiA
    have hbaseEq : baseA i = baseB i :=
      ((mem_coordinateFace_iff hbaseBIcc).1
        (hcoord hbaseAFace)).2 i hiB
    calc
      x i = baseB i := hxBData.2 i hiB
      _ = baseA i := hbaseEq.symm
  apply hstrict.ne
  exact congrArg
    (fun s : Set (Fin d → ℝ) =>
      functionToEuclidean d '' s)
    hcoordEq

/-- A chosen coordinate description of each face in a cube flag. -/
noncomputable def flagDescription {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    FaceDescription (F.face k) :=
  Classical.choice (exists_faceDescription (F.isFace k))

/-- The free coordinates of the face at rank `k` in a cube flag. -/
noncomputable def flagFree {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    Finset (Fin d) :=
  (flagDescription F k).free

/-- The fixed signs in a chosen coordinate description of a flag face. -/
noncomputable def flagBase {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    Fin d → ℝ :=
  (flagDescription F k).base

theorem flagBase_sign {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    ∀ i, flagBase F k i ∈ ({-1, 1} : Set ℝ) :=
  (flagDescription F k).base_sign

theorem flagFace_eq {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    F.face k =
      functionToEuclidean d ''
        coordinateFace (flagFree F k) (flagBase F k) :=
  (flagDescription F k).face_eq

/-- The face of rank `k` has exactly `k` free coordinates. -/
theorem flagFree_card {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    (flagFree F k).card = k.val := by
  have hdim := F.dim_eq k
  rw [flagFace_eq F k,
    faceDim_image_coordinateFace
      (flagFree F k) (flagBase F k)
      (flagBase_sign F k)] at hdim
  exact hdim

/-- The free-coordinate sets of a cube flag form a strict chain. -/
theorem flagFree_ssubset {d : ℕ}
    (F : (cube d).Flag) {i j : Fin d} (hij : i < j) :
    flagFree F i ⊂ flagFree F j := by
  apply free_ssubset_of_coordinateFace_image_ssubset
    (flagBase_sign F i) (flagBase_sign F j)
  rw [← flagFace_eq F i, ← flagFace_eq F j]
  exact F.strict_mono i j hij

end Submission.CubeFlags
