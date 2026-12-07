import Submission.H3Models

noncomputable section

namespace Submission.H4Models

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open LeanEval.Geometry.SchlafliClassification
open Submission.CosphericalModels
open Submission.H3Models

attribute [local simp] Fin.ext_iff
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-- Evaluation of four golden-integer coordinates in Euclidean space. -/
noncomputable def evalGoldenVector4
    (v : Fin 4 → GoldenCode) : E 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    (fun i => evalGolden (v i))

@[simp]
theorem evalGoldenVector4_apply
    (v : Fin 4 → GoldenCode) (i : Fin 4) :
    evalGoldenVector4 v i = evalGolden (v i) := by
  simp [evalGoldenVector4]

theorem evalGoldenVector4_injective :
    Function.Injective evalGoldenVector4 := by
  intro v w h
  funext i
  apply evalGolden_injective
  have hi := congrArg (fun x : E 4 => x i) h
  simpa using hi

private def scaleGoldenCode (a : ℤ) (z : GoldenCode) :
    GoldenCode :=
  (a * z.1, a * z.2)

/-- The twelve even coordinate permutations used in the golden part of the
standard 600-cell coordinates. -/
private def evenPermutation (p : Fin 12) (i : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 2, 0, 3], ![2, 0, 1, 3],
    ![1, 3, 2, 0], ![3, 0, 2, 1],
    ![2, 1, 3, 0], ![3, 1, 0, 2],
    ![0, 2, 3, 1], ![0, 3, 1, 2],
    ![1, 0, 3, 2], ![2, 3, 0, 1],
    ![3, 2, 1, 0]] p i

private def goldenBaseCode (i : Fin 4) : GoldenCode :=
  ![(0, 0), (1, 0), (0, 1), (-1, 1)] i

private def signedGoldenBaseCode
    (s : Fin 3 → Bool) (i : Fin 4) : GoldenCode :=
  if hi : i = 0 then (0, 0)
  else
    scaleGoldenCode
      (signCode (s ⟨i.val - 1, by omega⟩))
      (goldenBaseCode i)

private theorem signedGoldenBaseCode_sq
    (s : Fin 3 → Bool) (i : Fin 4) :
    evalGolden (signedGoldenBaseCode s i) ^ 2 =
      evalGolden (goldenBaseCode i) ^ 2 := by
  unfold signedGoldenBaseCode
  split_ifs with hi
  · subst i
    norm_num [goldenBaseCode, evalGolden]
  · cases s ⟨i.val - 1, by omega⟩
    · simp [scaleGoldenCode, signCode, evalGolden]
      ring
    · simp [scaleGoldenCode, signCode, evalGolden]

/-- Labels for the 120 vertices of the standard 600-cell: eight axis
vertices, sixteen half-cube vertices, and ninety-six golden vertices. -/
abbrev Cell600Label :=
  (Fin 4 × Bool) ⊕
    ((Fin 4 → Bool) ⊕ (Fin 12 × (Fin 3 → Bool)))

def cell600Code (p : Cell600Label) : Fin 4 → GoldenCode :=
  match p with
  | Sum.inl (i, b) =>
      fun j => if j = i then (2 * signCode b, 0) else (0, 0)
  | Sum.inr (Sum.inl b) =>
      fun j => (signCode (b j), 0)
  | Sum.inr (Sum.inr (σ, s)) =>
      fun j => signedGoldenBaseCode s (evenPermutation σ j)

private theorem cell600Code_injective :
    Function.Injective cell600Code := by
  decide

/-- A golden-coordinate vertex of the 600-cell. -/
noncomputable def cell600Vertex (p : Cell600Label) : E 4 :=
  evalGoldenVector4 (cell600Code p)

@[simp]
theorem cell600Vertex_apply (p : Cell600Label) (i : Fin 4) :
    cell600Vertex p i = evalGolden (cell600Code p i) := by
  simp [cell600Vertex]

theorem cell600Vertex_injective :
    Function.Injective cell600Vertex :=
  evalGoldenVector4_injective.comp cell600Code_injective

noncomputable def cell600Vertices : Finset (E 4) :=
  Finset.univ.image cell600Vertex

@[simp]
theorem coe_cell600Vertices :
    (cell600Vertices : Set (E 4)) = Set.range cell600Vertex := by
  simp [cell600Vertices]

@[simp]
theorem mem_cell600Vertices_iff (x : E 4) :
    x ∈ cell600Vertices ↔ ∃ p, cell600Vertex p = x := by
  simp [cell600Vertices]

@[simp]
theorem cell600Vertex_mem_vertices (p : Cell600Label) :
    cell600Vertex p ∈ cell600Vertices := by
  simp [cell600Vertices]

theorem cell600Vertex_norm_sq (p : Cell600Label) :
    ‖cell600Vertex p‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, cell600Vertex_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
  rcases p with ⟨i, b⟩ | p
  · fin_cases i <;> cases b <;>
      norm_num [cell600Code, evalGolden, signCode,
        Matrix.cons_val_two, Matrix.cons_val_three]
  · rcases p with b | ⟨σ, s⟩
    · have hsign (q : Bool) :
          evalGolden (signCode q, 0) ^ 2 = 1 := by
        cases q <;> norm_num [evalGolden, signCode]
      simp only [cell600Code]
      simp_rw [← pow_two, hsign]
      norm_num
    · simp only [cell600Code]
      simp_rw [← pow_two, signedGoldenBaseCode_sq]
      fin_cases σ <;>
        norm_num [evenPermutation, goldenBaseCode, evalGolden,
          Matrix.cons_val_two, Matrix.cons_val_three] <;>
        nlinarith [Real.goldenRatio_sq]

theorem cell600Vertex_norm (p : Cell600Label) :
    ‖cell600Vertex p‖ = 2 := by
  nlinarith [cell600Vertex_norm_sq p,
    norm_nonneg (cell600Vertex p)]

/-- The standard 120-vertex coordinate realization of the 600-cell. -/
noncomputable def cell600 : ConvexPolytope 4 :=
  ofCospherical cell600Vertices
    ⟨cell600Vertex (Sum.inl (0, true)), by simp⟩
    2 (by norm_num)
    (by
      intro x hx
      rw [mem_cell600Vertices_iff] at hx
      rcases hx with ⟨p, rfl⟩
      exact cell600Vertex_norm p)

@[simp]
theorem cell600_vertices :
    cell600.vertices = cell600Vertices :=
  rfl

@[simp]
theorem cell600_vertices_card :
    cell600.vertices.card = 120 := by
  rw [cell600_vertices, cell600Vertices,
    Finset.card_image_of_injective _ cell600Vertex_injective,
    Finset.card_univ]
  decide

end Submission.H4Models
