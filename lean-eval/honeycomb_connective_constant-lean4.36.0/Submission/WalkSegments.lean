import Submission.WalkOperations

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.WalkSegments

open Submission.Helpers Submission.MidEdge Submission.WalkOperations

noncomputable def reverseDirections {n : ℕ} (directions : Fin n → Fin 3) :
    Fin n → Fin 3 :=
  let reversed := (List.ofFn directions).reverse
  fun index ↦ reversed.get (Fin.cast (by simp [reversed]) index)

@[simp]
theorem ofFn_reverseDirections {n : ℕ} (directions : Fin n → Fin 3) :
    List.ofFn (reverseDirections directions) = (List.ofFn directions).reverse := by
  apply List.ext_get
  · simp
  · intro index leftBound rightBound
    rw [List.get_ofFn]
    rfl

@[simp]
theorem reverseDirections_apply_rev {n : ℕ} (directions : Fin n → Fin 3)
    (index : Fin n) :
    reverseDirections directions index.rev = directions index := by
  change (List.ofFn directions).reverse[index.rev.val] = directions index
  rw [List.getElem_reverse, List.getElem_ofFn]
  congr
  simp only [List.length_ofFn, Fin.val_rev]
  omega

@[simp]
theorem reverseDirections_rev_apply {n : ℕ} (directions : Fin n → Fin 3)
    (index : Fin n) :
    reverseDirections directions index = directions index.rev := by
  rw [← reverseDirections_apply_rev directions index.rev, Fin.rev_rev]

@[simp]
theorem reverseDirections_involutive {n : ℕ} (directions : Fin n → Fin 3) :
    reverseDirections (reverseDirections directions) = directions := by
  funext index
  simp

private theorem endpointFrom_append_reverse (start : HoneycombVertex)
    (directions : List (Fin 3)) :
    endpointFrom (endpointFrom start directions) directions.reverse = start := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction rest inductionHypothesis =>
      rw [show endpointFrom start (direction :: rest) =
        endpointFrom (step start direction) rest by rfl]
      rw [List.reverse_cons, endpointFrom_append, inductionHypothesis]
      simp [endpointFrom, step_same_direction]

private theorem endpointFrom_take_eq_endpointFrom_full_reverse_drop
    (start : HoneycombVertex) (directions : List (Fin 3)) (cut : ℕ) :
    endpointFrom start (directions.take cut) =
      endpointFrom (endpointFrom start directions) (directions.drop cut).reverse := by
  have split := List.take_append_drop cut directions
  have fullEndpoint :
      endpointFrom start directions =
        endpointFrom (endpointFrom start (directions.take cut)) (directions.drop cut) := by
    conv_lhs => rw [← split]
    exact endpointFrom_append _ _ _
  rw [fullEndpoint]
  exact (endpointFrom_append_reverse
    (endpointFrom start (directions.take cut)) (directions.drop cut)).symm

theorem vertexAt_reverseDirections {n : ℕ} (directions : Fin n → Fin 3)
    (index : Fin (n + 1)) :
    vertexAt (reverseDirections directions) index =
      recenterEquiv (endpoint (List.ofFn directions))
        (vertexAt directions index.rev) := by
  let full := List.ofFn directions
  have reverseTake :
      (List.ofFn (reverseDirections directions)).take index.val =
        (full.drop index.rev.val).reverse := by
    rw [ofFn_reverseDirections, List.take_reverse]
    congr 2
    simp only [List.length_ofFn, Fin.val_rev]
    omega
  have earlierEndpoint := endpointFrom_take_eq_endpointFrom_full_reverse_drop
    origin full index.rev.val
  unfold vertexAt endpoint
  rw [reverseTake]
  change endpointFrom origin (full.drop index.rev.val).reverse =
    recenterEquiv (endpointFrom origin full)
      (endpointFrom origin (full.take index.rev.val))
  rw [earlierEndpoint]
  rw [recenterEquiv_endpointFrom]
  simp [full]

theorem vertexAtFrom_reverseDirections {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    vertexAtFrom (endpointFrom start (List.ofFn directions))
        (reverseDirections directions) index =
      vertexAtFrom start directions index.rev := by
  unfold vertexAtFrom
  rw [ofFn_reverseDirections, List.take_reverse]
  have lengthEq : (List.ofFn directions).length - index.val = index.rev.val := by
    simp only [List.length_ofFn, Fin.val_rev]
    omega
  rw [lengthEq]
  exact (endpointFrom_take_eq_endpointFrom_full_reverse_drop
    start (List.ofFn directions) index.rev.val).symm

theorem vertexAtFrom_prefixDirections {m n : ℕ} (start : HoneycombVertex)
    (directions : Fin (m + n) → Fin 3) (index : Fin (m + 1)) :
    vertexAtFrom start (prefixDirections directions) index =
      vertexAtFrom start directions (prefixVertexIndex index) := by
  apply (recenterEquiv start).injective
  rw [recenter_vertexAtFrom, recenter_vertexAtFrom]
  exact vertexAt_prefixDirections directions index

theorem vertexAtFrom_suffixDirections {m n : ℕ} (start : HoneycombVertex)
    (directions : Fin (m + n) → Fin 3) (index : Fin (n + 1)) :
    vertexAtFrom
        (vertexAtFrom start directions (⟨m, by omega⟩ : Fin (m + n + 1)))
        (suffixDirections directions) index =
      vertexAtFrom start directions (suffixVertexIndex index) := by
  unfold vertexAtFrom suffixVertexIndex
  have prefixEndpoint :
      endpointFrom start ((List.ofFn directions).take m) =
        endpointFrom start (List.ofFn (prefixDirections directions)) := by
    have split := ofFn_eq_prefix_append_suffix directions
    have taken := congrArg (List.take m) split
    have prefixList :
        (List.ofFn directions).take m =
          List.ofFn (prefixDirections directions) := by
      simpa using taken
    rw [prefixList]
  rw [prefixEndpoint]
  rw [← endpointFrom_append]
  congr 1
  rw [ofFn_eq_prefix_append_suffix]
  simp [List.take_append]

theorem translate_vertexAtFrom {n : ℕ} (xOffset yOffset : ℤ)
    (start : HoneycombVertex) (directions : Fin n → Fin 3)
    (index : Fin (n + 1)) :
    translate xOffset yOffset (vertexAtFrom start directions index) =
      vertexAtFrom (translate xOffset yOffset start) directions index := by
  unfold vertexAtFrom
  exact translate_endpointFrom _ _ _ _

theorem isSelfAvoiding_reverseDirections {n : ℕ} {directions : Fin n → Fin 3}
    (selfAvoiding : IsSelfAvoiding directions) :
    IsSelfAvoiding (reverseDirections directions) := by
  rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
  intro left right verticesEqual
  rw [vertexAt_reverseDirections, vertexAt_reverseDirections] at verticesEqual
  have originalVerticesEqual := (recenterEquiv (endpoint (List.ofFn directions))).injective
    verticesEqual
  exact Fin.rev_injective (selfAvoiding originalVerticesEqual)

end Submission.WalkSegments
