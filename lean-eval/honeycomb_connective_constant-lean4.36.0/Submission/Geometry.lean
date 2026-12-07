import Submission.MidEdge
import Submission.Phase

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.Geometry

open Submission.MidEdge Submission.Phase

noncomputable def edgeVector (direction : Fin 3) : ℂ :=
  match direction.1 with
  | 0 => 1
  | 1 => hexRotation
  | _ => starRingEnd ℂ hexRotation


noncomputable def vertexEmbedding (vertex : HoneycombVertex) : ℂ :=
  (vertex.x : ℂ) * (1 - hexRotation) +
    (vertex.y : ℂ) * (1 - starRingEnd ℂ hexRotation) +
    if vertex.side then 1 else 0


theorem vertexEmbedding_step (vertex : HoneycombVertex) (direction : Fin 3) :
    vertexEmbedding (step vertex direction) - vertexEmbedding vertex =
      if vertex.side then -edgeVector direction else edgeVector direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [vertexEmbedding, edgeVector, step] <;>
    ring


noncomputable def edgeEmbedding (edge : HoneycombEdge) : ℂ :=
  (vertexEmbedding edge.falseEndpoint + vertexEmbedding edge.trueEndpoint) / 2


theorem edgeEmbedding_eq_falseEndpoint_add (edge : HoneycombEdge) :
    edgeEmbedding edge = vertexEmbedding edge.falseEndpoint + edgeVector edge.direction / 2 := by
  unfold edgeEmbedding HoneycombEdge.trueEndpoint
  have displacement := vertexEmbedding_step edge.falseEndpoint edge.direction
  rw [if_neg (by simp [HoneycombEdge.falseEndpoint])] at displacement
  rw [sub_eq_iff_eq_add] at displacement
  rw [displacement]
  ring


theorem edgeEmbedding_incident (vertex : HoneycombVertex) (direction : Fin 3) :
    edgeEmbedding (incidentEdge vertex direction) =
      vertexEmbedding vertex +
        (if vertex.side then -edgeVector direction else edgeVector direction) / 2 := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [edgeEmbedding, incidentEdge, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, vertexEmbedding, edgeVector, step] <;>
    ring


def turnSign (incoming outgoing : Fin 3) : ℤ :=
  if incoming.1 = outgoing.1 then 0
  else if (incoming.1 + 1) % 3 = outgoing.1 then -1
  else 1


noncomputable def turnAngle (incoming outgoing : Fin 3) : ℝ :=
  turnSign incoming outgoing * (Real.pi / 3)


theorem turnAngle_self (direction : Fin 3) : turnAngle direction direction = 0 := by
  simp [turnAngle, turnSign]


theorem turnAngle_ne {incoming outgoing : Fin 3} (directions_ne : incoming ≠ outgoing) :
    turnAngle incoming outgoing = Real.pi / 3 ∨
      turnAngle incoming outgoing = -(Real.pi / 3) := by
  unfold turnAngle turnSign
  rw [if_neg (fun values_eq ↦ directions_ne (Fin.ext values_eq))]
  split
  · right
    push_cast
    ring
  · left
    norm_num


noncomputable def directionWinding : List (Fin 3) → ℝ
  | [] => 0
  | [_] => 0
  | incoming :: outgoing :: rest =>
      turnAngle incoming outgoing + directionWinding (outgoing :: rest)


noncomputable def midEdgeWinding {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : ℝ :=
  directionWinding (startEdge.direction :: List.ofFn walk.directions ++ [walk.endDirection])


@[simp]
theorem directionWinding_nil : directionWinding [] = 0 :=
  rfl


@[simp]
theorem directionWinding_singleton (direction : Fin 3) : directionWinding [direction] = 0 :=
  rfl


@[simp]
theorem directionWinding_cons_cons (incoming outgoing : Fin 3) (rest : List (Fin 3)) :
    directionWinding (incoming :: outgoing :: rest) =
      turnAngle incoming outgoing + directionWinding (outgoing :: rest) :=
  rfl


@[simp]
theorem midEdgeWinding_zero (startEdge : HoneycombEdge) (walk : MidEdgeWalkData 0) :
    midEdgeWinding startEdge walk = turnAngle startEdge.direction walk.endDirection := by
  unfold midEdgeWinding
  simp [directionWinding]


theorem turnAngle_swap (incoming outgoing : Fin 3) :
    turnAngle outgoing incoming = -turnAngle incoming outgoing := by
  fin_cases incoming <;> fin_cases outgoing <;>
    norm_num [turnAngle, turnSign]


theorem directionWinding_append_singleton (first : Fin 3) (rest : List (Fin 3))
    (lastDirection : Fin 3) :
    directionWinding ((first :: rest) ++ [lastDirection]) =
      directionWinding (first :: rest) +
        turnAngle (rest.getLastD first) lastDirection := by
  induction rest generalizing first with
  | nil => simp [directionWinding]
  | cons next rest ih =>
      simp only [List.cons_append, directionWinding_cons_cons, List.getLastD_cons]
      change turnAngle first next + directionWinding ((next :: rest) ++ [lastDirection]) = _
      rw [ih]
      ring


theorem directionWinding_append (first : Fin 3) (leftRest : List (Fin 3))
    (rightFirst : Fin 3) (rightRest : List (Fin 3)) :
    directionWinding ((first :: leftRest) ++ (rightFirst :: rightRest)) =
      directionWinding (first :: leftRest) +
        turnAngle (leftRest.getLastD first) rightFirst +
        directionWinding (rightFirst :: rightRest) := by
  induction leftRest generalizing first with
  | nil => simp [directionWinding]
  | cons next rest ih =>
      simp only [List.cons_append, directionWinding_cons_cons, List.getLastD_cons]
      change turnAngle first next +
          directionWinding ((next :: rest) ++ (rightFirst :: rightRest)) = _
      rw [ih]
      ring


theorem directionWinding_append_singleton_of_ne_nil (directions : List (Fin 3))
    (lastDirection : Fin 3) (directions_ne : directions ≠ []) :
    directionWinding (directions ++ [lastDirection]) =
      directionWinding directions + turnAngle (directions.getLastD lastDirection) lastDirection := by
  cases directions with
  | nil => contradiction
  | cons first rest =>
      rw [directionWinding_append_singleton]
      congr 2
      cases rest <;> simp only [List.getLastD_nil, List.getLastD_cons]


theorem directionWinding_reverse (directions : List (Fin 3)) :
    directionWinding directions.reverse = -directionWinding directions := by
  induction directions with
  | nil => simp
  | cons first rest ih =>
      cases rest with
      | nil => simp
      | cons second rest =>
          rw [List.reverse_cons]
          rw [directionWinding_append_singleton_of_ne_nil _ _ (by simp)]
          have last_reverse : ((second :: rest).reverse).getLastD first = second := by
            rw [List.getLastD_eq_getLast?]
            simp
          rw [last_reverse, directionWinding_cons_cons]
          rw [ih, turnAngle_swap]
          ring


def incomingDirection {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) : Fin 3 :=
  (List.ofFn walk.directions).getLastD startEdge.direction


theorem midEdgeWinding_eq_prefix_add_turn {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) :
    midEdgeWinding startEdge walk =
      directionWinding (startEdge.direction :: List.ofFn walk.directions) +
        turnAngle (incomingDirection startEdge walk) walk.endDirection := by
  unfold midEdgeWinding
  rw [directionWinding_append_singleton]
  rfl

end Submission.Geometry
