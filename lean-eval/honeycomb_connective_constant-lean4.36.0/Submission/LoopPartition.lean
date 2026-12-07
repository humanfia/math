import Submission.HoneycombCycleSupport

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LoopPartition

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Observable
  Submission.WalkOperations Submission.LocalCancellation Submission.LocalPartition
  Submission.LoopReversal
  Submission.LoopWinding Submission.CycleTopology Submission.HoneycombCycleSupport

theorem exists_finalLoopClosesAt_of_not_avoids {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (walk : MidEdgeWalkData n) (target : Fin 3)
    (walkMem : walk ∈ domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) n)
    (endVertex_ne : walk.endVertex startEdge ≠ vertex)
    (not_avoids : ¬WalkAvoidsVertex startEdge walk vertex) :
    ∃ pivot : Fin n,
      FinalLoopClosesAt startEdge walk pivot ∧
        vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc = vertex := by
  rw [WalkAvoidsVertex] at not_avoids
  push Not at not_avoids
  obtain ⟨index, index_eq⟩ := not_avoids
  have index_ne_last : index ≠ Fin.last n := by
    intro index_last
    subst index
    apply endVertex_ne
    rw [endVertex_eq_vertexAtFrom_last]
    exact index_eq
  have index_lt : index.1 < n := by
    have index_bound := index.isLt
    have index_value_ne : index.1 ≠ n := by
      intro index_value
      apply index_ne_last
      apply Fin.ext
      simpa using index_value
    omega
  let pivot : Fin n := ⟨index.1, index_lt⟩
  have pivot_cast : pivot.castSucc = index := Fin.ext rfl
  have end_step := step_endVertex_eq_of_endEdge_eq_incident_of_ne startEdge walk vertex target
    (mem_domainMidEdgeWalksTo_iff.mp walkMem).2.2 endVertex_ne
  refine ⟨pivot, ?_, ?_⟩
  · unfold FinalLoopClosesAt
    rw [pivot_cast, index_eq]
    exact end_step
  · rw [pivot_cast]
    exact index_eq

lemma finalLoopPivot_unique {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (vertex : HoneycombVertex)
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    {left right : Fin n}
    (left_at : vertexAtFrom (walk.startVertex startEdge) walk.directions left.castSucc = vertex)
    (right_at : vertexAtFrom (walk.startVertex startEdge) walk.directions right.castSucc = vertex) :
    left = right := by
  have vertexInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff _ _).mpr
      ((isSelfAvoiding_iff_injective _).mp walkValid.1)
  exact Fin.castSucc_inj.mp (vertexInjective (left_at.trans right_at.symm))

theorem endVertex_eq_or_avoids_or_finalLoop {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (walk : MidEdgeWalkData n) (target : Fin 3)
    (walkMem : walk ∈ domainMidEdgeWalksTo domain startEdge (incidentEdge vertex target) n) :
    walk.endVertex startEdge = vertex ∨
      WalkAvoidsVertex startEdge walk vertex ∨
        ∃ pivot : Fin n,
          FinalLoopClosesAt startEdge walk pivot ∧
            vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc = vertex := by
  by_cases endVertex_eq : walk.endVertex startEdge = vertex
  · exact Or.inl endVertex_eq
  by_cases walkAvoids : WalkAvoidsVertex startEdge walk vertex
  · exact Or.inr (Or.inl walkAvoids)
  · exact Or.inr (Or.inr (exists_finalLoopClosesAt_of_not_avoids domain startEdge vertex
      walk target walkMem endVertex_eq walkAvoids))

theorem reverseFinalLoop_mem_at_closure {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (walk : MidEdgeWalkData n) (oldTarget : Fin 3) (pivot : Fin n)
    (walkMem : walk ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex oldTarget) n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (pivot_at : vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc = vertex) :
    reverseFinalLoop walk pivot ∈ domainMidEdgeWalksTo domain startEdge
      (incidentEdge vertex (walk.directions pivot)) n := by
  rw [mem_domainMidEdgeWalksTo_iff]
  have walkParts := mem_domainMidEdgeWalksTo_iff.mp walkMem
  refine ⟨reverseFinalLoop_valid startEdge walk pivot closing walkParts.1,
    reverseFinalLoop_contained domain startEdge walk pivot closing walkParts.2.1, ?_⟩
  rw [reverseFinalLoop_endEdge startEdge walk pivot closing, pivot_at]

lemma reverseFinalLoop_pivot_at {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (vertex : HoneycombVertex) (pivot : Fin n)
    (pivot_at : vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc = vertex) :
    vertexAtFrom ((reverseFinalLoop walk pivot).startVertex startEdge)
        (reverseFinalLoop walk pivot).directions pivot.castSucc = vertex := by
  rw [reverseFinalLoop_startVertex]
  rw [vertexAtFrom_reverseFinalLoop_of_le (index_le := by rfl)]
  exact pivot_at

lemma reversalIncoming_reverseFinalLoop {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) (pivot : Fin n) :
    reversalIncoming startEdge (reverseFinalLoop walk pivot) pivot =
      reversalIncoming startEdge walk pivot := by
  unfold reversalIncoming
  rw [reversalPrefix_reverseFinalLoop]

theorem reverseFinalLoop_closure_data {n : ℕ}
    (domain : FiniteDomain) (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (walk : MidEdgeWalkData n) (oldTarget : Fin 3) (pivot : Fin n)
    (walkMem : walk ∈
      domainMidEdgeWalksTo domain startEdge (incidentEdge vertex oldTarget) n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (pivot_at : vertexAtFrom (walk.startVertex startEdge) walk.directions pivot.castSucc = vertex) :
    reverseFinalLoop walk pivot ∈ domainMidEdgeWalksTo domain startEdge
        (incidentEdge vertex (walk.directions pivot)) n ∧
      FinalLoopClosesAt startEdge (reverseFinalLoop walk pivot) pivot ∧
      vertexAtFrom ((reverseFinalLoop walk pivot).startVertex startEdge)
          (reverseFinalLoop walk pivot).directions pivot.castSucc = vertex := by
  exact ⟨reverseFinalLoop_mem_at_closure domain startEdge vertex walk oldTarget pivot walkMem
      closing pivot_at,
    reverseFinalLoop_closesAt startEdge walk pivot closing,
    reverseFinalLoop_pivot_at startEdge walk vertex pivot pivot_at⟩

theorem finalLoop_terminal_direction_cases {n : ℕ}
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (pivot : Fin n)
    (closing : FinalLoopClosesAt startEdge walk pivot)
    (walkValid : IsValidMidEdgeWalk startEdge walk) :
    (walk.directions pivot = nextDirection (reversalIncoming startEdge walk pivot) ∧
        walk.endDirection = previousDirection (reversalIncoming startEdge walk pivot)) ∨
      (walk.directions pivot = previousDirection (reversalIncoming startEdge walk pivot) ∧
        walk.endDirection = nextDirection (reversalIncoming startEdge walk pivot)) := by
  exact reversalDirectionCases startEdge walk pivot closing walkValid

end Submission.LoopPartition
