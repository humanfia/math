import Submission.LocalConfiguration

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.LocalTriplet

open Submission.MidEdge Submission.Geometry Submission.Observable Submission.WalkOperations
  Submission.LocalCancellation Submission.LocalPartition Submission.LocalConfiguration

abbrev AvoidingLocalWalk (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) :=
  Σ length : Fin domain.vertices.card,
    {walk : MidEdgeWalkData length.1 //
      walk ∈ domainMidEdgeWalksTo domain startEdge
          (incidentEdge vertex walk.endDirection) length.1 ∧
        WalkAvoidsVertex startEdge walk vertex}

def avoidingLocalWalkConfiguration (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (base : AvoidingLocalWalk domain startEdge vertex) :
    LocalWalkConfiguration domain startEdge vertex :=
  ⟨base.2.1.endDirection, base.1, ⟨base.2.1, base.2.2.1⟩⟩

lemma avoidingLocalWalk_endVertex_ne (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (base : AvoidingLocalWalk domain startEdge vertex) :
    base.2.1.endVertex startEdge ≠ vertex := by
  exact endVertex_ne_of_walkAvoidsVertex startEdge base.2.1 vertex base.2.2.2

lemma avoidingLocalWalk_step_endVertex (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (base : AvoidingLocalWalk domain startEdge vertex) :
    step (base.2.1.endVertex startEdge) base.2.1.endDirection = vertex := by
  exact step_endVertex_eq_of_endEdge_eq_incident_of_ne startEdge base.2.1 vertex
    base.2.1.endDirection (mem_domainMidEdgeWalksTo_iff.mp base.2.2.1).2.2
    (avoidingLocalWalk_endVertex_ne domain startEdge vertex base)

theorem avoidingLocalWalk_extension_mem (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) (vertexMem : vertex ∈ domain.vertices)
    (base : AvoidingLocalWalk domain startEdge vertex) (target : Fin 3)
    (target_ne : target ≠ base.2.1.endDirection)
    (targetEdge_ne_start : incidentEdge vertex target ≠ startEdge) :
    extendWalk base.2.1 target ∈ domainMidEdgeWalksTo domain startEdge
      (incidentEdge vertex target) (base.1.1 + 1) := by
  exact extendWalk_mem_domainMidEdgeWalksTo_of_avoids domain startEdge vertex vertexMem
    base.2.1 base.2.1.endDirection target base.2.2.1 base.2.2.2 target_ne
    targetEdge_ne_start

lemma avoidingLocalWalk_extension_length_lt (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (vertexMem : vertex ∈ domain.vertices) (base : AvoidingLocalWalk domain startEdge vertex)
    (target : Fin 3) (target_ne : target ≠ base.2.1.endDirection)
    (targetEdge_ne_start : incidentEdge vertex target ≠ startEdge) :
    base.1.1 + 1 < domain.vertices.card := by
  exact mem_domainMidEdgeWalksTo_length_lt
    (avoidingLocalWalk_extension_mem domain startEdge vertex vertexMem base target target_ne
      targetEdge_ne_start)

lemma avoidingLocalWalk_base_tripletContribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (base : AvoidingLocalWalk domain startEdge vertex) :
    walkTripletContribution vertex startEdge base.2.1 base.2.1.endDirection
        base.2.1.endDirection =
      localWalkContribution domain startEdge vertex
        (avoidingLocalWalkConfiguration domain startEdge vertex base) := by
  simp [walkTripletContribution, localWalkContribution, avoidingLocalWalkConfiguration]

lemma avoidingLocalWalk_extension_tripletContribution (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (base : AvoidingLocalWalk domain startEdge vertex) (target : Fin 3)
    (target_ne : target ≠ base.2.1.endDirection) :
    walkTripletContribution vertex startEdge base.2.1 base.2.1.endDirection target =
      localDisplacement vertex target * walkWeight startEdge (extendWalk base.2.1 target) := by
  unfold walkTripletContribution
  rw [if_neg (fun values_eq => target_ne (Fin.ext values_eq))]

theorem avoidingLocalWalk_triplet_cancellation (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (vertex : HoneycombVertex)
    (base : AvoidingLocalWalk domain startEdge vertex) :
    ∑ target : Fin 3,
      walkTripletContribution vertex startEdge base.2.1 base.2.1.endDirection target = 0 := by
  exact walk_triplet_cancellation vertex startEdge base.2.1 base.2.1.endDirection rfl

end Submission.LocalTriplet
