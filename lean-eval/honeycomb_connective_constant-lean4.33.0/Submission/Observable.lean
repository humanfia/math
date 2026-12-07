import Submission.WalkOperations

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.Observable

open Submission.Helpers Submission.MidEdge Submission.Geometry Submission.Phase
  Submission.WalkOperations

structure FiniteDomain where
  vertices : Finset HoneycombVertex


def FiniteDomain.IsInteriorVertex (domain : FiniteDomain) (vertex : HoneycombVertex) : Prop :=
  vertex ∈ domain.vertices ∧ ∀ direction : Fin 3, step vertex direction ∈ domain.vertices


def FiniteDomain.IsBoundaryEdge (domain : FiniteDomain) (edge : HoneycombEdge) : Prop :=
  (edge.falseEndpoint ∈ domain.vertices) ≠ (edge.trueEndpoint ∈ domain.vertices)


instance (domain : FiniteDomain) (vertex : HoneycombVertex) :
    Decidable (domain.IsInteriorVertex vertex) := by
  unfold FiniteDomain.IsInteriorVertex
  infer_instance


instance (domain : FiniteDomain) (edge : HoneycombEdge) :
    Decidable (domain.IsBoundaryEdge edge) := by
  unfold FiniteDomain.IsBoundaryEdge
  infer_instance


def WalkContainedIn {n : ℕ} (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : Prop :=
  ∀ index : Fin (n + 1), vertexAtFrom (walk.startVertex startEdge) walk.directions index ∈
    domain.vertices


instance {n : ℕ} (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : Decidable (WalkContainedIn domain startEdge walk) := by
  unfold WalkContainedIn
  infer_instance


def domainMidEdgeWalks (domain : FiniteDomain) (startEdge : HoneycombEdge) (n : ℕ) :
    Finset (MidEdgeWalkData n) :=
  (midEdgeWalks startEdge n).filter (WalkContainedIn domain startEdge)


def domainMidEdgeWalksTo (domain : FiniteDomain) (startEdge targetEdge : HoneycombEdge)
    (n : ℕ) : Finset (MidEdgeWalkData n) :=
  (domainMidEdgeWalks domain startEdge n).filter fun walk ↦ walk.endEdge startEdge = targetEdge


noncomputable def walkWeight {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : ℂ :=
  (Submission.Helpers.criticalFugacity ^ (n + 1) : ℝ) *
    cis (-(5 / 8 : ℝ) * midEdgeWinding startEdge walk)


noncomputable def nontrivialObservable (domain : FiniteDomain) (startEdge targetEdge : HoneycombEdge) :
    ℂ :=
  ∑ n ∈ Finset.range domain.vertices.card,
    ∑ walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n,
      walkWeight startEdge walk


noncomputable def parafermionicObservable (domain : FiniteDomain)
    (startEdge targetEdge : HoneycombEdge) : ℂ :=
  (if targetEdge = startEdge then 1 else 0) +
    nontrivialObservable domain startEdge targetEdge


theorem mem_domainMidEdgeWalksTo_iff {n : ℕ} {domain : FiniteDomain}
    {startEdge targetEdge : HoneycombEdge} {walk : MidEdgeWalkData n} :
    walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n ↔
      IsValidMidEdgeWalk startEdge walk ∧ WalkContainedIn domain startEdge walk ∧
        walk.endEdge startEdge = targetEdge := by
  simp [domainMidEdgeWalksTo, domainMidEdgeWalks, midEdgeWalks, and_assoc]


theorem walkContained_mono {n : ℕ} {smaller larger : FiniteDomain}
    (vertices_subset : smaller.vertices ⊆ larger.vertices)
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n}
    (walkContained : WalkContainedIn smaller startEdge walk) :
    WalkContainedIn larger startEdge walk := by
  intro index
  exact vertices_subset (walkContained index)


theorem domainMidEdgeWalksTo_mono {n : ℕ} {smaller larger : FiniteDomain}
    (vertices_subset : smaller.vertices ⊆ larger.vertices)
    (startEdge targetEdge : HoneycombEdge) :
    domainMidEdgeWalksTo smaller startEdge targetEdge n ⊆
      domainMidEdgeWalksTo larger startEdge targetEdge n := by
  intro walk walkMem
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem ⊢
  exact ⟨walkMem.1, walkContained_mono vertices_subset walkMem.2.1, walkMem.2.2⟩


theorem domainMidEdgeWalksTo_card_mono {n : ℕ} {smaller larger : FiniteDomain}
    (vertices_subset : smaller.vertices ⊆ larger.vertices)
    (startEdge targetEdge : HoneycombEdge) :
    (domainMidEdgeWalksTo smaller startEdge targetEdge n).card ≤
      (domainMidEdgeWalksTo larger startEdge targetEdge n).card :=
  Finset.card_le_card (domainMidEdgeWalksTo_mono vertices_subset startEdge targetEdge)


theorem walkContained_extendWalk_iff {n : ℕ} (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) (newEndDirection : Fin 3) :
    WalkContainedIn domain startEdge (extendWalk walk newEndDirection) ↔
      WalkContainedIn domain startEdge walk ∧
        step (walk.endVertex startEdge) walk.endDirection ∈ domain.vertices := by
  constructor
  · intro extendedContained
    constructor
    · intro index
      have oldVertexContained := extendedContained index.castSucc
      change vertexAtFrom (walk.startVertex startEdge)
        (appendDirection walk.directions walk.endDirection) index.castSucc ∈
          domain.vertices at oldVertexContained
      simpa using oldVertexContained
    · have newVertexContained := extendedContained (Fin.last (n + 1))
      change vertexAtFrom (walk.startVertex startEdge)
        (appendDirection walk.directions walk.endDirection) (Fin.last (n + 1)) ∈
          domain.vertices at newVertexContained
      simpa [MidEdgeWalkData.endVertex] using newVertexContained
  · rintro ⟨walkContained, newVertexContained⟩ index
    rcases Fin.eq_castSucc_or_eq_last index with ⟨oldIndex, rfl⟩ | rfl
    · change vertexAtFrom (walk.startVertex startEdge)
        (appendDirection walk.directions walk.endDirection) oldIndex.castSucc ∈ domain.vertices
      simpa using walkContained oldIndex
    · change vertexAtFrom (walk.startVertex startEdge)
        (appendDirection walk.directions walk.endDirection) (Fin.last (n + 1)) ∈ domain.vertices
      simpa [MidEdgeWalkData.endVertex] using newVertexContained


theorem walk_vertex_count_le_domain_card {n : ℕ} {domain : FiniteDomain}
    {startEdge : HoneycombEdge} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk startEdge walk)
    (walkContained : WalkContainedIn domain startEdge walk) :
    n + 1 ≤ domain.vertices.card := by
  let containedVertex : Fin (n + 1) → {vertex // vertex ∈ domain.vertices} :=
    fun index ↦ ⟨vertexAtFrom (walk.startVertex startEdge) walk.directions index,
      walkContained index⟩
  have vertexInjective : Function.Injective
      (vertexAtFrom (walk.startVertex startEdge) walk.directions) :=
    (injective_vertexAtFrom_iff (walk.startVertex startEdge) walk.directions).mpr
      ((isSelfAvoiding_iff_injective walk.directions).mp walkValid.1)
  have containedInjective : Function.Injective containedVertex := by
    intro left right verticesEqual
    exact vertexInjective (congrArg Subtype.val verticesEqual)
  simpa [containedVertex] using Fintype.card_le_of_injective containedVertex containedInjective


theorem mem_domainMidEdgeWalksTo_length_lt {n : ℕ} {domain : FiniteDomain}
    {startEdge targetEdge : HoneycombEdge} {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalksTo domain startEdge targetEdge n) :
    n < domain.vertices.card := by
  rw [mem_domainMidEdgeWalksTo_iff] at walkMem
  exact Nat.lt_of_succ_le
    (walk_vertex_count_le_domain_card walkMem.1 walkMem.2.1)


theorem interior_incidentEdge_not_boundary (domain : FiniteDomain)
    (vertex : HoneycombVertex) (direction : Fin 3)
    (vertexInterior : domain.IsInteriorVertex vertex) :
    ¬domain.IsBoundaryEdge (incidentEdge vertex direction) := by
  rcases vertexInterior with ⟨vertexMem, neighborsMem⟩
  have neighborMem := neighborsMem direction
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;>
    simp [FiniteDomain.IsBoundaryEdge, incidentEdge, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, step] at vertexMem neighborMem ⊢ <;>
    tauto


theorem interior_incidentEdge_ne_boundaryEdge (domain : FiniteDomain)
    (vertex : HoneycombVertex) (direction : Fin 3) (boundaryEdge : HoneycombEdge)
    (vertexInterior : domain.IsInteriorVertex vertex)
    (edgeBoundary : domain.IsBoundaryEdge boundaryEdge) :
    incidentEdge vertex direction ≠ boundaryEdge := by
  intro edgesEqual
  subst boundaryEdge
  exact interior_incidentEdge_not_boundary domain vertex direction vertexInterior edgeBoundary


noncomputable def localObservableSum (domain : FiniteDomain) (startEdge : HoneycombEdge)
    (vertex : HoneycombVertex) : ℂ :=
  ∑ direction : Fin 3,
    (edgeEmbedding (incidentEdge vertex direction) - vertexEmbedding vertex) *
      parafermionicObservable domain startEdge (incidentEdge vertex direction)

end Submission.Observable
