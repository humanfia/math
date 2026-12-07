import Submission.Helpers

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.MidEdge

open Submission.Helpers

structure HoneycombEdge where
  x : ℤ
  y : ℤ
  direction : Fin 3
deriving DecidableEq

def HoneycombEdge.falseEndpoint (edge : HoneycombEdge) : HoneycombVertex :=
  ⟨edge.x, edge.y, false⟩


def HoneycombEdge.trueEndpoint (edge : HoneycombEdge) : HoneycombVertex :=
  step edge.falseEndpoint edge.direction


def HoneycombEdge.endpoint (edge : HoneycombEdge) (atTrueEndpoint : Bool) : HoneycombVertex :=
  if atTrueEndpoint then edge.trueEndpoint else edge.falseEndpoint


def incidentEdge (vertex : HoneycombVertex) (direction : Fin 3) : HoneycombEdge :=
  if vertex.side then
    let falseEndpoint := step vertex direction
    ⟨falseEndpoint.x, falseEndpoint.y, direction⟩
  else
    ⟨vertex.x, vertex.y, direction⟩


theorem step_same_direction (vertex : HoneycombVertex) (direction : Fin 3) :
    step (step vertex direction) direction = vertex := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> simp [step]


@[simp]
theorem incidentEdge_direction (vertex : HoneycombVertex) (direction : Fin 3) :
    (incidentEdge vertex direction).direction = direction := by
  simp only [incidentEdge]
  split <;> rfl


theorem incidentEdge_injective (vertex : HoneycombVertex) :
    Function.Injective (incidentEdge vertex) := by
  intro leftDirection rightDirection edgesEqual
  simpa using congrArg HoneycombEdge.direction edgesEqual


@[simp]
theorem incidentEdge_falseEndpoint (edge : HoneycombEdge) :
    incidentEdge edge.falseEndpoint edge.direction = edge := by
  rcases edge with ⟨x, y, direction⟩
  simp [HoneycombEdge.falseEndpoint, incidentEdge]


@[simp]
theorem incidentEdge_trueEndpoint (edge : HoneycombEdge) :
    incidentEdge edge.trueEndpoint edge.direction = edge := by
  rcases edge with ⟨x, y, direction⟩
  fin_cases direction <;> simp [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint,
    incidentEdge, step]


@[simp]
theorem incidentEdge_endpoint (edge : HoneycombEdge) (atTrueEndpoint : Bool) :
    incidentEdge (edge.endpoint atTrueEndpoint) edge.direction = edge := by
  cases atTrueEndpoint <;> simp [HoneycombEdge.endpoint]


def vertexAtFrom {n : ℕ} (start : HoneycombVertex) (directions : Fin n → Fin 3)
    (index : Fin (n + 1)) : HoneycombVertex :=
  endpointFrom start ((List.ofFn directions).take index.1)


theorem recenter_vertexAtFrom {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    recenterEquiv start (vertexAtFrom start directions index) = vertexAt directions index := by
  unfold vertexAtFrom vertexAt
  change recenterEquiv start (endpointFrom start ((List.ofFn directions).take index.1)) =
    endpointFrom origin ((List.ofFn directions).take index.1)
  rw [recenterEquiv_endpointFrom, recenterEquiv_base]


theorem injective_vertexAtFrom_iff {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) :
    Function.Injective (vertexAtFrom start directions) ↔ Function.Injective (vertexAt directions) := by
  constructor
  · intro fromInjective leftIndex rightIndex verticesEqual
    apply fromInjective
    apply (recenterEquiv start).injective
    simpa [recenter_vertexAtFrom] using verticesEqual
  · intro rootedInjective leftIndex rightIndex verticesEqual
    apply rootedInjective
    rw [← recenter_vertexAtFrom start directions leftIndex,
      ← recenter_vertexAtFrom start directions rightIndex, verticesEqual]


structure MidEdgeWalkData (n : ℕ) where
  startAtTrueEndpoint : Bool
  directions : Fin n → Fin 3
  endDirection : Fin 3
deriving DecidableEq, Fintype


def MidEdgeWalkData.startVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : HoneycombVertex :=
  startEdge.endpoint walk.startAtTrueEndpoint


def MidEdgeWalkData.endVertex {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : HoneycombVertex :=
  endpointFrom (walk.startVertex startEdge) (List.ofFn walk.directions)


def MidEdgeWalkData.endEdge {n : ℕ} (startEdge : HoneycombEdge)
    (walk : MidEdgeWalkData n) : HoneycombEdge :=
  incidentEdge (walk.endVertex startEdge) walk.endDirection


def IsValidMidEdgeWalk {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) : Prop :=
  IsSelfAvoiding walk.directions ∧
    (∀ index : Fin n, index.1 = 0 → walk.directions index ≠ startEdge.direction) ∧
    (∀ index : Fin n, index.1 + 1 = n → walk.endDirection ≠ walk.directions index) ∧
    walk.endEdge startEdge ≠ startEdge


instance {n : ℕ} (startEdge : HoneycombEdge) (walk : MidEdgeWalkData n) :
    Decidable (IsValidMidEdgeWalk startEdge walk) := by
  unfold IsValidMidEdgeWalk
  infer_instance


def midEdgeWalks (startEdge : HoneycombEdge) (n : ℕ) : Finset (MidEdgeWalkData n) :=
  Finset.univ.filter (IsValidMidEdgeWalk startEdge)


def midEdgeWalkCount (startEdge : HoneycombEdge) (n : ℕ) : ℕ :=
  (midEdgeWalks startEdge n).card


def originEdge (direction : Fin 3) : HoneycombEdge :=
  ⟨origin.x, origin.y, direction⟩


@[simp]
theorem originEdge_falseEndpoint (direction : Fin 3) :
    (originEdge direction).falseEndpoint = origin := by
  rfl


def midEdgeDataEmbedding {n : ℕ} (walk : MidEdgeWalkData n) :
    (Bool × (Fin n → Fin 3)) × Fin 3 :=
  ((walk.startAtTrueEndpoint, walk.directions), walk.endDirection)


theorem midEdgeDataEmbedding_injective {n : ℕ} :
    Function.Injective (midEdgeDataEmbedding : MidEdgeWalkData n →
      (Bool × (Fin n → Fin 3)) × Fin 3) := by
  intro leftWalk rightWalk walksEqual
  rcases leftWalk with ⟨leftStart, leftDirections, leftEnd⟩
  rcases rightWalk with ⟨rightStart, rightDirections, rightEnd⟩
  simp only [midEdgeDataEmbedding, Prod.mk.injEq] at walksEqual
  rcases walksEqual with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl


theorem midEdgeWalkCount_le_six_mul_walkCount (startEdge : HoneycombEdge) (n : ℕ) :
    midEdgeWalkCount startEdge n ≤ 6 * walkCount n := by
  let targetWalks :=
    ((Finset.univ : Finset Bool) ×ˢ selfAvoidingDirections n) ×ˢ
      (Finset.univ : Finset (Fin 3))
  have mapsTo : Set.MapsTo (midEdgeDataEmbedding (n := n))
      (↑(midEdgeWalks startEdge n) : Set (MidEdgeWalkData n))
      (↑targetWalks : Set ((Bool × (Fin n → Fin 3)) × Fin 3)) := by
    intro walk walkMem
    have valid := (Finset.mem_filter.mp walkMem).2
    change midEdgeDataEmbedding walk ∈ targetWalks
    rw [Finset.mem_product, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, by
      simpa [midEdgeDataEmbedding, selfAvoidingDirections] using valid.1⟩,
      Finset.mem_univ _⟩
  calc
    midEdgeWalkCount startEdge n = (midEdgeWalks startEdge n).card := rfl
    _ ≤ targetWalks.card :=
      Finset.card_le_card_of_injOn (midEdgeDataEmbedding (n := n)) mapsTo
        midEdgeDataEmbedding_injective.injOn
    _ = 6 * walkCount n := by
      simp [targetWalks, selfAvoidingDirections, walkCount]
      ring


def otherDirection₁ (direction : Fin 3) : Fin 3 :=
  match direction.1 with
  | 0 => 1
  | 1 => 0
  | _ => 0


def otherDirection₂ (direction : Fin 3) : Fin 3 :=
  match direction.1 with
  | 0 => 2
  | 1 => 2
  | _ => 1


theorem otherDirection₁_ne (direction : Fin 3) : otherDirection₁ direction ≠ direction := by
  fin_cases direction <;> decide


theorem otherDirection₂_ne (direction : Fin 3) : otherDirection₂ direction ≠ direction := by
  fin_cases direction <;> decide


theorem otherDirections_ne (direction : Fin 3) :
    otherDirection₁ direction ≠ otherDirection₂ direction := by
  fin_cases direction <;> decide


theorem exists_terminalDirection (vertex : HoneycombVertex) (incomingDirection : Fin 3)
    (startEdge : HoneycombEdge) :
    ∃ endDirection : Fin 3,
      endDirection ≠ incomingDirection ∧ incidentEdge vertex endDirection ≠ startEdge := by
  by_cases firstReturns : incidentEdge vertex (otherDirection₁ incomingDirection) = startEdge
  · refine ⟨otherDirection₂ incomingDirection, otherDirection₂_ne incomingDirection, ?_⟩
    intro secondReturns
    have directionsEqual := incidentEdge_injective vertex (firstReturns.trans secondReturns.symm)
    exact otherDirections_ne incomingDirection directionsEqual
  · exact ⟨otherDirection₁ incomingDirection, otherDirection₁_ne incomingDirection, firstReturns⟩


def originMidEdgeWalks (n : ℕ) : Finset ((_ : Fin 3) × MidEdgeWalkData n) :=
  (Finset.univ : Finset (Fin 3)).sigma fun direction ↦
    (midEdgeWalks (originEdge direction) n).filter fun walk ↦
      walk.startAtTrueEndpoint = false


def originMidEdgeDirections {n : ℕ} (walk : (_ : Fin 3) × MidEdgeWalkData n) :
    Fin n → Fin 3 :=
  walk.2.directions


theorem exists_originMidEdgeWalk {n : ℕ} (directions : Fin n → Fin 3)
    (selfAvoiding : IsSelfAvoiding directions) :
    ∃ walk ∈ originMidEdgeWalks n, originMidEdgeDirections walk = directions := by
  cases n with
  | zero =>
      let startDirection : Fin 3 := 0
      let startEdge := originEdge startDirection
      obtain ⟨endDirection, _, endEdgeNe⟩ :=
        exists_terminalDirection origin startDirection startEdge
      let walk : MidEdgeWalkData 0 := ⟨false, directions, endDirection⟩
      have valid : IsValidMidEdgeWalk startEdge walk := by
        refine ⟨selfAvoiding, ?_, ?_, ?_⟩
        · intro index
          exact Fin.elim0 index
        · intro index
          exact Fin.elim0 index
        · simpa [walk, startEdge, MidEdgeWalkData.endEdge, MidEdgeWalkData.endVertex,
            MidEdgeWalkData.startVertex, HoneycombEdge.endpoint, endpointFrom] using endEdgeNe
      refine ⟨⟨startDirection, walk⟩, ?_, rfl⟩
      simp [originMidEdgeWalks, walk, startEdge, midEdgeWalks, valid]
  | succ k =>
      let firstIndex : Fin (k + 1) := ⟨0, by omega⟩
      let lastIndex : Fin (k + 1) := Fin.last k
      let startDirection := otherDirection₁ (directions firstIndex)
      let startEdge := originEdge startDirection
      let endVertex := endpoint (List.ofFn directions)
      obtain ⟨endDirection, endDirectionNe, endEdgeNe⟩ :=
        exists_terminalDirection endVertex (directions lastIndex) startEdge
      let walk : MidEdgeWalkData (k + 1) := ⟨false, directions, endDirection⟩
      have valid : IsValidMidEdgeWalk startEdge walk := by
        refine ⟨selfAvoiding, ?_, ?_, ?_⟩
        · intro index indexZero
          have index_eq : index = firstIndex := Fin.ext indexZero
          subst index
          simpa [walk, startEdge, originEdge, startDirection] using
            (otherDirection₁_ne (directions firstIndex)).symm
        · intro index indexLast
          have index_eq : index = lastIndex := by
            apply Fin.ext
            change index.1 = k
            omega
          subst index
          simpa [walk] using endDirectionNe
        · simpa [walk, startEdge, endVertex, MidEdgeWalkData.endEdge,
            MidEdgeWalkData.endVertex, MidEdgeWalkData.startVertex,
            HoneycombEdge.endpoint, endpointFrom, endpoint] using endEdgeNe
      refine ⟨⟨startDirection, walk⟩, ?_, rfl⟩
      simp [originMidEdgeWalks, walk, startEdge, midEdgeWalks, valid]


theorem walkCount_le_originMidEdgeWalks_card (n : ℕ) :
    walkCount n ≤ (originMidEdgeWalks n).card := by
  have surjective : Set.SurjOn (originMidEdgeDirections (n := n))
      (↑(originMidEdgeWalks n) : Set ((_ : Fin 3) × MidEdgeWalkData n))
      (↑(selfAvoidingDirections n) : Set (Fin n → Fin 3)) := by
    intro directions directionsMem
    have selfAvoiding : IsSelfAvoiding directions := by
      simpa [selfAvoidingDirections] using directionsMem
    obtain ⟨walk, walkMem, walkDirections⟩ :=
      exists_originMidEdgeWalk directions selfAvoiding
    exact ⟨walk, walkMem, walkDirections⟩
  change (selfAvoidingDirections n).card ≤ (originMidEdgeWalks n).card
  exact Finset.card_le_card_of_surjOn (originMidEdgeDirections (n := n)) surjective


theorem originMidEdgeWalks_card_le_sum (n : ℕ) :
    (originMidEdgeWalks n).card ≤
      ∑ direction : Fin 3, midEdgeWalkCount (originEdge direction) n := by
  rw [originMidEdgeWalks, Finset.card_sigma]
  calc
    (∑ direction ∈ (Finset.univ : Finset (Fin 3)),
        ((midEdgeWalks (originEdge direction) n).filter fun walk ↦
          walk.startAtTrueEndpoint = false).card) ≤
        ∑ direction ∈ (Finset.univ : Finset (Fin 3)),
          (midEdgeWalks (originEdge direction) n).card := by
      apply Finset.sum_le_sum
      intro direction _
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = ∑ direction : Fin 3, midEdgeWalkCount (originEdge direction) n := by
      simp [midEdgeWalkCount]


theorem walkCount_le_sum_midEdgeWalkCount (n : ℕ) :
    walkCount n ≤ ∑ direction : Fin 3, midEdgeWalkCount (originEdge direction) n :=
  (walkCount_le_originMidEdgeWalks_card n).trans (originMidEdgeWalks_card_le_sum n)


noncomputable def vertexSeriesTerm (x : ℝ) (n : ℕ) : ℝ :=
  (walkCount n : ℝ) * x ^ n


noncomputable def midEdgeSeriesTerm (startEdge : HoneycombEdge) (x : ℝ) (n : ℕ) : ℝ :=
  (midEdgeWalkCount startEdge n : ℝ) * x ^ (n + 1)


theorem vertexSeriesTerm_nonneg {x : ℝ} (x_nonneg : 0 ≤ x) (n : ℕ) :
    0 ≤ vertexSeriesTerm x n := by
  unfold vertexSeriesTerm
  positivity


theorem midEdgeSeriesTerm_nonneg {x : ℝ} (x_nonneg : 0 ≤ x)
    (startEdge : HoneycombEdge) (n : ℕ) :
    0 ≤ midEdgeSeriesTerm startEdge x n := by
  unfold midEdgeSeriesTerm
  positivity


theorem midEdgeSeriesTerm_le {x : ℝ} (x_nonneg : 0 ≤ x)
    (startEdge : HoneycombEdge) (n : ℕ) :
    midEdgeSeriesTerm startEdge x n ≤ 6 * x * vertexSeriesTerm x n := by
  have countBound :
      (midEdgeWalkCount startEdge n : ℝ) ≤ 6 * (walkCount n : ℝ) := by
    exact_mod_cast midEdgeWalkCount_le_six_mul_walkCount startEdge n
  calc
    midEdgeSeriesTerm startEdge x n =
        (midEdgeWalkCount startEdge n : ℝ) * x ^ (n + 1) := rfl
    _ ≤ (6 * (walkCount n : ℝ)) * x ^ (n + 1) :=
      mul_le_mul_of_nonneg_right countBound (by positivity)
    _ = 6 * x * vertexSeriesTerm x n := by
      rw [pow_succ]
      simp only [vertexSeriesTerm]
      ring


theorem vertexSeriesTerm_shift_le {x : ℝ} (x_nonneg : 0 ≤ x) (n : ℕ) :
    x * vertexSeriesTerm x n ≤
      ∑ direction : Fin 3, midEdgeSeriesTerm (originEdge direction) x n := by
  have countBound :
      (walkCount n : ℝ) ≤
        ∑ direction : Fin 3, (midEdgeWalkCount (originEdge direction) n : ℝ) := by
    exact_mod_cast walkCount_le_sum_midEdgeWalkCount n
  calc
    x * vertexSeriesTerm x n = (walkCount n : ℝ) * x ^ (n + 1) := by
      rw [pow_succ]
      simp only [vertexSeriesTerm]
      ring
    _ ≤ (∑ direction : Fin 3, (midEdgeWalkCount (originEdge direction) n : ℝ)) *
        x ^ (n + 1) := mul_le_mul_of_nonneg_right countBound (by positivity)
    _ = ∑ direction : Fin 3, midEdgeSeriesTerm (originEdge direction) x n := by
      simp only [midEdgeSeriesTerm, Finset.sum_mul]


theorem summable_midEdgeSeries_of_summable_vertexSeries {x : ℝ} (x_nonneg : 0 ≤ x)
    (startEdge : HoneycombEdge) (vertexSummable : Summable (vertexSeriesTerm x)) :
    Summable (midEdgeSeriesTerm startEdge x) := by
  apply Summable.of_nonneg_of_le (midEdgeSeriesTerm_nonneg x_nonneg startEdge)
    (midEdgeSeriesTerm_le x_nonneg startEdge)
  exact Summable.mul_left (6 * x) vertexSummable


theorem summable_vertexSeries_of_summable_originMidEdgeSeries {x : ℝ} (x_pos : 0 < x)
    (midEdgeSummable :
      ∀ direction : Fin 3, Summable (midEdgeSeriesTerm (originEdge direction) x)) :
    Summable (vertexSeriesTerm x) := by
  have sumSummable :
      Summable (fun n ↦ ∑ direction : Fin 3,
        midEdgeSeriesTerm (originEdge direction) x n) := by
    apply summable_sum
    intro direction _
    exact midEdgeSummable direction
  have shiftedSummable : Summable (fun n ↦ x * vertexSeriesTerm x n) := by
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg x_pos.le (vertexSeriesTerm_nonneg x_pos.le n)
    · exact vertexSeriesTerm_shift_le x_pos.le
    · exact sumSummable
  have rescaledSummable := Summable.mul_left x⁻¹ shiftedSummable
  simpa [x_pos.ne'] using rescaledSummable


theorem not_summable_vertexSeries_of_not_summable_midEdgeSeries {x : ℝ}
    (x_nonneg : 0 ≤ x) (startEdge : HoneycombEdge)
    (midEdgeNotSummable : ¬Summable (midEdgeSeriesTerm startEdge x)) :
    ¬Summable (vertexSeriesTerm x) := by
  intro vertexSummable
  exact midEdgeNotSummable
    (summable_midEdgeSeries_of_summable_vertexSeries x_nonneg startEdge vertexSummable)

end Submission.MidEdge
