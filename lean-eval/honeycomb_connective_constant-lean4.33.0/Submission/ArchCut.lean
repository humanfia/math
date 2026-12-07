import Submission.StripLimits
import Submission.WalkSegments
import Submission.BoundaryWinding

open LeanEval.Combinatorics.HoneycombConnectiveConstant
open Filter Topology

namespace Submission.ArchCut

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Submission.Helpers Submission.MidEdge Submission.Observable Submission.Strip
  Submission.StripLimits Submission.WalkOperations Submission.WalkSegments
  Submission.BoundaryWinding Submission.LocalPartition

def ArchCondition (width height n : ℕ) (walk : MidEdgeWalkData n) : Prop :=
  WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk ∧
    walk.endEdge distinguishedStartEdge ∈ leftBoundaryEdges width height

noncomputable instance (width height n : ℕ) (walk : MidEdgeWalkData n) :
    Decidable (ArchCondition width height n walk) := by
  unfold ArchCondition
  infer_instance

theorem leftBoundaryEdge_mem_any_width {width₁ width₂ height : ℕ}
    {edge : HoneycombEdge} (edgeMem : edge ∈ leftBoundaryEdges width₁ height) :
    edge ∈ leftBoundaryEdges width₂ height := by
  rw [mem_leftBoundaryEdges] at edgeMem ⊢
  rcases edgeMem with ⟨_, edgeLeft, edge_ne_start⟩
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  have trueMem := mem_finiteStrip_iff.mp (isLeftBoundaryEdge_trueEndpoint_mem edgeLeft)
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  have falseHorizontal :
      horizontalCoordinate (⟨x, y, false⟩ : HoneycombVertex) < 1 := by
    rcases edgeLeft.2 with falseOutside | trueOutside
    · exact falseOutside
    · norm_num [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
        horizontalCoordinate, boolInt] at trueOutside ⊢
      omega
  have trueTarget : (⟨x, y, 0⟩ : HoneycombEdge).trueEndpoint ∈
      (finiteStrip width₂ height).vertices := by
    rw [mem_finiteStrip_iff]
    norm_num [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt] at trueMem falseHorizontal ⊢
    omega
  have falseNotTarget : (⟨x, y, 0⟩ : HoneycombEdge).falseEndpoint ∉
      (finiteStrip width₂ height).vertices := by
    exact not_mem_finiteStrip_of_horizontal_lt falseHorizontal
  have targetBoundary : (finiteStrip width₂ height).IsBoundaryEdge
      (⟨x, y, 0⟩ : HoneycombEdge) := by
    intro membershipEqual
    exact falseNotTarget (membershipEqual.mpr trueTarget)
  exact ⟨mem_domainBoundaryEdges.mpr
      ⟨trueEndpoint_mem_domainIncidentEdges trueTarget, targetBoundary⟩,
    ⟨targetBoundary, Or.inl falseHorizontal⟩, edge_ne_start⟩

theorem ArchCondition.mono_width {width₁ width₂ height n : ℕ}
    (width_le : width₁ ≤ width₂) {walk : MidEdgeWalkData n}
    (condition : ArchCondition width₁ height n walk) :
    ArchCondition width₂ height n walk :=
  ⟨walkContained_finiteStrip_mono width_le le_rfl condition.1,
    leftBoundaryEdge_mem_any_width condition.2⟩

private theorem startVertex_mem_finiteStrip (width height : ℕ) :
    distinguishedStartEdge.trueEndpoint ∈ (finiteStrip width height).vertices := by
  rw [mem_finiteStrip_iff]
  norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.trueEndpoint,
    HoneycombEdge.falseEndpoint, step, InFiniteStrip, InInfiniteStrip,
    horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate, boolInt]
  omega

theorem exists_rightBoundary_cut {width height n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (largeArch : ArchCondition (width + 1) height n walk)
    (notSmallArch : ¬ArchCondition width height n walk) :
    ∃ cut : Fin (n + 1),
      horizontalCoordinate
          (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3 := by
  have notSmallContained :
      ¬WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk := by
    intro smallContained
    exact notSmallArch ⟨smallContained, leftBoundaryEdge_mem_any_width largeArch.2⟩
  have existsBad : ∃ index : Fin (n + 1),
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions index ∉
        (finiteStrip width height).vertices := by
    simpa only [WalkContainedIn, Classical.not_forall] using notSmallContained
  let bad : ℕ → Prop := fun index ↦ ∃ index_lt : index < n + 1,
    vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
        ⟨index, index_lt⟩ ∉ (finiteStrip width height).vertices
  have existsBadNat : ∃ index, bad index := by
    obtain ⟨index, indexBad⟩ := existsBad
    exact ⟨index.val, index.isLt, indexBad⟩
  let firstBad := Nat.find existsBadNat
  have firstBadSpec := Nat.find_spec existsBadNat
  obtain ⟨firstBad_lt, firstBadOutside⟩ := firstBadSpec
  let firstBadIndex : Fin (n + 1) := ⟨firstBad, firstBad_lt⟩
  have walkStartsTrue := contained_distinguishedStart_walk_starts_true largeArch.1
  have firstBad_pos : 0 < firstBad := by
    by_contra firstBad_not_pos
    have firstBad_zero : firstBad = 0 := by omega
    have startEq :
        vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
            firstBadIndex = distinguishedStartEdge.trueEndpoint := by
      rw [show firstBadIndex = 0 by apply Fin.ext; exact firstBad_zero]
      simp [vertexAtFrom, endpointFrom, MidEdgeWalkData.startVertex, walkStartsTrue,
        HoneycombEdge.endpoint]
    exact firstBadOutside (startEq ▸ startVertex_mem_finiteStrip width height)
  have endVertexSmall : walk.endVertex distinguishedStartEdge ∈
      (finiteStrip width height).vertices := by
    have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
    have endSide := endVertex_side_of_leftBoundary largeArch.1 endLeft
    have endVertexEq := walk_endVertex_eq_endEdge_endpoint distinguishedStartEdge walk
    rw [endSide] at endVertexEq
    change walk.endVertex distinguishedStartEdge =
      (walk.endEdge distinguishedStartEdge).trueEndpoint at endVertexEq
    rw [endVertexEq]
    exact isLeftBoundaryEdge_trueEndpoint_mem
      ((mem_leftBoundaryEdges.mp
        (leftBoundaryEdge_mem_any_width (width₂ := width) largeArch.2)).2.1)
  have firstBad_lt_n : firstBad < n := by
    by_contra firstBad_not_lt
    have firstBad_eq_n : firstBad = n := by omega
    have endEq :
        vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
            firstBadIndex = walk.endVertex distinguishedStartEdge := by
      rw [show firstBadIndex = Fin.last n by
        apply Fin.ext
        change firstBad = n
        exact firstBad_eq_n]
      exact (endVertex_eq_vertexAtFrom_last distinguishedStartEdge walk).symm
    exact firstBadOutside (endEq ▸ endVertexSmall)
  have previousInside :
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
          (⟨firstBad - 1, by omega⟩ : Fin (n + 1)) ∈
        (finiteStrip width height).vertices := by
    by_contra previousOutside
    exact (Nat.find_min existsBadNat (show firstBad - 1 < firstBad by omega))
      ⟨by omega, previousOutside⟩
  have currentLarge := mem_finiteStrip_iff.mp (largeArch.1 firstBadIndex)
  change vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
      firstBadIndex ∉ (finiteStrip width height).vertices at firstBadOutside
  have currentHorizontal_gt : 3 * width + 3 <
      horizontalCoordinate
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
          firstBadIndex) := by
    by_contra horizontal_not_gt
    apply firstBadOutside
    rw [mem_finiteStrip_iff]
    exact ⟨⟨currentLarge.1.1, by omega⟩, currentLarge.2⟩
  generalize currentEq : (vertexAtFrom (walk.startVertex distinguishedStartEdge)
    walk.directions firstBadIndex) = current at currentLarge currentHorizontal_gt
  rcases current with ⟨currentX, currentY, currentSide⟩
  cases currentSide with
  | false =>
      refine ⟨firstBadIndex, ?_⟩
      rw [currentEq]
      norm_num [InFiniteStrip, InInfiniteStrip, horizontalCoordinate, boolInt] at currentHorizontal_gt currentLarge
      simp only [horizontalCoordinate, boolInt, Bool.false_eq_true, ↓reduceIte]
      omega
  | true =>
      have currentHorizontal :
          horizontalCoordinate (⟨currentX, currentY, true⟩ : HoneycombVertex) =
            3 * width + 5 := by
        norm_num [InFiniteStrip, InInfiniteStrip, horizontalCoordinate, boolInt] at currentHorizontal_gt currentLarge
        change 3 * (currentX + currentY) + 2 = 3 * (width : ℤ) + 5
        omega
      let previousDirection : Fin n := ⟨firstBad - 1, by omega⟩
      let nextDirection : Fin n := ⟨firstBad, firstBad_lt_n⟩
      have currentStep :
          (⟨currentX, currentY, true⟩ : HoneycombVertex) =
            step (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
              previousDirection.castSucc) (walk.directions previousDirection) := by
        have stepEq := vertexAtFrom_succ
          (walk.startVertex distinguishedStartEdge) walk.directions previousDirection
        rw [show previousDirection.succ = firstBadIndex by
          apply Fin.ext
          change firstBad - 1 + 1 = firstBad
          omega]
          at stepEq
        rw [currentEq] at stepEq
        exact stepEq
      have previousHorizontal_le :
          horizontalCoordinate
              (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                previousDirection.castSucc) ≤ 3 * width + 3 := by
        have previousStrip := mem_finiteStrip_iff.mp previousInside
        have previousIndexEq : previousDirection.castSucc =
            (⟨firstBad - 1, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ext
          rfl
        rw [previousIndexEq]
        exact previousStrip.1.2
      have previousDirection_zero : walk.directions previousDirection = 0 := by
        generalize previousVertexEq : vertexAtFrom
          (walk.startVertex distinguishedStartEdge) walk.directions
            previousDirection.castSucc = previousVertex at currentStep previousHorizontal_le
        rcases previousVertex with ⟨previousX, previousY, previousSide⟩
        generalize directionEq : walk.directions previousDirection = direction
        fin_cases direction
        · rfl
        all_goals
          exfalso
          rw [directionEq] at currentStep
          cases previousSide with
          | false =>
              norm_num [step, horizontalCoordinate, boolInt] at currentStep previousHorizontal_le currentHorizontal
              omega
          | true =>
              have sideEq := congrArg HoneycombVertex.side currentStep
              norm_num [step] at sideEq
      have adjacentDirections_ne :
          walk.directions previousDirection ≠ walk.directions nextDirection := by
        intro directionsEq
        have previousStep := vertexAtFrom_succ
          (walk.startVertex distinguishedStartEdge) walk.directions previousDirection
        have nextStep := vertexAtFrom_succ
          (walk.startVertex distinguishedStartEdge) walk.directions nextDirection
        have repeatedVertex :
            vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                nextDirection.succ =
              vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                previousDirection.castSucc := by
          calc
            _ = step
                (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                  nextDirection.castSucc) (walk.directions nextDirection) := nextStep
            _ = step
                (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                  firstBadIndex) (walk.directions previousDirection) := by
                  rw [directionsEq]
                  congr 2
            _ = step
                (step
                  (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
                    previousDirection.castSucc) (walk.directions previousDirection))
                (walk.directions previousDirection) := by rw [currentEq, currentStep]
            _ = _ := step_same_direction _ _
        have vertexInjective : Function.Injective
            (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions) :=
          (injective_vertexAtFrom_iff _ _).mpr
            ((isSelfAvoiding_iff_injective _).mp walkValid.1)
        have indicesEqual := congrArg Fin.val (vertexInjective repeatedVertex)
        simp [nextDirection, previousDirection] at indicesEqual
        omega
      have nextDirection_ne_zero : walk.directions nextDirection ≠ 0 := by
        rw [← previousDirection_zero]
        exact adjacentDirections_ne.symm
      refine ⟨⟨firstBad + 1, by omega⟩, ?_⟩
      have nextStep := vertexAtFrom_succ
        (walk.startVertex distinguishedStartEdge) walk.directions nextDirection
      rw [show nextDirection.succ = (⟨firstBad + 1, by omega⟩ : Fin (n + 1)) by
        apply Fin.ext; simp [nextDirection]] at nextStep
      have nextCastEq : nextDirection.castSucc = firstBadIndex := by
        apply Fin.ext
        rfl
      rw [nextCastEq, currentEq] at nextStep
      generalize nextDirectionEq : walk.directions nextDirection = direction
      fin_cases direction
      · exact (nextDirection_ne_zero (by simpa using nextDirectionEq)).elim
      all_goals
        rw [nextDirectionEq] at nextStep
        have nextHorizontal := congrArg horizontalCoordinate nextStep
        norm_num [step, horizontalCoordinate, boolInt] at nextHorizontal currentHorizontal ⊢
        omega

def splitCastDirections {n : ℕ} (directions : Fin n → Fin 3)
    (cut : Fin (n + 1)) : Fin (cut.val + (n - cut.val)) → Fin 3 :=
  fun index ↦ directions (Fin.cast (by omega) index)

def archPrefixBridge {n : ℕ} (walk : MidEdgeWalkData n) (cut : Fin (n + 1)) :
    MidEdgeWalkData cut.val where
  startAtTrueEndpoint := true
  directions := prefixDirections (splitCastDirections walk.directions cut)
  endDirection := 0

noncomputable def archSuffixBridge {n : ℕ} (walk : MidEdgeWalkData n)
    (cut : Fin (n + 1)) : MidEdgeWalkData (n - cut.val) where
  startAtTrueEndpoint := true
  directions := reverseDirections
    (suffixDirections (splitCastDirections walk.directions cut))
  endDirection := 0

private theorem splitCastDirections_eq {n : ℕ} (directions : Fin n → Fin 3)
    (cut : Fin (n + 1)) :
    List.ofFn (splitCastDirections directions cut) = List.ofFn directions := by
  apply List.ext_get
  · simp
    omega
  · intro index leftBound rightBound
    rw [List.get_ofFn, List.get_ofFn]
    rfl

private theorem splitCastDirections_heq {n : ℕ} (directions : Fin n → Fin 3)
    (cut : Fin (n + 1)) :
    splitCastDirections directions cut ≍ directions := by
  have sizeEq : cut.val + (n - cut.val) = n := by omega
  apply (Fin.heq_fun_iff sizeEq).mpr
  intro index
  rfl

theorem vertexAtFrom_splitCastDirections {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (cut : Fin (n + 1))
    (index : Fin (cut.val + (n - cut.val) + 1)) :
    vertexAtFrom start (splitCastDirections directions cut) index =
      vertexAtFrom start directions ⟨index.val, by omega⟩ := by
  unfold vertexAtFrom
  rw [splitCastDirections_eq]

theorem isSelfAvoiding_splitCastDirections {n : ℕ} {directions : Fin n → Fin 3}
    (selfAvoiding : IsSelfAvoiding directions) (cut : Fin (n + 1)) :
    IsSelfAvoiding (splitCastDirections directions cut) := by
  rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
  intro left right verticesEqual
  change vertexAtFrom origin (splitCastDirections directions cut) left =
    vertexAtFrom origin (splitCastDirections directions cut) right at verticesEqual
  rw [vertexAtFrom_splitCastDirections, vertexAtFrom_splitCastDirections] at verticesEqual
  have fullIndicesEqual := selfAvoiding verticesEqual
  apply Fin.ext
  exact congrArg (fun index : Fin (n + 1) ↦ index.val) fullIndicesEqual

theorem isSelfAvoiding_archPrefixBridge {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (cut : Fin (n + 1)) :
    IsSelfAvoiding (archPrefixBridge walk cut).directions := by
  exact isSelfAvoiding_prefixDirections
    (isSelfAvoiding_splitCastDirections walkValid.1 cut)

theorem isSelfAvoiding_archSuffixBridge {n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (cut : Fin (n + 1)) :
    IsSelfAvoiding (archSuffixBridge walk cut).directions := by
  apply isSelfAvoiding_reverseDirections
  exact isSelfAvoiding_suffixDirections
    (isSelfAvoiding_splitCastDirections walkValid.1 cut)

theorem archPrefixBridge_vertex {n : ℕ} {walk : MidEdgeWalkData n}
    (walkStartsTrue : walk.startAtTrueEndpoint = true) (cut : Fin (n + 1))
    (index : Fin (cut.val + 1)) :
    vertexAtFrom ((archPrefixBridge walk cut).startVertex distinguishedStartEdge)
        (archPrefixBridge walk cut).directions index =
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
        ⟨index.val, by omega⟩ := by
  change vertexAtFrom distinguishedStartEdge.trueEndpoint
      (prefixDirections (splitCastDirections walk.directions cut)) index = _
  rw [show walk.startVertex distinguishedStartEdge = distinguishedStartEdge.trueEndpoint by
    simp [MidEdgeWalkData.startVertex, HoneycombEdge.endpoint, walkStartsTrue]]
  rw [vertexAtFrom_prefixDirections]
  exact vertexAtFrom_splitCastDirections _ _ _ _

theorem archPrefixBridge_endVertex {n : ℕ} {walk : MidEdgeWalkData n}
    (walkStartsTrue : walk.startAtTrueEndpoint = true) (cut : Fin (n + 1)) :
    (archPrefixBridge walk cut).endVertex distinguishedStartEdge =
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut := by
  rw [endVertex_eq_vertexAtFrom_last]
  rw [archPrefixBridge_vertex walkStartsTrue]
  congr 1

theorem rightBoundaryEdge_of_horizontal_max {width height : ℕ}
    {vertex : HoneycombVertex}
    (vertexMem : vertex ∈ (finiteStrip width height).vertices)
    (horizontalMax : horizontalCoordinate vertex = 3 * width + 3) :
    incidentEdge vertex 0 ∈ rightBoundaryEdges width height := by
  have vertexSide : vertex.side = false := by
    rcases vertex with ⟨x, y, side⟩
    cases side
    · rfl
    · norm_num [horizontalCoordinate, boolInt] at horizontalMax
      omega
  rcases vertex with ⟨x, y, side⟩
  simp only at vertexSide
  subst side
  rw [mem_rightBoundaryEdges]
  have trueHorizontal : 3 * width + 3 <
      horizontalCoordinate (incidentEdge (⟨x, y, false⟩ : HoneycombVertex) 0).trueEndpoint := by
    norm_num [incidentEdge, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint,
      step, horizontalCoordinate, boolInt] at horizontalMax ⊢
    omega
  have trueNotMem :
      (incidentEdge (⟨x, y, false⟩ : HoneycombVertex) 0).trueEndpoint ∉
        (finiteStrip width height).vertices :=
    not_mem_finiteStrip_of_horizontal_gt trueHorizontal
  have falseEq :
      (incidentEdge (⟨x, y, false⟩ : HoneycombVertex) 0).falseEndpoint =
        (⟨x, y, false⟩ : HoneycombVertex) := by
    rfl
  have edgeBoundary : (finiteStrip width height).IsBoundaryEdge
      (incidentEdge (⟨x, y, false⟩ : HoneycombVertex) 0) := by
    intro membershipEqual
    exact trueNotMem (membershipEqual.mp (falseEq ▸ vertexMem))
  exact ⟨mem_domainBoundaryEdges.mpr
      ⟨falseEndpoint_mem_domainIncidentEdges (falseEq ▸ vertexMem), edgeBoundary⟩,
    edgeBoundary, Or.inr trueHorizontal⟩

theorem archPrefixBridge_right {width height n : ℕ} {walk : MidEdgeWalkData n}
    (walkStartsTrue : walk.startAtTrueEndpoint = true)
    (largeContained : WalkContainedIn (finiteStrip (width + 1) height)
      distinguishedStartEdge walk)
    {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    (archPrefixBridge walk cut).endEdge distinguishedStartEdge ∈
      rightBoundaryEdges (width + 1) height := by
  rw [MidEdgeWalkData.endEdge, archPrefixBridge_endVertex walkStartsTrue]
  exact rightBoundaryEdge_of_horizontal_max (largeContained cut) cutHorizontal

theorem leftBoundary_trueEndpoint_horizontal {width height : ℕ} {edge : HoneycombEdge}
    (edgeLeft : IsLeftBoundaryEdge width height edge) :
    horizontalCoordinate edge.trueEndpoint = 2 := by
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  have trueMem := mem_finiteStrip_iff.mp (isLeftBoundaryEdge_trueEndpoint_mem edgeLeft)
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  rcases edgeLeft.2 with falseOutside | trueOutside
  · norm_num [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt] at falseOutside trueMem ⊢
    omega
  · norm_num [HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
      InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt] at trueOutside trueMem ⊢
    omega

theorem leftBoundary_falseEndpoint_horizontal {width height : ℕ} {edge : HoneycombEdge}
    (edgeLeft : IsLeftBoundaryEdge width height edge) :
    horizontalCoordinate edge.falseEndpoint = 0 := by
  have edgeDirection := isLeftBoundaryEdge_direction edgeLeft
  have trueHorizontal := leftBoundary_trueEndpoint_horizontal edgeLeft
  rcases edge with ⟨x, y, direction⟩
  change direction = 0 at edgeDirection
  subst direction
  norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
    horizontalCoordinate, boolInt] at trueHorizontal ⊢
  omega

theorem horizontal_max_side_false {width : ℕ} {vertex : HoneycombVertex}
    (horizontalMax : horizontalCoordinate vertex = 3 * width + 3) :
    vertex.side = false := by
  rcases vertex with ⟨x, y, side⟩
  cases side
  · rfl
  · norm_num [horizontalCoordinate, boolInt] at horizontalMax
    omega

theorem rightmost_cut_pos {width n : ℕ} {walk : MidEdgeWalkData n}
    (walkStartsTrue : walk.startAtTrueEndpoint = true) {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    0 < cut.val := by
  by_contra cut_not_pos
  have cutZero : cut = 0 := by
    apply Fin.ext
    exact Nat.eq_zero_of_not_pos cut_not_pos
  rw [cutZero] at cutHorizontal
  simp [vertexAtFrom, endpointFrom, MidEdgeWalkData.startVertex, walkStartsTrue,
    HoneycombEdge.endpoint, distinguishedStartEdge, originEdge, origin,
    HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
    horizontalCoordinate, boolInt] at cutHorizontal
  omega

theorem rightmost_cut_lt {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition (width + 1) height n walk) {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    cut.val < n := by
  by_contra cut_not_lt
  have cutLast : cut = Fin.last n := by
    apply Fin.ext
    simp
    omega
  have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
  have endSide := endVertex_side_of_leftBoundary largeArch.1 endLeft
  have endVertexEq := walk_endVertex_eq_endEdge_endpoint distinguishedStartEdge walk
  rw [endSide] at endVertexEq
  change walk.endVertex distinguishedStartEdge =
    (walk.endEdge distinguishedStartEdge).trueEndpoint at endVertexEq
  rw [cutLast, ← endVertex_eq_vertexAtFrom_last, endVertexEq] at cutHorizontal
  rw [leftBoundary_trueEndpoint_horizontal endLeft] at cutHorizontal
  omega

theorem incoming_direction_ne_zero_at_rightmost {width height n : ℕ}
    {walk : MidEdgeWalkData n}
    (largeContained : WalkContainedIn (finiteStrip (width + 1) height)
      distinguishedStartEdge walk)
    {cut : Fin (n + 1)} (cut_pos : 0 < cut.val)
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    walk.directions ⟨cut.val - 1, by omega⟩ ≠ 0 := by
  let previousDirection : Fin n := ⟨cut.val - 1, by omega⟩
  intro directionZero
  have stepEq := vertexAtFrom_succ
    (walk.startVertex distinguishedStartEdge) walk.directions previousDirection
  have successorEq : previousDirection.succ = cut := by
    apply Fin.ext
    change cut.val - 1 + 1 = cut.val
    omega
  rw [successorEq, directionZero] at stepEq
  have cutSide := horizontal_max_side_false cutHorizontal
  have previousMem := mem_finiteStrip_iff.mp
    (largeContained previousDirection.castSucc)
  generalize previousVertexEq : vertexAtFrom
    (walk.startVertex distinguishedStartEdge) walk.directions
      previousDirection.castSucc = previousVertex at stepEq previousMem
  rcases previousVertex with ⟨previousX, previousY, previousSide⟩
  cases previousSide with
  | false =>
      have sideEq := congrArg HoneycombVertex.side stepEq
      rw [cutSide] at sideEq
      norm_num [step] at sideEq
  | true =>
      have coordinateEq := congrArg horizontalCoordinate stepEq
      norm_num [step, InFiniteStrip, InInfiniteStrip, horizontalCoordinate, boolInt] at coordinateEq previousMem cutHorizontal
      omega

theorem outgoing_direction_ne_zero_at_rightmost {width height n : ℕ}
    {walk : MidEdgeWalkData n}
    (largeContained : WalkContainedIn (finiteStrip (width + 1) height)
      distinguishedStartEdge walk)
    {cut : Fin (n + 1)} (cut_lt : cut.val < n)
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    walk.directions ⟨cut.val, cut_lt⟩ ≠ 0 := by
  let nextDirection : Fin n := ⟨cut.val, cut_lt⟩
  intro directionZero
  have stepEq := vertexAtFrom_succ
    (walk.startVertex distinguishedStartEdge) walk.directions nextDirection
  have currentEq : nextDirection.castSucc = cut := by
    apply Fin.ext
    rfl
  rw [currentEq, directionZero] at stepEq
  have nextMem := mem_finiteStrip_iff.mp (largeContained nextDirection.succ)
  have cutSide := horizontal_max_side_false cutHorizontal
  have coordinateEq := congrArg horizontalCoordinate stepEq
  generalize cutVertexEq : (vertexAtFrom (walk.startVertex distinguishedStartEdge)
    walk.directions cut) = cutVertex at coordinateEq cutHorizontal cutSide
  rcases cutVertex with ⟨cutX, cutY, cutVertexSide⟩
  simp only at cutSide
  subst cutVertexSide
  norm_num [step, InFiniteStrip, InInfiniteStrip, horizontalCoordinate, boolInt] at coordinateEq nextMem cutHorizontal
  omega

def archCutHeight (width height : ℕ) : ℕ := width + 2 * height + 3

theorem height_le_archCutHeight (width height : ℕ) :
    height ≤ archCutHeight width height := by
  simp [archCutHeight]
  omega

theorem archPrefixBridge_contained {width height n : ℕ} {walk : MidEdgeWalkData n}
    (walkStartsTrue : walk.startAtTrueEndpoint = true)
    (largeContained : WalkContainedIn (finiteStrip (width + 1) height)
      distinguishedStartEdge walk) (cut : Fin (n + 1)) :
    WalkContainedIn (finiteStrip (width + 1) (archCutHeight width height))
      distinguishedStartEdge (archPrefixBridge walk cut) := by
  intro index
  rw [mem_finiteStrip_iff]
  rw [archPrefixBridge_vertex walkStartsTrue]
  exact inFiniteStrip_mono le_rfl (height_le_archCutHeight width height)
    (mem_finiteStrip_iff.mp (largeContained ⟨index.val, by omega⟩))

theorem archPrefixBridge_valid {width height n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (largeArch : ArchCondition (width + 1) height n walk)
    {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    IsValidMidEdgeWalk distinguishedStartEdge (archPrefixBridge walk cut) := by
  have walkStartsTrue := contained_distinguishedStart_walk_starts_true largeArch.1
  have cut_pos := rightmost_cut_pos walkStartsTrue cutHorizontal
  refine ⟨isSelfAvoiding_archPrefixBridge walkValid cut, ?_, ?_, ?_⟩
  · intro index index_zero
    apply walkValid.2.1
    simpa using index_zero
  · intro index index_last
    have incomingNe := incoming_direction_ne_zero_at_rightmost largeArch.1 cut_pos
      cutHorizontal
    change (0 : Fin 3) ≠ prefixDirections
      (splitCastDirections walk.directions cut) index
    intro zeroEq
    apply incomingNe
    symm
    change (0 : Fin 3) = walk.directions
      (Fin.cast (by omega) (Fin.castAdd (n - cut.val) index)) at zeroEq
    rw [show Fin.cast (by omega) (Fin.castAdd (n - cut.val) index) =
        (⟨cut.val - 1, by omega⟩ : Fin n) by
      apply Fin.ext
      simp
      omega] at zeroEq
    exact zeroEq
  · intro endEq
    have rightMem := archPrefixBridge_right walkStartsTrue largeArch.1 cutHorizontal
    rw [endEq] at rightMem
    exact distinguishedStartEdge_not_mem_rightBoundaryEdges _ _ rightMem

def archTerminalTranslate {n : ℕ} (walk : MidEdgeWalkData n)
    (vertex : HoneycombVertex) : HoneycombVertex :=
  translate (-(walk.endEdge distinguishedStartEdge).x)
    (-(walk.endEdge distinguishedStartEdge).y) vertex

theorem archTerminalTranslate_endVertex {width height n : ℕ}
    {walk : MidEdgeWalkData n} (largeArch : ArchCondition width height n walk) :
    archTerminalTranslate walk (walk.endVertex distinguishedStartEdge) =
      distinguishedStartEdge.trueEndpoint := by
  have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
  have endDirection := isLeftBoundaryEdge_direction endLeft
  have endSide := endVertex_side_of_leftBoundary largeArch.1 endLeft
  have endVertexEq := walk_endVertex_eq_endEdge_endpoint distinguishedStartEdge walk
  rw [endSide] at endVertexEq
  change walk.endVertex distinguishedStartEdge =
    (walk.endEdge distinguishedStartEdge).trueEndpoint at endVertexEq
  rcases endEdgeEq : walk.endEdge distinguishedStartEdge with ⟨endX, endY, direction⟩
  rw [endEdgeEq] at endDirection
  change direction = 0 at endDirection
  subst direction
  unfold archTerminalTranslate
  rw [endVertexEq, endEdgeEq]
  simp [Submission.Helpers.translate, distinguishedStartEdge, originEdge, origin,
    HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step]

theorem archSuffixForward_vertex {n : ℕ} {walk : MidEdgeWalkData n}
    (cut : Fin (n + 1)) (index : Fin (n - cut.val + 1)) :
    vertexAtFrom
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut)
        (suffixDirections (splitCastDirections walk.directions cut)) index =
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
        ⟨cut.val + index.val, by omega⟩ := by
  have suffixVertex := vertexAtFrom_suffixDirections
    (walk.startVertex distinguishedStartEdge)
    (splitCastDirections walk.directions cut) index
  rw [vertexAtFrom_splitCastDirections, vertexAtFrom_splitCastDirections] at suffixVertex
  exact suffixVertex

theorem archSuffixForward_endVertex {n : ℕ} {walk : MidEdgeWalkData n}
    (cut : Fin (n + 1)) :
    endpointFrom
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut)
        (List.ofFn (suffixDirections (splitCastDirections walk.directions cut))) =
      walk.endVertex distinguishedStartEdge := by
  have lastVertex := archSuffixForward_vertex (walk := walk) cut
    (Fin.last (n - cut.val))
  rw [show (⟨cut.val + (Fin.last (n - cut.val)).val, by omega⟩ : Fin (n + 1)) =
      Fin.last n by
    apply Fin.ext
    simp
    omega] at lastVertex
  rw [← endVertex_eq_vertexAtFrom_last] at lastVertex
  simpa [vertexAtFrom, List.take_of_length_le] using lastVertex

theorem archSuffixReverse_vertex {n : ℕ} {walk : MidEdgeWalkData n}
    (cut : Fin (n + 1)) (index : Fin (n - cut.val + 1)) :
    vertexAtFrom (walk.endVertex distinguishedStartEdge)
        (reverseDirections
          (suffixDirections (splitCastDirections walk.directions cut))) index =
      vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
        ⟨cut.val + index.rev.val, by omega⟩ := by
  rw [← archSuffixForward_endVertex cut]
  rw [vertexAtFrom_reverseDirections]
  exact archSuffixForward_vertex cut index.rev

theorem archSuffixBridge_vertex {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition width height n walk) (cut : Fin (n + 1))
    (index : Fin (n - cut.val + 1)) :
    vertexAtFrom ((archSuffixBridge walk cut).startVertex distinguishedStartEdge)
        (archSuffixBridge walk cut).directions index =
      archTerminalTranslate walk
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions
          ⟨cut.val + index.rev.val, by omega⟩) := by
  change vertexAtFrom distinguishedStartEdge.trueEndpoint
      (reverseDirections
        (suffixDirections (splitCastDirections walk.directions cut))) index = _
  rw [← archTerminalTranslate_endVertex largeArch]
  unfold archTerminalTranslate
  rw [← translate_vertexAtFrom]
  rw [archSuffixReverse_vertex]

theorem archSuffixBridge_endVertex {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition width height n walk) (cut : Fin (n + 1)) :
    (archSuffixBridge walk cut).endVertex distinguishedStartEdge =
      archTerminalTranslate walk
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) := by
  rw [endVertex_eq_vertexAtFrom_last]
  rw [archSuffixBridge_vertex largeArch]
  congr 2
  apply Fin.ext
  simp

theorem archTerminalTranslate_preserves_horizontal {width height n : ℕ}
    {walk : MidEdgeWalkData n} (largeArch : ArchCondition width height n walk)
    (vertex : HoneycombVertex) :
    horizontalCoordinate (archTerminalTranslate walk vertex) =
      horizontalCoordinate vertex := by
  have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
  have falseHorizontal := leftBoundary_falseEndpoint_horizontal endLeft
  rcases endEdgeEq : walk.endEdge distinguishedStartEdge with ⟨endX, endY, direction⟩
  rcases vertex with ⟨vertexX, vertexY, vertexSide⟩
  unfold archTerminalTranslate
  rw [endEdgeEq] at falseHorizontal ⊢
  norm_num [archTerminalTranslate, Submission.Helpers.translate, HoneycombEdge.falseEndpoint,
    horizontalCoordinate, boolInt, endEdgeEq] at falseHorizontal ⊢
  cases vertexSide <;> norm_num at * <;> omega

theorem archTerminalTranslate_mem {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition (width + 1) height n walk) {vertex : HoneycombVertex}
    (vertexMem : vertex ∈ (finiteStrip (width + 1) height).vertices) :
    archTerminalTranslate walk vertex ∈
      (finiteStrip (width + 1) (archCutHeight width height)).vertices := by
  have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
  have endDirection := isLeftBoundaryEdge_direction endLeft
  have endTrueMem := isLeftBoundaryEdge_trueEndpoint_mem endLeft
  have endBounds := inFiniteStrip_coordinate_bounds (mem_finiteStrip_iff.mp endTrueMem)
  have falseHorizontal := leftBoundary_falseEndpoint_horizontal endLeft
  rw [mem_finiteStrip_iff]
  have vertexStrip := mem_finiteStrip_iff.mp vertexMem
  rcases endEdgeEq : walk.endEdge distinguishedStartEdge with ⟨endX, endY, direction⟩
  rw [endEdgeEq] at endDirection
  change direction = 0 at endDirection
  subst direction
  unfold archTerminalTranslate
  rw [endEdgeEq]
  rw [endEdgeEq] at endBounds falseHorizontal
  rcases vertex with ⟨vertexX, vertexY, vertexSide⟩
  cases vertexSide <;>
    norm_num [archTerminalTranslate, Submission.Helpers.translate, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, step, InFiniteStrip, InInfiniteStrip,
      horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate, boolInt,
      stripBoxRadius, archCutHeight, endEdgeEq, abs_le] at endBounds falseHorizontal vertexStrip ⊢ <;>
    omega

theorem archSuffixBridge_contained {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition (width + 1) height n walk) (cut : Fin (n + 1)) :
    WalkContainedIn (finiteStrip (width + 1) (archCutHeight width height))
      distinguishedStartEdge (archSuffixBridge walk cut) := by
  intro index
  rw [archSuffixBridge_vertex largeArch]
  exact archTerminalTranslate_mem largeArch (largeArch.1 ⟨cut.val + index.rev.val, by omega⟩)

theorem archSuffixBridge_right {width height n : ℕ} {walk : MidEdgeWalkData n}
    (largeArch : ArchCondition (width + 1) height n walk) {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    (archSuffixBridge walk cut).endEdge distinguishedStartEdge ∈
      rightBoundaryEdges (width + 1) (archCutHeight width height) := by
  rw [MidEdgeWalkData.endEdge, archSuffixBridge_endVertex largeArch]
  apply rightBoundaryEdge_of_horizontal_max
  · exact archTerminalTranslate_mem largeArch (largeArch.1 cut)
  · rw [archTerminalTranslate_preserves_horizontal largeArch]
    exact cutHorizontal

theorem archSuffixBridge_direction {n : ℕ} {walk : MidEdgeWalkData n}
    (cut : Fin (n + 1)) (index : Fin (n - cut.val)) :
    (archSuffixBridge walk cut).directions index =
      walk.directions ⟨cut.val + index.rev.val, by omega⟩ := by
  change reverseDirections
      (suffixDirections (splitCastDirections walk.directions cut)) index = _
  rw [reverseDirections_rev_apply]
  rfl

theorem archSuffixBridge_valid {width height n : ℕ} {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (largeArch : ArchCondition (width + 1) height n walk)
    {cut : Fin (n + 1)}
    (cutHorizontal : horizontalCoordinate
      (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions cut) =
        3 * (width + 1) + 3) :
    IsValidMidEdgeWalk distinguishedStartEdge (archSuffixBridge walk cut) := by
  have cut_lt := rightmost_cut_lt largeArch cutHorizontal
  have endLeft := (mem_leftBoundaryEdges.mp largeArch.2).2.1
  have originalEndDirection : walk.endDirection = 0 := by
    simpa [MidEdgeWalkData.endEdge] using isLeftBoundaryEdge_direction endLeft
  refine ⟨isSelfAvoiding_archSuffixBridge walkValid cut, ?_, ?_, ?_⟩
  · intro index index_zero
    rw [archSuffixBridge_direction]
    change walk.directions ⟨cut.val + index.rev.val, by omega⟩ ≠ (0 : Fin 3)
    let lastIndex : Fin n := ⟨n - 1, by omega⟩
    have originalLast := walkValid.2.2.1
      lastIndex (by dsimp [lastIndex]; omega)
    rw [originalEndDirection] at originalLast
    have sourceIndexEq : (⟨cut.val + index.rev.val, by omega⟩ : Fin n) =
        lastIndex := by
      apply Fin.ext
      simp [lastIndex, Fin.val_rev, index_zero]
      omega
    rw [sourceIndexEq]
    exact originalLast.symm
  · intro index index_last
    rw [archSuffixBridge_direction]
    have outgoingNe := outgoing_direction_ne_zero_at_rightmost largeArch.1 cut_lt
      cutHorizontal
    have sourceIndexEq : (⟨cut.val + index.rev.val, by omega⟩ : Fin n) =
        (⟨cut.val, cut_lt⟩ : Fin n) := by
      apply Fin.ext
      simp [Fin.val_rev, index_last]
    rw [sourceIndexEq]
    exact outgoingNe.symm
  · intro endEq
    have rightMem := archSuffixBridge_right largeArch cutHorizontal
    rw [endEq] at rightMem
    exact distinguishedStartEdge_not_mem_rightBoundaryEdges _ _ rightMem

theorem archBridge_directions_reconstruct {n : ℕ} (walk : MidEdgeWalkData n)
    (cut : Fin (n + 1)) :
    List.ofFn walk.directions =
      List.ofFn (archPrefixBridge walk cut).directions ++
        (List.ofFn (archSuffixBridge walk cut).directions).reverse := by
  have split := ofFn_eq_prefix_append_suffix
    (splitCastDirections walk.directions cut)
  change List.ofFn walk.directions =
    List.ofFn (prefixDirections (splitCastDirections walk.directions cut)) ++
      (List.ofFn (reverseDirections
        (suffixDirections (splitCastDirections walk.directions cut)))).reverse
  rw [ofFn_reverseDirections, List.reverse_reverse]
  rw [← split, splitCastDirections_eq]

def ArchBridgePair :=
  (Σ length : ℕ, MidEdgeWalkData length) × (Σ length : ℕ, MidEdgeWalkData length)

def ArchBridgePair.directionList (pair : ArchBridgePair) : List (Fin 3) :=
  List.ofFn pair.1.2.directions ++ (List.ofFn pair.2.2.directions).reverse

noncomputable def archBridgePair {n : ℕ} (walk : MidEdgeWalkData n)
    (cut : Fin (n + 1)) : ArchBridgePair :=
  (⟨cut.val, archPrefixBridge walk cut⟩,
    ⟨n - cut.val, archSuffixBridge walk cut⟩)

theorem archBridgePair_lengths {n : ℕ} (walk : MidEdgeWalkData n)
    (cut : Fin (n + 1)) :
    (archBridgePair walk cut).1.1 + (archBridgePair walk cut).2.1 = n := by
  dsimp [archBridgePair]
  omega

theorem archBridgePair_injective {n₁ n₂ : ℕ} {walk₁ : MidEdgeWalkData n₁}
    {walk₂ : MidEdgeWalkData n₂} {cut₁ : Fin (n₁ + 1)} {cut₂ : Fin (n₂ + 1)}
    (walk₁_start : walk₁.startAtTrueEndpoint = true)
    (walk₂_start : walk₂.startAtTrueEndpoint = true)
    (walk₁_end : walk₁.endDirection = 0)
    (walk₂_end : walk₂.endDirection = 0)
    (pairsEqual : archBridgePair walk₁ cut₁ = archBridgePair walk₂ cut₂) :
    n₁ = n₂ ∧ HEq walk₁ walk₂ := by
  have lengthEq : n₁ = n₂ := by
    rw [← archBridgePair_lengths walk₁ cut₁, ← archBridgePair_lengths walk₂ cut₂,
      pairsEqual]
  subst n₂
  have directionsEq : List.ofFn walk₁.directions = List.ofFn walk₂.directions := by
    rw [archBridge_directions_reconstruct walk₁ cut₁,
      archBridge_directions_reconstruct walk₂ cut₂]
    exact congrArg ArchBridgePair.directionList pairsEqual
  have directionsFunEq : walk₁.directions = walk₂.directions := by
    apply List.ofFn_injective
    exact directionsEq
  constructor
  · rfl
  · apply heq_of_eq
    cases walk₁ with
    | mk start₁ directions₁ end₁ =>
      cases walk₂ with
      | mk start₂ directions₂ end₂ =>
        simp only at walk₁_start walk₂_start walk₁_end walk₂_end directionsFunEq
        subst start₁
        subst start₂
        subst end₁
        subst end₂
        subst directions₂
        rfl

private theorem boundaryWalkPartition_eq_walk_sum (domain : FiniteDomain)
    (startEdge : HoneycombEdge) (targetEdges : Finset HoneycombEdge) (x : ℝ) :
    boundaryWalkPartition domain startEdge targetEdges x =
      ∑ n ∈ Finset.range domain.vertices.card,
        ∑ walk ∈ domainMidEdgeWalks domain startEdge n,
          if walk.endEdge startEdge ∈ targetEdges then x ^ (n + 1) else 0 := by
  unfold boundaryWalkPartition targetWalkPartition
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n nMem
  rw [show (∑ targetEdge ∈ targetEdges,
      (domainMidEdgeWalksTo domain startEdge targetEdge n).card * x ^ (n + 1)) =
      ∑ targetEdge ∈ targetEdges,
        ∑ walk ∈ domainMidEdgeWalks domain startEdge n,
          if walk.endEdge startEdge = targetEdge then x ^ (n + 1) else 0 by
    apply Finset.sum_congr rfl
    intro targetEdge targetMem
    simp only [domainMidEdgeWalksTo, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro walk walkMem
    split <;> simp_all]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro walk walkMem
  by_cases endpointMem : walk.endEdge startEdge ∈ targetEdges
  · rw [if_pos endpointMem]
    have sumSingle : (∑ edge ∈ targetEdges,
        if walk.endEdge startEdge = edge then x ^ (n + 1) else 0) = x ^ (n + 1) := by
      rw [Finset.sum_eq_single (walk.endEdge startEdge)]
      · simp
      · intro edge edgeMem edge_ne
        rw [if_neg edge_ne.symm]
      · intro endpointNotMem
        exact False.elim (endpointNotMem endpointMem)
    exact sumSingle
  · rw [if_neg endpointMem]
    apply Finset.sum_eq_zero
    intro edge edgeMem
    simp only [ite_eq_right_iff]
    intro endpointEq
    exact False.elim (endpointMem (endpointEq ▸ edgeMem))

def BridgeCondition (width height n : ℕ) (walk : MidEdgeWalkData n) : Prop :=
  WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk ∧
    walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height

noncomputable instance (width height n : ℕ) (walk : MidEdgeWalkData n) :
    Decidable (BridgeCondition width height n walk) := by
  unfold BridgeCondition
  infer_instance

def NewArchCondition (width height n : ℕ) (walk : MidEdgeWalkData n) : Prop :=
  ArchCondition (width + 1) height n walk ∧ ¬ArchCondition width height n walk

noncomputable instance (width height n : ℕ) (walk : MidEdgeWalkData n) :
    Decidable (NewArchCondition width height n walk) := by
  unfold NewArchCondition
  infer_instance

def AnyMidEdgeWalk := Σ length : ℕ, MidEdgeWalkData length

noncomputable def finiteBridgeWalks (width height : ℕ) : Finset AnyMidEdgeWalk :=
  (Finset.range (finiteStrip width height).vertices.card).sigma fun length ↦
    (midEdgeWalks distinguishedStartEdge length).filter
      (BridgeCondition width height length)

noncomputable def finiteNewArchWalks (width height : ℕ) : Finset AnyMidEdgeWalk :=
  (Finset.range (finiteStrip (width + 1) height).vertices.card).sigma fun length ↦
    (midEdgeWalks distinguishedStartEdge length).filter
      (NewArchCondition width height length)

private theorem bridge_inner_eq_global (width height n : ℕ) (x : ℝ) :
    (∑ walk ∈ domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n,
        if walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height then
          x ^ (n + 1) else 0) =
      ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
        if BridgeCondition width height n walk then x ^ (n + 1) else 0 := by
  unfold domainMidEdgeWalks BridgeCondition
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro walk walkMem
  simp only [distinguishedStartEdge_eq] at *
  by_cases contained : WalkContainedIn (finiteStrip width height)
      (⟨0, 0, 0⟩ : HoneycombEdge) walk <;>
    by_cases endpoint : walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge) ∈
      rightBoundaryEdges width height <;> simp [contained, endpoint]

theorem finiteBridgePartition_eq_bridgeWalks (width height : ℕ) (x : ℝ) :
    finiteBridgePartition width height x =
      ∑ entry ∈ finiteBridgeWalks width height, x ^ (entry.1 + 1) := by
  rw [finiteBridgePartition, boundaryWalkPartition_eq_walk_sum]
  simp_rw [bridge_inner_eq_global]
  unfold finiteBridgeWalks AnyMidEdgeWalk
  rw [show (∑ entry ∈
      (Finset.range (finiteStrip width height).vertices.card).sigma fun length ↦
        (midEdgeWalks distinguishedStartEdge length).filter
          (BridgeCondition width height length), x ^ (entry.1 + 1)) =
      ∑ length ∈ Finset.range (finiteStrip width height).vertices.card,
        ∑ walk ∈ (midEdgeWalks distinguishedStartEdge length).filter
          (BridgeCondition width height length), x ^ (length + 1) by
    symm
    exact Finset.sum_sigma' _ _ _]
  apply Finset.sum_congr rfl
  intro length lengthMem
  rw [Finset.sum_filter]

private theorem arch_inner_eq_global (width height n : ℕ) (x : ℝ) :
    (∑ walk ∈ domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n,
        if walk.endEdge distinguishedStartEdge ∈ leftBoundaryEdges width height then
          x ^ (n + 1) else 0) =
      ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
        if ArchCondition width height n walk then x ^ (n + 1) else 0 := by
  unfold domainMidEdgeWalks ArchCondition
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro walk walkMem
  simp only [distinguishedStartEdge_eq] at *
  by_cases contained : WalkContainedIn (finiteStrip width height)
      (⟨0, 0, 0⟩ : HoneycombEdge) walk <;>
    by_cases endpoint : walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge) ∈
      leftBoundaryEdges width height <;> simp [contained, endpoint]

private theorem finiteArchPartition_eq_common_sum {width maxWidth height : ℕ}
    (width_le : width ≤ maxWidth) (x : ℝ) :
    finiteArchPartition width height x =
      ∑ n ∈ Finset.range (finiteStrip maxWidth height).vertices.card,
        ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
          if ArchCondition width height n walk then x ^ (n + 1) else 0 := by
  rw [finiteArchPartition, boundaryWalkPartition_eq_walk_sum]
  simp_rw [arch_inner_eq_global]
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Finset.card_le_card (finiteStrip_vertices_mono width_le le_rfl)
  · intro n nMax nNotSmall
    apply Finset.sum_eq_zero
    intro walk walkMem
    rw [if_neg]
    intro arch
    have walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk := by
      simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
        using walkMem
    have lengthBound := walk_vertex_count_le_domain_card walkValid arch.1
    exact nNotSmall (Finset.mem_range.mpr (Nat.lt_of_succ_le lengthBound))

theorem finiteArch_increment_eq_newArchWalks (width height : ℕ) (x : ℝ) :
    finiteArchPartition (width + 1) height x - finiteArchPartition width height x =
      ∑ entry ∈ finiteNewArchWalks width height, x ^ (entry.1 + 1) := by
  rw [finiteArchPartition_eq_common_sum (width_le := le_rfl),
    finiteArchPartition_eq_common_sum (width_le := Nat.le_add_right width 1)]
  rw [← Finset.sum_sub_distrib]
  unfold finiteNewArchWalks AnyMidEdgeWalk
  rw [show (∑ entry ∈
      (Finset.range (finiteStrip (width + 1) height).vertices.card).sigma fun length ↦
        (midEdgeWalks distinguishedStartEdge length).filter
          (NewArchCondition width height length), x ^ (entry.1 + 1)) =
      ∑ length ∈ Finset.range (finiteStrip (width + 1) height).vertices.card,
        ∑ walk ∈ (midEdgeWalks distinguishedStartEdge length).filter
          (NewArchCondition width height length), x ^ (length + 1) by
    symm
    exact Finset.sum_sigma' _ _ _]
  apply Finset.sum_congr rfl
  intro length lengthMem
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro walk walkMem
  have smallToLarge : ArchCondition width height length walk →
      ArchCondition (width + 1) height length walk :=
    fun condition ↦ condition.mono_width (by omega)
  by_cases large : ArchCondition (width + 1) height length walk
  · by_cases small : ArchCondition width height length walk <;>
      simp [NewArchCondition, large, small]
  · by_cases small : ArchCondition width height length walk
    · exact (large (smallToLarge small)).elim
    · simp [NewArchCondition, large, small]

private theorem finiteNewArchWalks_condition {width height : ℕ}
    {entry : AnyMidEdgeWalk} (entryMem : entry ∈ finiteNewArchWalks width height) :
    IsValidMidEdgeWalk distinguishedStartEdge entry.2 ∧
      NewArchCondition width height entry.1 entry.2 := by
  rcases entry with ⟨length, walk⟩
  change (⟨length, walk⟩ : (Σ length, MidEdgeWalkData length)) ∈
    (Finset.range (finiteStrip (width + 1) height).vertices.card).sigma
      (fun length ↦ (midEdgeWalks distinguishedStartEdge length).filter
        (NewArchCondition width height length)) at entryMem
  rw [Finset.mem_sigma, Finset.mem_filter] at entryMem
  exact ⟨by
    simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      using entryMem.2.1, entryMem.2.2⟩

noncomputable def newArchCut (width _height : ℕ) (entry : AnyMidEdgeWalk) :
    Fin (entry.1 + 1) := by
  classical
  exact if cuts : ∃ cut : Fin (entry.1 + 1),
      horizontalCoordinate
          (vertexAtFrom (entry.2.startVertex distinguishedStartEdge)
            entry.2.directions cut) =
        3 * (width + 1) + 3 then
    Classical.choose cuts
  else 0

theorem newArchCut_horizontal {width height : ℕ} {entry : AnyMidEdgeWalk}
    (entryMem : entry ∈ finiteNewArchWalks width height) :
    horizontalCoordinate
        (vertexAtFrom (entry.2.startVertex distinguishedStartEdge)
          entry.2.directions (newArchCut width height entry)) =
      3 * (width + 1) + 3 := by
  have condition := finiteNewArchWalks_condition entryMem
  have cuts := exists_rightBoundary_cut condition.1 condition.2.1 condition.2.2
  rw [newArchCut, dif_pos cuts]
  exact Classical.choose_spec cuts

noncomputable def finiteArchCutMap (width height : ℕ) (entry : AnyMidEdgeWalk) :
    AnyMidEdgeWalk × AnyMidEdgeWalk :=
  archBridgePair entry.2 (newArchCut width height entry)

private theorem finiteBridgeWalks_mem {width height n : ℕ}
    {walk : MidEdgeWalkData n}
    (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (walkRight : walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height) :
    (⟨n, walk⟩ : AnyMidEdgeWalk) ∈ finiteBridgeWalks width height := by
  change (⟨n, walk⟩ : (Σ length, MidEdgeWalkData length)) ∈
    (Finset.range (finiteStrip width height).vertices.card).sigma
      (fun length ↦ (midEdgeWalks distinguishedStartEdge length).filter
        (BridgeCondition width height length))
  rw [Finset.mem_sigma, Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr
      (Nat.lt_of_succ_le (walk_vertex_count_le_domain_card walkValid walkContained)),
    by
      simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
        using walkValid,
    ⟨walkContained, walkRight⟩⟩

theorem finiteArchCutMap_mem {width height : ℕ} {entry : AnyMidEdgeWalk}
    (entryMem : entry ∈ finiteNewArchWalks width height) :
    finiteArchCutMap width height entry ∈
      finiteBridgeWalks (width + 1) (archCutHeight width height) ×ˢ
        finiteBridgeWalks (width + 1) (archCutHeight width height) := by
  rcases entry with ⟨n, walk⟩
  have condition := finiteNewArchWalks_condition entryMem
  have walkValid := condition.1
  have largeArch := condition.2.1
  have cutHorizontal := newArchCut_horizontal entryMem
  have walkStartsTrue := contained_distinguishedStart_walk_starts_true largeArch.1
  rw [Finset.mem_product]
  dsimp only [finiteArchCutMap, archBridgePair]
  constructor
  · apply finiteBridgeWalks_mem
    · exact archPrefixBridge_valid (width := width) (height := height)
        walkValid largeArch cutHorizontal
    · exact archPrefixBridge_contained (width := width) (height := height)
        walkStartsTrue largeArch.1 _
    · rw [MidEdgeWalkData.endEdge, archPrefixBridge_endVertex walkStartsTrue]
      apply rightBoundaryEdge_of_horizontal_max
      · exact (walkContained_finiteStrip_mono le_rfl
          (height_le_archCutHeight width height) largeArch.1)
          (newArchCut width height ⟨n, walk⟩)
      · exact cutHorizontal
  · apply finiteBridgeWalks_mem
    · exact archSuffixBridge_valid (width := width) (height := height)
        walkValid largeArch cutHorizontal
    · exact archSuffixBridge_contained (width := width) (height := height) largeArch _
    · exact archSuffixBridge_right (width := width) (height := height)
        largeArch cutHorizontal

theorem finiteArchCutMap_injective (width height : ℕ) :
    Set.InjOn (finiteArchCutMap width height)
      (finiteNewArchWalks width height : Set AnyMidEdgeWalk) := by
  intro entry₁ entry₁Mem entry₂ entry₂Mem mapsEqual
  have condition₁ := finiteNewArchWalks_condition entry₁Mem
  have condition₂ := finiteNewArchWalks_condition entry₂Mem
  have start₁ := contained_distinguishedStart_walk_starts_true condition₁.2.1.1
  have start₂ := contained_distinguishedStart_walk_starts_true condition₂.2.1.1
  have end₁ : entry₁.2.endDirection = 0 := by
    have edgeLeft := (mem_leftBoundaryEdges.mp condition₁.2.1.2).2.1
    simpa [MidEdgeWalkData.endEdge] using isLeftBoundaryEdge_direction edgeLeft
  have end₂ : entry₂.2.endDirection = 0 := by
    have edgeLeft := (mem_leftBoundaryEdges.mp condition₂.2.1.2).2.1
    simpa [MidEdgeWalkData.endEdge] using isLeftBoundaryEdge_direction edgeLeft
  have pairInjective := archBridgePair_injective start₁ start₂ end₁ end₂ mapsEqual
  cases entry₁ with
  | mk length₁ walk₁ =>
      cases entry₂ with
      | mk length₂ walk₂ =>
          dsimp only at pairInjective
          rcases pairInjective with ⟨lengthEq, walksEq⟩
          subst length₂
          exact Sigma.eq rfl (eq_of_heq walksEq)

private theorem finiteArchCutMap_weight (width height : ℕ)
    (entry : AnyMidEdgeWalk) (x : ℝ) :
    x * x ^ (entry.1 + 1) =
      x ^ ((finiteArchCutMap width height entry).1.1 + 1) *
        x ^ ((finiteArchCutMap width height entry).2.1 + 1) := by
  rw [← pow_add]
  rw [← pow_succ']
  congr 1
  have lengths := archBridgePair_lengths entry.2 (newArchCut width height entry)
  change (finiteArchCutMap width height entry).1.1 +
      (finiteArchCutMap width height entry).2.1 = entry.1 at lengths
  omega

theorem finiteArch_increment_le_bridge_square (width height : ℕ) {x : ℝ}
    (x_pos : 0 < x) :
    finiteArchPartition (width + 1) height x - finiteArchPartition width height x ≤
      x⁻¹ * (finiteBridgePartition (width + 1) (archCutHeight width height) x) ^ 2 := by
  classical
  rw [finiteArch_increment_eq_newArchWalks,
    finiteBridgePartition_eq_bridgeWalks]
  let source := finiteNewArchWalks width height
  let bridges := finiteBridgeWalks (width + 1) (archCutHeight width height)
  let cutMap := finiteArchCutMap width height
  let bridgeWeight : AnyMidEdgeWalk × AnyMidEdgeWalk → ℝ := fun pair ↦
    x ^ (pair.1.1 + 1) * x ^ (pair.2.1 + 1)
  have mapInjective : Set.InjOn cutMap (source : Set AnyMidEdgeWalk) :=
    finiteArchCutMap_injective width height
  have imageSubset : Finset.image cutMap source ⊆ bridges ×ˢ bridges := by
    intro pair pairMem
    rw [Finset.mem_image] at pairMem
    rcases pairMem with ⟨entry, entryMem, rfl⟩
    exact finiteArchCutMap_mem entryMem
  have imageSumLe : (∑ pair ∈ Finset.image cutMap source, bridgeWeight pair) ≤
      ∑ pair ∈ bridges ×ˢ bridges, bridgeWeight pair := by
    apply Finset.sum_le_sum_of_subset_of_nonneg imageSubset
    intro pair pairMem pairNotMem
    exact mul_nonneg (pow_nonneg x_pos.le _) (pow_nonneg x_pos.le _)
  have mappedSum : (∑ pair ∈ Finset.image cutMap source, bridgeWeight pair) =
      x * ∑ entry ∈ source, x ^ (entry.1 + 1) := by
    rw [Finset.sum_image mapInjective]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro entry entryMem
    exact (finiteArchCutMap_weight width height entry x).symm
  have productSum : (∑ pair ∈ bridges ×ˢ bridges, bridgeWeight pair) =
      (∑ entry ∈ bridges, x ^ (entry.1 + 1)) ^ 2 := by
    rw [Finset.sum_product, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro entry entryMem
    rw [Finset.mul_sum]
  have scaledBound : x * ∑ entry ∈ source, x ^ (entry.1 + 1) ≤
      (∑ entry ∈ bridges, x ^ (entry.1 + 1)) ^ 2 := by
    rw [← mappedSum, ← productSum]
    exact imageSumLe
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ x_pos).2
  simpa [source, bridges, mul_comm] using scaledBound

private theorem finiteBridge_critical_le_infinite (width height : ℕ) :
    finiteBridgePartition width height criticalFugacity ≤
      infiniteBridgePartition width criticalFugacity := by
  apply ge_of_tendsto (tendsto_finiteBridge_critical_unconditional width)
  rw [eventually_atTop]
  refine ⟨height, fun larger height_le ↦ ?_⟩
  exact finiteBridgePartition_mono_height width criticalFugacity_pos.le (by omega)

theorem finiteArch_increment_le_infiniteBridge (width height : ℕ) :
    finiteArchPartition (width + 1) height criticalFugacity -
        finiteArchPartition width height criticalFugacity ≤
      criticalFugacity⁻¹ *
        (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2 := by
  calc
    finiteArchPartition (width + 1) height criticalFugacity -
          finiteArchPartition width height criticalFugacity ≤
        criticalFugacity⁻¹ *
          (finiteBridgePartition (width + 1) (archCutHeight width height)
            criticalFugacity) ^ 2 :=
      finiteArch_increment_le_bridge_square width height criticalFugacity_pos
    _ ≤ criticalFugacity⁻¹ *
          (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · exact (sq_le_sq₀ (finiteBridgePartition_nonneg criticalFugacity_pos.le)
          (infiniteBridgePartition_nonneg_unconditional (width + 1))).2
          (finiteBridge_critical_le_infinite _ _)
      · exact inv_nonneg.mpr criticalFugacity_pos.le

theorem infiniteArch_increment_le_bridge_square (width : ℕ) :
    infiniteArchPartition (width + 1) criticalFugacity -
        infiniteArchPartition width criticalFugacity ≤
      criticalFugacity⁻¹ *
        (infiniteBridgePartition (width + 1) criticalFugacity) ^ 2 := by
  apply le_of_tendsto
    ((tendsto_finiteArch_critical_unconditional (width + 1)).sub
      (tendsto_finiteArch_critical_unconditional width))
  filter_upwards [] with height
  exact finiteArch_increment_le_infiniteBridge width (height + 1)


end Submission.ArchCut
