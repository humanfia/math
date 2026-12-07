import Submission.ArchCut

open LeanEval.Combinatorics.HoneycombConnectiveConstant
open Filter Topology

namespace Submission.CriticalDivergence

set_option maxRecDepth 4096

open Submission.Helpers Submission.MidEdge Submission.Observable Submission.Strip
  Submission.StripLimits Submission.WalkOperations Submission.BoundaryWinding
  Submission.LocalPartition

theorem boundaryWalkPartition_eq_walk_sum (domain : FiniteDomain)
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

theorem rightBoundaryEdge_width_unique {width₁ width₂ height₁ height₂ : ℕ}
    {edge : HoneycombEdge} (right₁ : IsRightBoundaryEdge width₁ height₁ edge)
    (right₂ : IsRightBoundaryEdge width₂ height₂ edge) :
    width₁ = width₂ := by
  have directionEq := isRightBoundaryEdge_direction right₁
  have falseMem₁ := isRightBoundaryEdge_falseEndpoint_mem right₁
  have falseMem₂ := isRightBoundaryEdge_falseEndpoint_mem right₂
  have stripMem₁ := mem_finiteStrip_iff.mp falseMem₁
  have stripMem₂ := mem_finiteStrip_iff.mp falseMem₂
  rcases right₁.2 with falseOutside₁ | trueOutside₁
  · have impossible : False := by
      exact (not_lt_of_ge stripMem₁.1.2) falseOutside₁
    contradiction
  · rcases right₂.2 with falseOutside₂ | trueOutside₂
    · have impossible : False := by
        exact (not_lt_of_ge stripMem₂.1.2) falseOutside₂
      contradiction
    · rcases edge with ⟨x, y, direction⟩
      change direction = 0 at directionEq
      subst direction
      norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
        InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
        lowerSlantCoordinate, boolInt] at stripMem₁ stripMem₂ trueOutside₁ trueOutside₂
      omega

theorem topBoundaryEdge_height_unique {width₁ width₂ height₁ height₂ : ℕ}
    {edge : HoneycombEdge} (top₁ : IsTopBoundaryEdge width₁ height₁ edge)
    (top₂ : IsTopBoundaryEdge width₂ height₂ edge) :
    height₁ = height₂ := by
  have directionEq := isTopBoundaryEdge_direction top₁
  have falseMem₁ := isTopBoundaryEdge_falseEndpoint_mem top₁
  have falseMem₂ := isTopBoundaryEdge_falseEndpoint_mem top₂
  have stripMem₁ := mem_finiteStrip_iff.mp falseMem₁
  have stripMem₂ := mem_finiteStrip_iff.mp falseMem₂
  rcases top₁.2 with falseOutside₁ | trueOutside₁
  · exact False.elim ((not_lt_of_ge stripMem₁.2.1) falseOutside₁)
  · rcases top₂.2 with falseOutside₂ | trueOutside₂
    · exact False.elim ((not_lt_of_ge stripMem₂.2.1) falseOutside₂)
    · rcases edge with ⟨x, y, direction⟩
      change direction = 1 at directionEq
      subst direction
      norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
        InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
        lowerSlantCoordinate, boolInt] at stripMem₁ stripMem₂ trueOutside₁ trueOutside₂
      omega

theorem bottomBoundaryEdge_height_unique {width₁ width₂ height₁ height₂ : ℕ}
    {edge : HoneycombEdge} (bottom₁ : IsBottomBoundaryEdge width₁ height₁ edge)
    (bottom₂ : IsBottomBoundaryEdge width₂ height₂ edge) :
    height₁ = height₂ := by
  have directionEq := isBottomBoundaryEdge_direction bottom₁
  have falseMem₁ := isBottomBoundaryEdge_falseEndpoint_mem bottom₁
  have falseMem₂ := isBottomBoundaryEdge_falseEndpoint_mem bottom₂
  have stripMem₁ := mem_finiteStrip_iff.mp falseMem₁
  have stripMem₂ := mem_finiteStrip_iff.mp falseMem₂
  rcases bottom₁.2 with falseOutside₁ | trueOutside₁
  · exact False.elim ((not_lt_of_ge stripMem₁.2.2) falseOutside₁)
  · rcases bottom₂.2 with falseOutside₂ | trueOutside₂
    · exact False.elim ((not_lt_of_ge stripMem₂.2.2) falseOutside₂)
    · rcases edge with ⟨x, y, direction⟩
      change direction = 2 at directionEq
      subst direction
      norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
        InFiniteStrip, InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate,
        lowerSlantCoordinate, boolInt] at stripMem₁ stripMem₂ trueOutside₁ trueOutside₂
      omega

private theorem upperSlantCoordinate_step_le (vertex : HoneycombVertex)
    (direction : Fin 3) :
    upperSlantCoordinate (step vertex direction) ≤ upperSlantCoordinate vertex + 4 := by
  rw [upperSlantCoordinate_step]
  split <;> split <;> omega

private theorem lowerSlantCoordinate_step_le (vertex : HoneycombVertex)
    (direction : Fin 3) :
    lowerSlantCoordinate (step vertex direction) ≤ lowerSlantCoordinate vertex + 4 := by
  rw [lowerSlantCoordinate_step]
  split <;> split <;> omega

private theorem vertexAtFrom_upperSlant_le {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    upperSlantCoordinate (vertexAtFrom start directions index) ≤
      upperSlantCoordinate start + 4 * index.1 := by
  induction index using Fin.induction with
  | zero => simp [vertexAtFrom]
  | succ index ih =>
      rw [vertexAtFrom_succ]
      have stepBound := upperSlantCoordinate_step_le
        (vertexAtFrom start directions index.castSucc) (directions index)
      calc
        upperSlantCoordinate
            (step (vertexAtFrom start directions index.castSucc) (directions index)) ≤
            upperSlantCoordinate (vertexAtFrom start directions index.castSucc) + 4 :=
          stepBound
        _ ≤ upperSlantCoordinate start + 4 * index.1 + 4 := by
          have shifted := add_le_add_right ih 4
          norm_num [Fin.val_castSucc] at shifted ⊢
          omega
        _ = upperSlantCoordinate start + 4 * index.succ.1 := by
          simp only [Fin.val_succ]
          push_cast
          ring

private theorem vertexAtFrom_lowerSlant_le {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    lowerSlantCoordinate (vertexAtFrom start directions index) ≤
      lowerSlantCoordinate start + 4 * index.1 := by
  induction index using Fin.induction with
  | zero => simp [vertexAtFrom]
  | succ index ih =>
      rw [vertexAtFrom_succ]
      have stepBound := lowerSlantCoordinate_step_le
        (vertexAtFrom start directions index.castSucc) (directions index)
      calc
        lowerSlantCoordinate
            (step (vertexAtFrom start directions index.castSucc) (directions index)) ≤
            lowerSlantCoordinate (vertexAtFrom start directions index.castSucc) + 4 :=
          stepBound
        _ ≤ lowerSlantCoordinate start + 4 * index.1 + 4 := by
          have shifted := add_le_add_right ih 4
          norm_num [Fin.val_castSucc] at shifted ⊢
          omega
        _ = lowerSlantCoordinate start + 4 * index.succ.1 := by
          simp only [Fin.val_succ]
          push_cast
          ring

private theorem distinguishedStart_start_upper_le (atTrueEndpoint : Bool) :
    upperSlantCoordinate (distinguishedStartEdge.endpoint atTrueEndpoint) ≤ 1 := by
  cases atTrueEndpoint <;>
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      upperSlantCoordinate, boolInt]

private theorem distinguishedStart_start_lower_le (atTrueEndpoint : Bool) :
    lowerSlantCoordinate (distinguishedStartEdge.endpoint atTrueEndpoint) ≤ 1 := by
  cases atTrueEndpoint <;>
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      lowerSlantCoordinate, boolInt]

theorem topBoundaryWalk_height_le_length {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (_walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (edgeTop : IsTopBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    height ≤ n + 1 := by
  have endSide := endVertex_side_of_topBoundary walkContained edgeTop
  have endEq := walk_endVertex_eq_endEdge_endpoint distinguishedStartEdge walk
  rw [endSide] at endEq
  simp only [HoneycombEdge.endpoint, Bool.false_eq_true, ↓reduceIte] at endEq
  have falseMem := isTopBoundaryEdge_falseEndpoint_mem edgeTop
  have falseUpper := (mem_finiteStrip_iff.mp falseMem).2.1
  have trueOutside : 6 * (height : ℤ) + 1 <
      upperSlantCoordinate (walk.endEdge distinguishedStartEdge).trueEndpoint := by
    rcases edgeTop.2 with falseOutside | trueOutside
    · exact False.elim ((not_lt_of_ge falseUpper) falseOutside)
    · exact trueOutside
  have directionEq := isTopBoundaryEdge_direction edgeTop
  have endpointStep : (walk.endEdge distinguishedStartEdge).trueEndpoint =
      step (walk.endEdge distinguishedStartEdge).falseEndpoint 1 := by
    rw [HoneycombEdge.trueEndpoint, directionEq]
  have endUpper : upperSlantCoordinate (walk.endVertex distinguishedStartEdge) ≤
      upperSlantCoordinate (walk.startVertex distinguishedStartEdge) + 4 * n := by
    rw [endVertex_eq_vertexAtFrom_last]
    simpa using vertexAtFrom_upperSlant_le (walk.startVertex distinguishedStartEdge)
      walk.directions (Fin.last n)
  have startUpper := distinguishedStart_start_upper_le walk.startAtTrueEndpoint
  change upperSlantCoordinate (walk.startVertex distinguishedStartEdge) ≤ 1 at startUpper
  rw [endpointStep, upperSlantCoordinate_step, ← endEq, endSide] at trueOutside
  norm_num at trueOutside
  change 6 * (height : ℤ) + 1 <
    upperSlantCoordinate (walk.endVertex distinguishedStartEdge) + 4 at trueOutside
  omega

theorem bottomBoundaryWalk_height_le_length {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (_walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height)
      distinguishedStartEdge walk)
    (edgeBottom : IsBottomBoundaryEdge width height
      (walk.endEdge distinguishedStartEdge)) :
    height ≤ n + 1 := by
  have endSide := endVertex_side_of_bottomBoundary walkContained edgeBottom
  have endEq := walk_endVertex_eq_endEdge_endpoint distinguishedStartEdge walk
  rw [endSide] at endEq
  simp only [HoneycombEdge.endpoint, Bool.false_eq_true, ↓reduceIte] at endEq
  have falseMem := isBottomBoundaryEdge_falseEndpoint_mem edgeBottom
  have falseLower := (mem_finiteStrip_iff.mp falseMem).2.2
  have trueOutside : 6 * (height : ℤ) + 1 <
      lowerSlantCoordinate (walk.endEdge distinguishedStartEdge).trueEndpoint := by
    rcases edgeBottom.2 with falseOutside | trueOutside
    · exact False.elim ((not_lt_of_ge falseLower) falseOutside)
    · exact trueOutside
  have directionEq := isBottomBoundaryEdge_direction edgeBottom
  have endpointStep : (walk.endEdge distinguishedStartEdge).trueEndpoint =
      step (walk.endEdge distinguishedStartEdge).falseEndpoint 2 := by
    rw [HoneycombEdge.trueEndpoint, directionEq]
  have endLower : lowerSlantCoordinate (walk.endVertex distinguishedStartEdge) ≤
      lowerSlantCoordinate (walk.startVertex distinguishedStartEdge) + 4 * n := by
    rw [endVertex_eq_vertexAtFrom_last]
    simpa using vertexAtFrom_lowerSlant_le (walk.startVertex distinguishedStartEdge)
      walk.directions (Fin.last n)
  have startLower := distinguishedStart_start_lower_le walk.startAtTrueEndpoint
  change lowerSlantCoordinate (walk.startVertex distinguishedStartEdge) ≤ 1 at startLower
  rw [endpointStep, lowerSlantCoordinate_step, ← endEq, endSide] at trueOutside
  norm_num at trueOutside
  change 6 * (height : ℤ) + 1 <
    lowerSlantCoordinate (walk.endVertex distinguishedStartEdge) + 4 at trueOutside
  omega

private theorem exitWalk_height_le_length {n width height : ℕ}
    {walk : MidEdgeWalkData n}
    (walkMem : walk ∈ domainMidEdgeWalks (finiteStrip width height)
      distinguishedStartEdge n)
    (exitMem : walk.endEdge distinguishedStartEdge ∈
      topBoundaryEdges width height ∪ bottomBoundaryEdges width height) :
    height ≤ n + 1 := by
  rw [domainMidEdgeWalks] at walkMem
  rcases Finset.mem_filter.mp walkMem with ⟨validMem, contained⟩
  have walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk := by
    simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      using validMem
  rw [Finset.mem_union] at exitMem
  rcases exitMem with topMem | bottomMem
  · exact topBoundaryWalk_height_le_length walkValid contained
      (mem_topBoundaryEdges.mp topMem).2.1
  · exact bottomBoundaryWalk_height_le_length walkValid contained
      (mem_bottomBoundaryEdges.mp bottomMem).2.1

theorem finiteExitPartition_le_filtered_midEdgeSum (width height : ℕ) :
    finiteExitPartition width height criticalFugacity ≤
      ∑ n ∈ Finset.range (finiteStrip width height).vertices.card,
        if height ≤ n + 1 then
          midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n else 0 := by
  rw [finiteExitPartition, boundaryWalkPartition_eq_walk_sum]
  apply Finset.sum_le_sum
  intro n nMem
  by_cases lengthLarge : height ≤ n + 1
  · rw [if_pos lengthLarge]
    calc
      (∑ walk ∈ domainMidEdgeWalks (finiteStrip width height)
          distinguishedStartEdge n,
          if walk.endEdge distinguishedStartEdge ∈
              topBoundaryEdges width height ∪ bottomBoundaryEdges width height then
            criticalFugacity ^ (n + 1) else 0) ≤
          ∑ _walk ∈ domainMidEdgeWalks (finiteStrip width height)
            distinguishedStartEdge n, criticalFugacity ^ (n + 1) := by
        apply Finset.sum_le_sum
        intro walk walkMem
        split
        · exact le_rfl
        · exact pow_nonneg criticalFugacity_pos.le _
      _ ≤ ∑ _walk ∈ midEdgeWalks distinguishedStartEdge n,
          criticalFugacity ^ (n + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro walk walkMem walkNotMem
          exact pow_nonneg criticalFugacity_pos.le _
      _ = midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n := by
        simp [midEdgeSeriesTerm, midEdgeWalkCount]
  · rw [if_neg lengthLarge]
    apply Finset.sum_nonpos
    intro walk walkMem
    have notExit : walk.endEdge distinguishedStartEdge ∉
        topBoundaryEdges width height ∪ bottomBoundaryEdges width height := by
      intro exitMem
      exact lengthLarge (exitWalk_height_le_length walkMem exitMem)
    rw [if_neg notExit]

private theorem filtered_sum_le_shifted_tsum {f : ℕ → ℝ}
    (f_nonneg : ∀ n, 0 ≤ f n) (f_summable : Summable f) (height bound : ℕ) :
    (∑ n ∈ Finset.range bound, if height ≤ n + 1 then f n else 0) ≤
      ∑' k : ℕ, f (k + (height - 1)) := by
  let base := height - 1
  let indices := (Finset.range bound).filter fun n ↦ height ≤ n + 1
  have sumEq :
      (∑ n ∈ Finset.range bound, if height ≤ n + 1 then f n else 0) =
        ∑ n ∈ indices, f n := by
    rw [Finset.sum_filter]
  rw [sumEq]
  let shiftedIndices := indices.image fun n ↦ n - base
  have reindex : (∑ n ∈ indices, f n) =
      ∑ k ∈ shiftedIndices, f (k + base) := by
    apply Finset.sum_bij (fun n _ ↦ n - base)
    · intro n nMem
      exact Finset.mem_image.mpr ⟨n, nMem, rfl⟩
    · intro first firstMem second secondMem equalSub
      have firstLarge : base ≤ first := by
        dsimp [indices] at firstMem
        rw [Finset.mem_filter] at firstMem
        dsimp [base]
        omega
      have secondLarge : base ≤ second := by
        dsimp [indices] at secondMem
        rw [Finset.mem_filter] at secondMem
        dsimp [base]
        omega
      omega
    · intro k kMem
      rw [Finset.mem_image] at kMem
      rcases kMem with ⟨n, nMem, rfl⟩
      exact ⟨n, nMem, rfl⟩
    · intro n nMem
      have nLarge : base ≤ n := by
        dsimp [indices] at nMem
        rw [Finset.mem_filter] at nMem
        dsimp [base]
        omega
      congr 1
      omega
  rw [reindex]
  have shiftedSummable : Summable (fun k ↦ f (k + base)) :=
    (summable_nat_add_iff base).mpr f_summable
  exact shiftedSummable.sum_le_tsum shiftedIndices (fun k kMem ↦ f_nonneg (k + base))

theorem finiteExitPartition_le_shifted_tsum
    (seriesSummable : Summable
      (midEdgeSeriesTerm distinguishedStartEdge criticalFugacity))
    (width height : ℕ) :
    finiteExitPartition width height criticalFugacity ≤
      ∑' k : ℕ,
        midEdgeSeriesTerm distinguishedStartEdge criticalFugacity (k + (height - 1)) := by
  exact (finiteExitPartition_le_filtered_midEdgeSum width height).trans
    (filtered_sum_le_shifted_tsum
      (midEdgeSeriesTerm_nonneg criticalFugacity_pos.le distinguishedStartEdge)
      seriesSummable height (finiteStrip width height).vertices.card)

private theorem tendsto_shifted_tsum_zero {f : ℕ → ℝ} (f_summable : Summable f) :
    Tendsto (fun base : ℕ ↦ ∑' k : ℕ, f (k + base)) atTop (nhds 0) := by
  have partialLimit := f_summable.hasSum.tendsto_sum_nat
  have differenceLimit : Tendsto
      (fun base : ℕ ↦ (∑' n : ℕ, f n) - ∑ i ∈ Finset.range base, f i)
      atTop (nhds 0) := by
    convert tendsto_const_nhds.sub partialLimit using 1
    ring
  apply differenceLimit.congr'
  filter_upwards [] with base
  have decomposition := f_summable.sum_add_tsum_nat_add base
  linarith

theorem infiniteExitPartition_eq_zero_of_summable
    (seriesSummable : Summable
      (midEdgeSeriesTerm distinguishedStartEdge criticalFugacity))
    (width : ℕ) :
    infiniteExitPartition width = 0 := by
  have exitLimit := tendsto_finiteExit_critical_unconditional width
  have shiftedLimit :
      Tendsto (fun height : ℕ ↦ ∑' k : ℕ,
        midEdgeSeriesTerm distinguishedStartEdge criticalFugacity
          (k + ((height + 1) - 1))) atTop (nhds 0) := by
    simpa using tendsto_shifted_tsum_zero seriesSummable
  have finiteExitLimit :
      Tendsto (fun height : ℕ ↦
        finiteExitPartition width (height + 1) criticalFugacity) atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [] with height
      exact finiteExitPartition_nonneg criticalFugacity_pos.le
    · filter_upwards [] with height
      exact finiteExitPartition_le_shifted_tsum seriesSummable width (height + 1)
    · exact shiftedLimit
  exact tendsto_nhds_unique exitLimit finiteExitLimit

private def BridgeCondition (width height n : ℕ) (walk : MidEdgeWalkData n) : Prop :=
  WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk ∧
    walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height

private noncomputable instance (width height n : ℕ) (walk : MidEdgeWalkData n) :
    Decidable (BridgeCondition width height n walk) := by
  unfold BridgeCondition
  infer_instance

private theorem bridge_inner_eq_global (width height n : ℕ) :
    (∑ walk ∈ domainMidEdgeWalks (finiteStrip width height) distinguishedStartEdge n,
        if walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height then
          criticalFugacity ^ (n + 1) else 0) =
      ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
        if BridgeCondition width height n walk then criticalFugacity ^ (n + 1) else 0 := by
  unfold domainMidEdgeWalks BridgeCondition
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro walk walkMem
  simp only [distinguishedStartEdge_eq] at *
  by_cases contained : WalkContainedIn (finiteStrip width height)
      (⟨0, 0, 0⟩ : HoneycombEdge) walk <;>
    by_cases endpoint : walk.endEdge (⟨0, 0, 0⟩ : HoneycombEdge) ∈
      rightBoundaryEdges width height <;> simp [contained, endpoint]

private theorem finiteBridgePartition_eq_common_sum {width maxWidth height : ℕ}
    (width_le : width ≤ maxWidth) :
    finiteBridgePartition width height criticalFugacity =
      ∑ n ∈ Finset.range (finiteStrip maxWidth height).vertices.card,
        ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
          if BridgeCondition width height n walk then
            criticalFugacity ^ (n + 1) else 0 := by
  rw [finiteBridgePartition, boundaryWalkPartition_eq_walk_sum]
  simp_rw [bridge_inner_eq_global]
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Finset.card_le_card (finiteStrip_vertices_mono width_le le_rfl)
  · intro n nMax nNotSmall
    apply Finset.sum_eq_zero
    intro walk walkMem
    rw [if_neg]
    intro bridge
    have walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk := by
      simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
        using walkMem
    have lengthBound := walk_vertex_count_le_domain_card walkValid bridge.1
    exact nNotSmall (Finset.mem_range.mpr (Nat.lt_of_succ_le lengthBound))

private theorem bridge_width_sum_le_midEdgeTerm (height widthBound n : ℕ) :
    (∑ width ∈ Finset.range widthBound,
      ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
        if BridgeCondition width height n walk then criticalFugacity ^ (n + 1) else 0) ≤
      midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n := by
  rw [Finset.sum_comm]
  rw [show midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n =
      ∑ _walk ∈ midEdgeWalks distinguishedStartEdge n,
        criticalFugacity ^ (n + 1) by
    simp [midEdgeSeriesTerm, midEdgeWalkCount]]
  apply Finset.sum_le_sum
  intro walk walkMem
  by_cases existsWidth : ∃ width ∈ Finset.range widthBound,
      BridgeCondition width height n walk
  · obtain ⟨chosen, chosenMem, chosenBridge⟩ := existsWidth
    have sumSingle :
        (∑ width ∈ Finset.range widthBound,
          if BridgeCondition width height n walk then criticalFugacity ^ (n + 1) else 0) =
          criticalFugacity ^ (n + 1) := by
      rw [Finset.sum_eq_single chosen]
      · rw [if_pos chosenBridge]
      · intro other otherMem other_ne
        rw [if_neg]
        intro otherBridge
        have chosenRight := (mem_rightBoundaryEdges.mp chosenBridge.2).2
        have otherRight := (mem_rightBoundaryEdges.mp otherBridge.2).2
        exact other_ne (rightBoundaryEdge_width_unique otherRight chosenRight)
      · intro chosenNotMem
        exact False.elim (chosenNotMem chosenMem)
    rw [sumSingle]
  · have sumZero :
        (∑ width ∈ Finset.range widthBound,
          if BridgeCondition width height n walk then criticalFugacity ^ (n + 1) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro width widthMem
      rw [if_neg]
      intro bridge
      exact existsWidth ⟨width, widthMem, bridge⟩
    rw [sumZero]
    exact pow_nonneg criticalFugacity_pos.le _

theorem finiteBridge_width_sum_le_tsum
    (seriesSummable : Summable
      (midEdgeSeriesTerm distinguishedStartEdge criticalFugacity))
    (height widthBound : ℕ) :
    (∑ width ∈ Finset.range widthBound,
      finiteBridgePartition width height criticalFugacity) ≤
      ∑' n : ℕ, midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n := by
  rw [show (∑ width ∈ Finset.range widthBound,
      finiteBridgePartition width height criticalFugacity) =
      ∑ width ∈ Finset.range widthBound,
        ∑ n ∈ Finset.range (finiteStrip widthBound height).vertices.card,
          ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
            if BridgeCondition width height n walk then
              criticalFugacity ^ (n + 1) else 0 by
    apply Finset.sum_congr rfl
    intro width widthMem
    exact finiteBridgePartition_eq_common_sum
      (Nat.le_of_lt (Finset.mem_range.mp widthMem))]
  rw [Finset.sum_comm]
  calc
    (∑ n ∈ Finset.range (finiteStrip widthBound height).vertices.card,
        ∑ width ∈ Finset.range widthBound,
          ∑ walk ∈ midEdgeWalks distinguishedStartEdge n,
            if BridgeCondition width height n walk then
              criticalFugacity ^ (n + 1) else 0) ≤
        ∑ n ∈ Finset.range (finiteStrip widthBound height).vertices.card,
          midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n := by
      apply Finset.sum_le_sum
      intro n nMem
      exact bridge_width_sum_le_midEdgeTerm height widthBound n
    _ ≤ ∑' n : ℕ, midEdgeSeriesTerm distinguishedStartEdge criticalFugacity n :=
      seriesSummable.sum_le_tsum _
        (fun n nMem ↦ midEdgeSeriesTerm_nonneg criticalFugacity_pos.le _ _)

theorem summable_infiniteBridgePartition_of_midEdge_summable
    (seriesSummable : Summable
      (midEdgeSeriesTerm distinguishedStartEdge criticalFugacity)) :
    Summable (fun width : ℕ ↦ infiniteBridgePartition width criticalFugacity) := by
  apply summable_of_sum_range_le infiniteBridgePartition_nonneg_unconditional
  intro widthBound
  have finiteSumLimit :
      Tendsto (fun height : ℕ ↦ ∑ width ∈ Finset.range widthBound,
        finiteBridgePartition width (height + 1) criticalFugacity) atTop
        (nhds (∑ width ∈ Finset.range widthBound,
          infiniteBridgePartition width criticalFugacity)) := by
    apply tendsto_finsetSum
    intro width widthMem
    exact tendsto_finiteBridge_critical_unconditional width
  apply le_of_tendsto finiteSumLimit
  filter_upwards [] with height
  exact finiteBridge_width_sum_le_tsum seriesSummable (height + 1) widthBound

private def baseBridgeWalk : MidEdgeWalkData 3 where
  startAtTrueEndpoint := true
  directions := ![1, 0, 1]
  endDirection := 0

private theorem baseBridgeWalk_valid :
    IsValidMidEdgeWalk distinguishedStartEdge baseBridgeWalk := by
  decide

private theorem baseBridgeWalk_contained :
    WalkContainedIn (finiteStrip 1 1) distinguishedStartEdge baseBridgeWalk := by
  intro index
  rw [mem_finiteStrip_iff]
  fin_cases index <;>
    norm_num [baseBridgeWalk, distinguishedStartEdge, originEdge, origin,
      MidEdgeWalkData.startVertex, HoneycombEdge.endpoint, HoneycombEdge.falseEndpoint,
      HoneycombEdge.trueEndpoint, vertexAtFrom, endpointFrom, step, InFiniteStrip,
      InInfiniteStrip, horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate,
      boolInt]

private theorem baseBridgeWalk_endEdge :
    baseBridgeWalk.endEdge distinguishedStartEdge = (⟨2, 0, 0⟩ : HoneycombEdge) := by
  norm_num [baseBridgeWalk, MidEdgeWalkData.endEdge, MidEdgeWalkData.endVertex,
    MidEdgeWalkData.startVertex, distinguishedStartEdge, originEdge, origin,
    HoneycombEdge.endpoint, HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint,
    endpointFrom, incidentEdge, step]

private theorem baseBridgeWalk_right :
    baseBridgeWalk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges 1 1 := by
  rw [baseBridgeWalk_endEdge, mem_rightBoundaryEdges]
  have falseMem : (⟨2, 0, 0⟩ : HoneycombEdge).falseEndpoint ∈
      (finiteStrip 1 1).vertices := by
    rw [mem_finiteStrip_iff]
    norm_num [InFiniteStrip, InInfiniteStrip, HoneycombEdge.falseEndpoint,
      horizontalCoordinate, upperSlantCoordinate, lowerSlantCoordinate, boolInt]
  have trueNotMem : (⟨2, 0, 0⟩ : HoneycombEdge).trueEndpoint ∉
      (finiteStrip 1 1).vertices := by
    rw [mem_finiteStrip_iff]
    norm_num [InFiniteStrip, InInfiniteStrip, HoneycombEdge.trueEndpoint,
      HoneycombEdge.falseEndpoint, step, horizontalCoordinate, upperSlantCoordinate,
      lowerSlantCoordinate, boolInt]
  have edgeBoundary : (finiteStrip 1 1).IsBoundaryEdge (⟨2, 0, 0⟩ : HoneycombEdge) := by
    intro membershipEqual
    exact trueNotMem (membershipEqual.mp falseMem)
  constructor
  · rw [mem_domainBoundaryEdges]
    exact ⟨falseEndpoint_mem_domainIncidentEdges falseMem, edgeBoundary⟩
  · exact ⟨edgeBoundary, by
      norm_num [HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
        horizontalCoordinate, boolInt]⟩

private theorem bridgePartition_pos_aux (D : FiniteDomain) (T : Finset HoneycombEdge)
    (hcont : WalkContainedIn D distinguishedStartEdge baseBridgeWalk)
    (hright : baseBridgeWalk.endEdge distinguishedStartEdge ∈ T) :
    0 < boundaryWalkPartition D distinguishedStartEdge T criticalFugacity := by
  rw [boundaryWalkPartition_eq_walk_sum]
  apply Finset.sum_pos'
  · intro n nMem
    apply Finset.sum_nonneg
    intro walk walkMem
    split
    · exact pow_nonneg criticalFugacity_pos.le _
    · exact le_rfl
  · refine ⟨3, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_of_succ_le
        (walk_vertex_count_le_domain_card baseBridgeWalk_valid hcont)
    · apply Finset.sum_pos'
      · intro walk walkMem
        split
        · exact pow_nonneg criticalFugacity_pos.le _
        · exact le_rfl
      · refine ⟨baseBridgeWalk, ?_, ?_⟩
        · rw [domainMidEdgeWalks]
          apply Finset.mem_filter.mpr
          exact ⟨by
            simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
              using baseBridgeWalk_valid,
            hcont⟩
        · rw [if_pos hright]
          exact pow_pos criticalFugacity_pos _

private theorem finiteBridgePartition_one_one_pos :
    0 < finiteBridgePartition 1 1 criticalFugacity :=
  bridgePartition_pos_aux _ _ baseBridgeWalk_contained baseBridgeWalk_right

theorem infiniteBridgePartition_one_pos :
    0 < infiniteBridgePartition 1 criticalFugacity := by
  have finiteLe : finiteBridgePartition 1 1 criticalFugacity ≤
      infiniteBridgePartition 1 criticalFugacity := by
    apply ge_of_tendsto (tendsto_finiteBridge_critical_unconditional 1)
    filter_upwards [] with height
    exact finiteBridgePartition_mono_height 1 criticalFugacity_pos.le
      (Nat.le_add_left 1 height)
  exact finiteBridgePartition_one_one_pos.trans_le finiteLe

theorem distinguished_midEdgeSeries_not_summable :
    ¬Summable (midEdgeSeriesTerm distinguishedStartEdge criticalFugacity) := by
  intro seriesSummable
  have exitZero : ∀ width : ℕ, infiniteExitPartition width = 0 :=
    fun width ↦ infiniteExitPartition_eq_zero_of_summable seriesSummable width
  have bridgeNotSummable := critical_bridges_not_summable exitZero
    (fun width _width_pos ↦
      Submission.ArchCut.infiniteArch_increment_le_bridge_square width)
    infiniteBridgePartition_one_pos
  exact bridgeNotSummable
    (summable_infiniteBridgePartition_of_midEdge_summable seriesSummable)

theorem critical_vertexSeries_not_summable :
    ¬Summable (vertexSeriesTerm criticalFugacity) :=
  not_summable_vertexSeries_of_not_summable_midEdgeSeries criticalFugacity_pos.le
    distinguishedStartEdge distinguished_midEdgeSeries_not_summable

end Submission.CriticalDivergence
