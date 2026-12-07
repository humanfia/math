import Submission.ArchCut

open LeanEval.Combinatorics.HoneycombConnectiveConstant
open Filter Topology

namespace Submission.Subcritical

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Submission.Helpers Submission.MidEdge Submission.Observable Submission.Strip
  Submission.StripLimits Submission.WalkOperations Submission.ArchCut
  Submission.LocalPartition

def InfiniteBridgeCondition (width n : ℕ) (walk : MidEdgeWalkData n) : Prop :=
  (∀ index : Fin (n + 1),
      InInfiniteStrip width
        (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions index)) ∧
    walk.endDirection = 0 ∧
    horizontalCoordinate (walk.endVertex distinguishedStartEdge) = 3 * width + 3

instance (width n : ℕ) (walk : MidEdgeWalkData n) :
    Decidable (InfiniteBridgeCondition width n walk) := by
  unfold InfiniteBridgeCondition
  infer_instance

noncomputable def infiniteBridgeWalks (width n : ℕ) : Finset (MidEdgeWalkData n) :=
  (midEdgeWalks distinguishedStartEdge n).filter (InfiniteBridgeCondition width n)

noncomputable def bridgeSeriesTerm (width : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (infiniteBridgeWalks width n).card * x ^ (n + 1)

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

private theorem distinguishedStart_upper_le (atTrueEndpoint : Bool) :
    upperSlantCoordinate (distinguishedStartEdge.endpoint atTrueEndpoint) ≤ 1 := by
  cases atTrueEndpoint <;>
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      upperSlantCoordinate, boolInt]

private theorem distinguishedStart_lower_le (atTrueEndpoint : Bool) :
    lowerSlantCoordinate (distinguishedStartEdge.endpoint atTrueEndpoint) ≤ 1 := by
  cases atTrueEndpoint <;>
    norm_num [distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
      HoneycombEdge.falseEndpoint, HoneycombEdge.trueEndpoint, step,
      lowerSlantCoordinate, boolInt]

theorem infiniteBridgeWalk_contained {width n height : ℕ} {walk : MidEdgeWalkData n}
    (heightBound : n ≤ height) (condition : InfiniteBridgeCondition width n walk) :
    WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk := by
  intro index
  rw [mem_finiteStrip_iff]
  refine ⟨condition.1 index, ?_, ?_⟩
  · calc
      upperSlantCoordinate
          (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions index) ≤
          upperSlantCoordinate (walk.startVertex distinguishedStartEdge) + 4 * index.1 :=
        vertexAtFrom_upperSlant_le _ _ _
      _ ≤ 1 + 4 * n := by
        have startBound := distinguishedStart_upper_le walk.startAtTrueEndpoint
        change upperSlantCoordinate (walk.startVertex distinguishedStartEdge) ≤ 1 at startBound
        omega
      _ ≤ 6 * height + 1 := by omega
  · calc
      lowerSlantCoordinate
          (vertexAtFrom (walk.startVertex distinguishedStartEdge) walk.directions index) ≤
          lowerSlantCoordinate (walk.startVertex distinguishedStartEdge) + 4 * index.1 :=
        vertexAtFrom_lowerSlant_le _ _ _
      _ ≤ 1 + 4 * n := by
        have startBound := distinguishedStart_lower_le walk.startAtTrueEndpoint
        change lowerSlantCoordinate (walk.startVertex distinguishedStartEdge) ≤ 1 at startBound
        omega
      _ ≤ 6 * height + 1 := by omega

theorem infiniteBridgeWalk_right {width n height : ℕ} {walk : MidEdgeWalkData n}
    (heightBound : n ≤ height) (condition : InfiniteBridgeCondition width n walk) :
    walk.endEdge distinguishedStartEdge ∈ rightBoundaryEdges width height := by
  rw [MidEdgeWalkData.endEdge, condition.2.1]
  apply rightBoundaryEdge_of_horizontal_max
  · rw [endVertex_eq_vertexAtFrom_last]
    exact infiniteBridgeWalk_contained heightBound condition (Fin.last n)
  · exact condition.2.2

def AnyInfiniteBridgeWalk (width : ℕ) :=
  Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }

noncomputable def partialInfiniteBridgeWalks (width bound : ℕ) :
    Finset ArchCut.AnyMidEdgeWalk :=
  (Finset.range bound).sigma fun length ↦ infiniteBridgeWalks width length

theorem partialInfiniteBridgeWalks_subset (width bound : ℕ) :
    partialInfiniteBridgeWalks width bound ⊆ finiteBridgeWalks width bound := by
  intro entry entryMem
  change (⟨entry.1, entry.2⟩ : (Σ length, MidEdgeWalkData length)) ∈
    (Finset.range bound).sigma (infiniteBridgeWalks width) at entryMem
  rw [Finset.mem_sigma] at entryMem
  have conditionParts := Finset.mem_filter.mp entryMem.2
  have walkValid : IsValidMidEdgeWalk distinguishedStartEdge entry.2 := by
    simpa only [midEdgeWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      using conditionParts.1
  have contained := infiniteBridgeWalk_contained (Nat.le_of_lt (Finset.mem_range.mp entryMem.1))
    conditionParts.2
  change (⟨entry.1, entry.2⟩ : (Σ length, MidEdgeWalkData length)) ∈
    (Finset.range (finiteStrip width bound).vertices.card).sigma fun length ↦
      (midEdgeWalks distinguishedStartEdge length).filter
        (BridgeCondition width bound length)
  rw [Finset.mem_sigma, Finset.mem_filter]
  exact ⟨Finset.mem_range.mpr
      (Nat.lt_of_succ_le (walk_vertex_count_le_domain_card walkValid contained)),
    conditionParts.1, contained,
    infiniteBridgeWalk_right (Nat.le_of_lt (Finset.mem_range.mp entryMem.1))
      conditionParts.2⟩

private theorem bridgeSeries_sum_range_eq (width bound : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range bound, bridgeSeriesTerm width x n =
      ∑ entry ∈ partialInfiniteBridgeWalks width bound, x ^ (entry.1 + 1) := by
  unfold bridgeSeriesTerm partialInfiniteBridgeWalks ArchCut.AnyMidEdgeWalk
  rw [show (∑ entry ∈
      (Finset.range bound).sigma fun length ↦ infiniteBridgeWalks width length,
        x ^ (entry.1 + 1)) =
      ∑ n ∈ Finset.range bound,
        ∑ walk ∈ infiniteBridgeWalks width n, x ^ (n + 1) by
    symm
    exact Finset.sum_sigma' _ _ _]
  apply Finset.sum_congr rfl
  intro n nMem
  simp

private theorem finiteBridge_critical_le_infinite (width height : ℕ) :
    finiteBridgePartition width height criticalFugacity ≤
      infiniteBridgePartition width criticalFugacity := by
  apply ge_of_tendsto (tendsto_finiteBridge_critical_unconditional width)
  rw [eventually_atTop]
  refine ⟨height, fun larger height_le ↦ ?_⟩
  exact finiteBridgePartition_mono_height width criticalFugacity_pos.le (by omega)

private theorem bridgeSeries_critical_sum_range_le_one (width bound : ℕ) :
    ∑ n ∈ Finset.range bound, bridgeSeriesTerm width criticalFugacity n ≤ 1 := by
  rw [bridgeSeries_sum_range_eq]
  calc
    (∑ entry ∈ partialInfiniteBridgeWalks width bound,
        criticalFugacity ^ (entry.1 + 1)) ≤
        ∑ entry ∈ finiteBridgeWalks width bound,
          criticalFugacity ^ (entry.1 + 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (partialInfiniteBridgeWalks_subset width bound)
        (fun entry _ _ ↦ pow_nonneg criticalFugacity_pos.le _)
    _ = finiteBridgePartition width bound criticalFugacity := by
      rw [finiteBridgePartition_eq_bridgeWalks]
    _ ≤ infiniteBridgePartition width criticalFugacity :=
      finiteBridge_critical_le_infinite width bound
    _ ≤ 1 := infiniteBridgePartition_le_one_unconditional width

theorem bridgeSeries_critical_summable (width : ℕ) :
    Summable (bridgeSeriesTerm width criticalFugacity) :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (by positivity) (pow_nonneg criticalFugacity_pos.le _))
    (bridgeSeries_critical_sum_range_le_one width)

theorem bridgeSeries_critical_tsum_le_one (width : ℕ) :
    ∑' n, bridgeSeriesTerm width criticalFugacity n ≤ 1 :=
  (bridgeSeries_critical_summable width).tsum_le_of_sum_range_le
    (bridgeSeries_critical_sum_range_le_one width)

private theorem horizontalCoordinate_step_le (vertex : HoneycombVertex)
    (direction : Fin 3) :
    horizontalCoordinate (step vertex direction) ≤ horizontalCoordinate vertex + 2 := by
  rw [horizontalCoordinate_step]
  split <;> split <;> omega

private theorem vertexAtFrom_horizontal_le {n : ℕ} (start : HoneycombVertex)
    (directions : Fin n → Fin 3) (index : Fin (n + 1)) :
    horizontalCoordinate (vertexAtFrom start directions index) ≤
      horizontalCoordinate start + 2 * index.1 := by
  induction index using Fin.induction with
  | zero => simp [vertexAtFrom]
  | succ index ih =>
      rw [vertexAtFrom_succ]
      calc
        horizontalCoordinate
            (step (vertexAtFrom start directions index.castSucc) (directions index)) ≤
            horizontalCoordinate (vertexAtFrom start directions index.castSucc) + 2 :=
          horizontalCoordinate_step_le _ _
        _ ≤ horizontalCoordinate start + 2 * index.1 + 2 := by
          have shifted := add_le_add_right ih 2
          norm_num [Fin.val_castSucc] at shifted ⊢
          omega
        _ = horizontalCoordinate start + 2 * index.succ.1 := by
          simp only [Fin.val_succ]
          push_cast
          ring

theorem infiniteBridgeWalk_length_ge_width {width n : ℕ} {walk : MidEdgeWalkData n}
    (condition : InfiniteBridgeCondition width n walk) :
    width + 1 ≤ n := by
  have startTrue : walk.startAtTrueEndpoint = true := by
    have startInStrip := condition.1 0
    cases startEq : walk.startAtTrueEndpoint with
    | false =>
        exfalso
        norm_num [vertexAtFrom, MidEdgeWalkData.startVertex, startEq, InInfiniteStrip,
          distinguishedStartEdge, originEdge, origin, HoneycombEdge.endpoint,
          HoneycombEdge.falseEndpoint, horizontalCoordinate, boolInt] at startInStrip
    | true => rfl
  have endBound := vertexAtFrom_horizontal_le
    (walk.startVertex distinguishedStartEdge) walk.directions (Fin.last n)
  rw [← endVertex_eq_vertexAtFrom_last, condition.2.2] at endBound
  norm_num [MidEdgeWalkData.startVertex, startTrue, distinguishedStartEdge, originEdge, origin,
    HoneycombEdge.endpoint, HoneycombEdge.trueEndpoint, HoneycombEdge.falseEndpoint, step,
    horizontalCoordinate, boolInt] at endBound
  omega

theorem bridgeSeries_subcritical_summable {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) (width : ℕ) :
    Summable (bridgeSeriesTerm width x) := by
  let ratio := x / criticalFugacity
  have ratio_nonneg : 0 ≤ ratio := div_nonneg x_nonneg criticalFugacity_pos.le
  have ratio_le_one : ratio ≤ 1 := (div_le_one criticalFugacity_pos).2 x_lt.le
  have termLe : ∀ n,
      bridgeSeriesTerm width x n ≤
        ratio ^ (width + 1) * bridgeSeriesTerm width criticalFugacity n := by
    intro n
    by_cases walksEmpty : (infiniteBridgeWalks width n).card = 0
    · simp [bridgeSeriesTerm, walksEmpty]
    · have walkExists : (infiniteBridgeWalks width n).Nonempty :=
        Finset.card_ne_zero.mp walksEmpty
      obtain ⟨walk, walkMem⟩ := walkExists
      have condition := (Finset.mem_filter.mp walkMem).2
      have widthLe := infiniteBridgeWalk_length_ge_width condition
      have ratioPowLe := pow_le_pow_of_le_one ratio_nonneg ratio_le_one
        (show width + 1 ≤ n + 1 by omega)
      unfold bridgeSeriesTerm
      have fugacity_ne := criticalFugacity_pos.ne'
      have xEq : x = ratio * criticalFugacity := by
        dsimp [ratio]
        exact (div_mul_cancel₀ x fugacity_ne).symm
      calc
        (↑(infiniteBridgeWalks width n).card : ℝ) * x ^ (n + 1) =
            ratio ^ (n + 1) *
              ((infiniteBridgeWalks width n).card *
                criticalFugacity ^ (n + 1)) := by
          rw [xEq, mul_pow]
          ring
        _ ≤ ratio ^ (width + 1) *
              ((infiniteBridgeWalks width n).card *
                criticalFugacity ^ (n + 1)) := by
          exact mul_le_mul_of_nonneg_right ratioPowLe
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg criticalFugacity_pos.le _))
  apply Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x_nonneg _)) termLe
  exact Summable.mul_left (ratio ^ (width + 1))
    (bridgeSeries_critical_summable width)

theorem bridgeSeries_subcritical_tsum_le {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) (width : ℕ) :
    ∑' n, bridgeSeriesTerm width x n ≤
      (x / criticalFugacity) ^ (width + 1) := by
  let ratio := x / criticalFugacity
  have ratio_nonneg : 0 ≤ ratio := div_nonneg x_nonneg criticalFugacity_pos.le
  have ratio_le_one : ratio ≤ 1 := (div_le_one criticalFugacity_pos).2 x_lt.le
  have termLe : ∀ n,
      bridgeSeriesTerm width x n ≤
        ratio ^ (width + 1) * bridgeSeriesTerm width criticalFugacity n := by
    intro n
    by_cases walksEmpty : (infiniteBridgeWalks width n).card = 0
    · simp [bridgeSeriesTerm, walksEmpty]
    · obtain ⟨walk, walkMem⟩ := Finset.card_ne_zero.mp walksEmpty
      have widthLe := infiniteBridgeWalk_length_ge_width (Finset.mem_filter.mp walkMem).2
      have ratioPowLe := pow_le_pow_of_le_one ratio_nonneg ratio_le_one
        (show width + 1 ≤ n + 1 by omega)
      unfold bridgeSeriesTerm
      have xEq : x = ratio * criticalFugacity := by
        dsimp [ratio]
        exact (div_mul_cancel₀ x criticalFugacity_pos.ne').symm
      calc
        (↑(infiniteBridgeWalks width n).card : ℝ) * x ^ (n + 1) =
            ratio ^ (n + 1) *
              ((infiniteBridgeWalks width n).card *
                criticalFugacity ^ (n + 1)) := by
          rw [xEq, mul_pow]
          ring
        _ ≤ ratio ^ (width + 1) *
              ((infiniteBridgeWalks width n).card *
                criticalFugacity ^ (n + 1)) := by
          exact mul_le_mul_of_nonneg_right ratioPowLe
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg criticalFugacity_pos.le _))
  have subSummable := bridgeSeries_subcritical_summable x_nonneg x_lt width
  have scaledSummable := Summable.mul_left (ratio ^ (width + 1))
    (bridgeSeries_critical_summable width)
  calc
    ∑' n, bridgeSeriesTerm width x n ≤
        ∑' n, ratio ^ (width + 1) *
          bridgeSeriesTerm width criticalFugacity n :=
      Summable.tsum_le_tsum termLe subSummable scaledSummable
    _ = ratio ^ (width + 1) *
        ∑' n, bridgeSeriesTerm width criticalFugacity n := by
      rw [tsum_mul_left]
    _ ≤ ratio ^ (width + 1) := by
      nlinarith [bridgeSeries_critical_tsum_le_one width,
        pow_nonneg ratio_nonneg (width + 1)]

abbrev WidthBridgeAtom (width : ℕ) :=
  Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }

abbrev BridgeAtom := Σ width : ℕ, WidthBridgeAtom width

noncomputable def widthBridgeAtomWeight (x : ℝ) {width : ℕ}
    (atom : WidthBridgeAtom width) : ℝ :=
  x ^ (atom.1 + 1)

noncomputable def bridgeAtomWeight (x : ℝ) (atom : BridgeAtom) : ℝ :=
  widthBridgeAtomWeight x atom.2

private theorem widthBridgeAtom_fiber_tsum (width length : ℕ) (x : ℝ) :
    (∑' _walk : { walk // walk ∈ infiniteBridgeWalks width length },
        x ^ (length + 1)) = bridgeSeriesTerm width x length := by
  classical
  rw [tsum_fintype]
  simp [bridgeSeriesTerm]

theorem widthBridgeAtomWeight_summable {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) (width : ℕ) :
    Summable (fun atom :
      (Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }) ↦
      x ^ (atom.1 + 1)) := by
  rw [summable_sigma_of_nonneg
    (fun atom ↦ pow_nonneg x_nonneg (atom.1 + 1))]
  constructor
  · intro length
    exact Summable.of_finite
  · simpa only [widthBridgeAtom_fiber_tsum] using
      bridgeSeries_subcritical_summable x_nonneg x_lt width

theorem widthBridgeAtomWeight_tsum_le {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) (width : ℕ) :
    (∑' atom :
      (Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }),
      x ^ (atom.1 + 1)) ≤ (x / criticalFugacity) ^ (width + 1) := by
  have atomSummable := widthBridgeAtomWeight_summable x_nonneg x_lt width
  rw [atomSummable.tsum_sigma]
  simp_rw [widthBridgeAtom_fiber_tsum]
  exact bridgeSeries_subcritical_tsum_le x_nonneg x_lt width

theorem bridgeAtomWeight_summable {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) :
    Summable (bridgeAtomWeight x) := by
  let ratio := x / criticalFugacity
  have ratio_nonneg : 0 ≤ ratio := div_nonneg x_nonneg criticalFugacity_pos.le
  have ratio_lt_one : ratio < 1 := (div_lt_one criticalFugacity_pos).2 x_lt
  have geometricSummable : Summable (fun width : ℕ ↦ ratio ^ (width + 1)) := by
    have geometric : Summable (fun width : ℕ ↦ ratio ^ width) :=
      summable_geometric_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_of_nonneg ratio_nonneg]
        exact ratio_lt_one)
    simpa [pow_succ'] using Summable.mul_left ratio geometric
  change Summable (fun atom :
      (Σ width : ℕ,
        Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }) ↦
    x ^ (atom.2.1 + 1))
  apply (summable_sigma_of_nonneg (f := fun atom :
      (Σ width : ℕ,
        Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }) ↦
    x ^ (atom.2.1 + 1))
    (fun atom ↦ pow_nonneg x_nonneg (atom.2.1 + 1))).2
  constructor
  · intro width
    exact widthBridgeAtomWeight_summable x_nonneg x_lt width
  · apply Summable.of_nonneg_of_le
      (fun width ↦ tsum_nonneg (fun atom :
        (Σ length : ℕ, { walk // walk ∈ infiniteBridgeWalks width length }) ↦
          pow_nonneg x_nonneg (atom.1 + 1)))
      (fun width ↦ widthBridgeAtomWeight_tsum_le x_nonneg x_lt width)
    exact geometricSummable

theorem bridgeSelectionWeight_summable {x : ℝ} (x_nonneg : 0 ≤ x)
    (x_lt : x < criticalFugacity) :
    Summable (fun selection : Finset BridgeAtom ↦
      ∏ atom ∈ selection, bridgeAtomWeight x atom) :=
  summable_finsetProd_of_summable_nonneg
    (fun atom ↦ pow_nonneg x_nonneg (atom.2.1 + 1))
    (bridgeAtomWeight_summable x_nonneg x_lt)

abbrev DecoratedBridgeAtom := (Bool × Bool) × BridgeAtom

noncomputable def decoratedBridgeAtomWeight (x : ℝ)
    (atom : DecoratedBridgeAtom) : ℝ :=
  x⁻¹ ^ 3 * bridgeAtomWeight x atom.2

theorem decoratedBridgeAtomWeight_summable {x : ℝ} (x_pos : 0 < x)
    (x_lt : x < criticalFugacity) :
    Summable (decoratedBridgeAtomWeight x) := by
  change Summable (fun atom : (Bool × Bool) × BridgeAtom ↦
    x⁻¹ ^ 3 * bridgeAtomWeight x atom.2)
  apply (summable_prod_of_nonneg (f := fun atom : (Bool × Bool) × BridgeAtom ↦
      x⁻¹ ^ 3 * bridgeAtomWeight x atom.2) (fun atom ↦ mul_nonneg
      (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
      (pow_nonneg x_pos.le (atom.2.2.1 + 1)))).2
  constructor
  · intro decoration
    exact Summable.mul_left (x⁻¹ ^ 3)
      (bridgeAtomWeight_summable x_pos.le x_lt)
  · exact Summable.of_finite

theorem decoratedBridgeSelectionWeight_summable {x : ℝ} (x_pos : 0 < x)
    (x_lt : x < criticalFugacity) :
    Summable (fun selection : Finset DecoratedBridgeAtom ↦
      ∏ atom ∈ selection, decoratedBridgeAtomWeight x atom) :=
  summable_finsetProd_of_summable_nonneg
    (fun atom ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
      (pow_nonneg x_pos.le (atom.2.2.1 + 1)))
    (decoratedBridgeAtomWeight_summable x_pos x_lt)

abbrev ZeroWidthBridgeCode := Fin 6

abbrev TwoArmSelectionCode :=
  (Option ZeroWidthBridgeCode × Option ZeroWidthBridgeCode) ×
    (Finset DecoratedBridgeAtom × Finset DecoratedBridgeAtom)

noncomputable abbrev bridgeSelectionWeight (x : ℝ)
    (selection : Finset DecoratedBridgeAtom) : ℝ :=
  ∏ atom ∈ selection, decoratedBridgeAtomWeight x atom

noncomputable def twoArmSelectionWeight (x : ℝ)
    (code : TwoArmSelectionCode) : ℝ :=
  bridgeSelectionWeight x code.2.1 * bridgeSelectionWeight x code.2.2

private theorem twoSelectionWeight_summable {x : ℝ} (x_pos : 0 < x)
    (x_lt : x < criticalFugacity) :
    Summable (fun code : Finset DecoratedBridgeAtom × Finset DecoratedBridgeAtom ↦
      bridgeSelectionWeight x code.1 * bridgeSelectionWeight x code.2) := by
  have selectionSummable : Summable (bridgeSelectionWeight x) := by
    simpa [bridgeSelectionWeight] using
      decoratedBridgeSelectionWeight_summable x_pos x_lt
  apply (summable_prod_of_nonneg (f := fun code :
      Finset DecoratedBridgeAtom × Finset DecoratedBridgeAtom ↦
    bridgeSelectionWeight x code.1 * bridgeSelectionWeight x code.2)
    (fun code ↦ mul_nonneg
      (Finset.prod_nonneg fun atom _ ↦ mul_nonneg
        (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
        (pow_nonneg x_pos.le (atom.2.2.1 + 1)))
      (Finset.prod_nonneg fun atom _ ↦ mul_nonneg
        (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
        (pow_nonneg x_pos.le (atom.2.2.1 + 1))))).2
  constructor
  · intro reverseSelection
    exact Summable.mul_left (bridgeSelectionWeight x reverseSelection) selectionSummable
  · have tsumNonneg : 0 ≤ ∑' selection, bridgeSelectionWeight x selection :=
      tsum_nonneg fun selection ↦ Finset.prod_nonneg fun atom _ ↦ mul_nonneg
        (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
        (pow_nonneg x_pos.le (atom.2.2.1 + 1))
    simpa [tsum_mul_left] using
      Summable.mul_right (∑' selection, bridgeSelectionWeight x selection) selectionSummable

theorem twoArmSelectionWeight_summable {x : ℝ} (x_pos : 0 < x)
    (x_lt : x < criticalFugacity) :
    Summable (twoArmSelectionWeight x) := by
  apply (summable_prod_of_nonneg (f := fun code :
      (Option ZeroWidthBridgeCode × Option ZeroWidthBridgeCode) ×
        (Finset DecoratedBridgeAtom × Finset DecoratedBridgeAtom) ↦
    bridgeSelectionWeight x code.2.1 * bridgeSelectionWeight x code.2.2)
    (fun code ↦ mul_nonneg
      (Finset.prod_nonneg fun atom _ ↦ mul_nonneg
        (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
        (pow_nonneg x_pos.le (atom.2.2.1 + 1)))
      (Finset.prod_nonneg fun atom _ ↦ mul_nonneg
        (pow_nonneg (inv_nonneg.mpr x_pos.le) 3)
        (pow_nonneg x_pos.le (atom.2.2.1 + 1))))).2
  constructor
  · intro zeroCodes
    exact twoSelectionWeight_summable x_pos x_lt
  · exact Summable.of_finite

end Submission.Subcritical
