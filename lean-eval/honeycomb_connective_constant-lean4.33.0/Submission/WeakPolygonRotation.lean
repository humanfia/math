import Submission.PolygonRotation

namespace Submission.WeakPolygonRotation

open Set Submission.MixedContour Submission.PolygonRotation

def PositiveRay (base ray : ℝ × ℝ) : Prop :=
  0 < cross base ray ∨ ∃ scale : ℝ, 0 < scale ∧ ray = scale • base

def ForwardWeaklySupported {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (support : Fin (size + 1)) : Prop :=
  ∀ index, index ≠ support → index ≠ cyclicSucc support →
    0 < cross (points (cyclicSucc support) - points support)
        (points index - points support) ∨
      ∃ scale : ℝ, 1 < scale ∧
        points index - points support =
          scale • (points (cyclicSucc support) - points support)

lemma principalTurn_pos_smul_left (left right : ℝ × ℝ) {scale : ℝ}
    (scale_pos : 0 < scale) :
    principalTurn (scale • left) right = principalTurn left right := by
  simpa only [one_smul] using principalTurn_pos_smul left right scale_pos
    (by norm_num : (0 : ℝ) < 1)

lemma principalTurn_pos_smul_right (left right : ℝ × ℝ) {scale : ℝ}
    (scale_pos : 0 < scale) :
    principalTurn left (scale • right) = principalTurn left right := by
  simpa only [one_smul] using principalTurn_pos_smul left right
    (by norm_num : (0 : ℝ) < 1) scale_pos

set_option maxHeartbeats 400000 in
lemma principalTurn_positiveRay_telescope {base left right : ℝ × ℝ}
    (left_ray : PositiveRay base left) (right_ray : PositiveRay base right) :
    principalTurn left right =
      principalTurn base right - principalTurn base left := by
  rcases left_ray with left_strict | ⟨left_scale, left_scale_pos, left_eq⟩
  · rcases right_ray with right_strict | ⟨right_scale, right_scale_pos, right_eq⟩
    · exact principalTurn_same_openHalfPlane (Or.inl rfl)
        (by simpa using left_strict) (by simpa using right_strict)
    · rw [right_eq, principalTurn_pos_smul_right _ _ right_scale_pos,
        principalTurn_pos_smul_right _ _ right_scale_pos, principalTurn_self]
      have zero_not_mem := zero_not_mem_segment_of_cross_ne
        (show cross base left ≠ 0 by positivity)
      have antisymm := principalTurn_antisymm_of_zero_not_mem_segment zero_not_mem
      linarith
  · rcases right_ray with right_strict | ⟨right_scale, right_scale_pos, right_eq⟩
    · rw [left_eq, principalTurn_pos_smul_left _ _ left_scale_pos,
        principalTurn_pos_smul_right _ _ left_scale_pos,
        principalTurn_self]
      ring
    · rw [left_eq, right_eq,
        principalTurn_pos_smul base base left_scale_pos right_scale_pos,
        principalTurn_pos_smul_right _ _ right_scale_pos,
        principalTurn_pos_smul_right _ _ left_scale_pos,
        principalTurn_self]
      ring

lemma principalTurn_positiveRay_endpoint_sum {base middle : ℝ × ℝ}
    (base_ne : base ≠ 0) (middle_ray : PositiveRay base middle) :
    principalTurn base middle + principalTurn middle (-base) = Real.pi := by
  rcases middle_ray with middle_strict | ⟨scale, scale_pos, middle_eq⟩
  · simpa only [Int.cast_one, one_mul] using
      principalTurn_halfPlane_endpoint_sum (Or.inl rfl) (by simpa using middle_strict)
  · rw [middle_eq, principalTurn_pos_smul_right _ _ scale_pos,
      principalTurn_pos_smul_left _ _ scale_pos, principalTurn_self]
    simpa using principalTurn_neg_self (-base) (neg_ne_zero.mpr base_ne)

lemma principalTurn_positiveRay_fan (base : ℝ × ℝ) (middle : ℕ → ℝ × ℝ)
    (count : ℕ) (base_ne : base ≠ 0)
    (middle_ray : ∀ index, index ≤ count → PositiveRay base (middle index)) :
    principalTurn base (middle 0) +
        (∑ index ∈ Finset.range count,
          principalTurn (middle index) (middle (index + 1))) +
        principalTurn (middle count) (-base) = Real.pi := by
  have internal_eq :
      (∑ index ∈ Finset.range count,
        principalTurn (middle index) (middle (index + 1))) =
      ∑ index ∈ Finset.range count,
        (principalTurn base (middle (index + 1)) -
          principalTurn base (middle index)) := by
    apply Finset.sum_congr rfl
    intro index index_mem
    have index_lt : index < count := Finset.mem_range.mp index_mem
    exact principalTurn_positiveRay_telescope
      (middle_ray index (by omega)) (middle_ray (index + 1) (by omega))
  rw [internal_eq, Finset.sum_range_sub (fun index => principalTurn base (middle index)) count]
  have endpoint := principalTurn_positiveRay_endpoint_sum base_ne
    (middle_ray count le_rfl)
  linarith

lemma forwardWeaklySupported_polygon_principalTurn_last {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ)
    (simple : CyclicSegmentSimple points)
    (supported : @ForwardWeaklySupported (size + 2) points (Fin.last (size + 2))) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) = 2 * Real.pi := by
  let base := cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)
  let firstMiddle (index : ℕ) :=
    cyclicNatPoint points (index + 1) - cyclicNatPoint points 0
  let secondMiddle (index : ℕ) :=
    cyclicNatPoint points (size + 2) - cyclicNatPoint points (index + 1)
  have base_ne : base ≠ 0 := by
    have edge_ne := cyclicSegmentSimple_polygonEdge_ne_zero
      (size_pos := by omega) simple (Fin.last (size + 2))
    dsimp only [base]
    rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
      cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega)]
    intro base_zero
    apply edge_ne
    rw [polygonEdge, cyclicSucc_last]
    have index_eq : (⟨size + 2, by omega⟩ : Fin (size + 3)) =
        Fin.last (size + 2) := Fin.ext rfl
    rw [← index_eq]
    exact base_zero
  have first_ray (index : ℕ) (index_le : index ≤ size) :
      PositiveRay base (firstMiddle index) := by
    let pointIndex : Fin (size + 3) := ⟨index + 1, by omega⟩
    have index_ne_support : pointIndex ≠ Fin.last (size + 2) := by
      apply Fin.ne_of_val_ne
      dsimp [pointIndex, Fin.last]
      omega
    have index_ne_start : pointIndex ≠ cyclicSucc (Fin.last (size + 2)) := by
      rw [cyclicSucc_last]
      apply Fin.ne_of_val_ne
      dsimp [pointIndex]
      omega
    have point_supported := supported pointIndex index_ne_support index_ne_start
    rw [cyclicSucc_last] at point_supported
    dsimp only [base, firstMiddle]
    rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
      cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega),
      cyclicNatPoint_eq_of_lt (index := index + 1) points (by omega)]
    rcases point_supported with point_strict | ⟨scale, scale_gt, point_eq⟩
    · left
      have cross_eq :
          cross (points (⟨0, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3)))
              (points (⟨index + 1, by omega⟩ : Fin (size + 3)) -
                points (⟨0, by omega⟩ : Fin (size + 3))) =
            cross (points (⟨0, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3)))
              (points (⟨index + 1, by omega⟩ : Fin (size + 3)) -
                points (⟨size + 2, by omega⟩ : Fin (size + 3))) := by
        unfold cross
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      rw [cross_eq]
      simpa [pointIndex, Fin.last] using point_strict
    · right
      refine ⟨scale - 1, sub_pos.mpr scale_gt, ?_⟩
      have normalized :
          points (⟨index + 1, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3)) =
            scale • (points (⟨0, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3))) := by
        simpa [pointIndex, Fin.last] using point_eq
      calc
        points (⟨index + 1, by omega⟩ : Fin (size + 3)) -
            points (⟨0, by omega⟩ : Fin (size + 3)) =
          (points (⟨index + 1, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3))) -
            (points (⟨0, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3))) := by abel
        _ = (scale - 1) •
            (points (⟨0, by omega⟩ : Fin (size + 3)) -
              points (⟨size + 2, by omega⟩ : Fin (size + 3))) := by
          rw [normalized]
          module
  have second_ray (index : ℕ) (index_le : index ≤ size) :
      PositiveRay (-base) (secondMiddle index) := by
    have first := first_ray index index_le
    rcases first with first_strict | ⟨scale, scale_pos, first_eq⟩
    · left
      have cross_eq : cross (-base) (secondMiddle index) =
          cross base (firstMiddle index) := by
        dsimp only [base, firstMiddle, secondMiddle]
        unfold cross
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
        ring
      rwa [cross_eq]
    · right
      refine ⟨scale + 1, by positivity, ?_⟩
      calc
        secondMiddle index = -(firstMiddle index) - base := by
          dsimp only [firstMiddle, secondMiddle, base]
          abel
        _ = -(scale • base) - base := by rw [first_eq]
        _ = (scale + 1) • (-base) := by module
  have first_fan := principalTurn_positiveRay_fan base firstMiddle size base_ne first_ray
  have second_fan := principalTurn_positiveRay_fan (-base) secondMiddle size
    (neg_ne_zero.mpr base_ne) second_ray
  have first_fan_expanded :
      principalTurn base (firstMiddle 0) +
          (∑ index ∈ Finset.range (size + 1),
            principalTurn (cyclicNatPoint points (index + 1) - cyclicNatPoint points 0)
              (cyclicNatPoint points (index + 2) - cyclicNatPoint points 0)) =
        Real.pi := by
    rw [Finset.sum_range_succ]
    dsimp only [firstMiddle] at first_fan ⊢
    have end_eq :
        -(cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)) =
          cyclicNatPoint points (size + 2) - cyclicNatPoint points 0 := by abel
    rw [end_eq] at first_fan
    linarith
  have second_fan_expanded :
      (∑ index ∈ Finset.range (size + 1),
        principalTurn (cyclicNatPoint points (size + 2) - cyclicNatPoint points index)
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (index + 1))) +
        principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (size + 1)) base =
      Real.pi := by
    rw [Finset.sum_range_succ']
    dsimp only [secondMiddle] at second_fan ⊢
    have start_eq :
        -(cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)) =
          cyclicNatPoint points (size + 2) - cyclicNatPoint points 0 := by abel
    have end_eq :
        -(cyclicNatPoint points (size + 2) - cyclicNatPoint points 0) = base := by
      dsimp only [base]
      abel
    rw [start_eq, end_eq] at second_fan
    linarith
  have internal_fans := polygon_internal_turns_eq_fans points simple
  have cyclic_decomposition := polygon_principalTurn_sum_eq_internal_endpoints points
  rw [internal_fans] at cyclic_decomposition
  dsimp only [base] at first_fan_expanded second_fan_expanded
  linarith

lemma forwardWeaklySupported_reindexPoints {size : ℕ}
    {reindex : Equiv.Perm (Fin (size + 1))} (cyclic : IsCyclicReindex reindex)
    {points : Fin (size + 1) → ℝ × ℝ} {support : Fin (size + 1)}
    (supported : ForwardWeaklySupported points support) :
    ForwardWeaklySupported (reindexPoints reindex points) (reindex.symm support) := by
  intro index index_ne_support index_ne_successor
  have mapped_ne_support : reindex index ≠ support := by
    intro mapped_eq
    apply index_ne_support
    rw [← mapped_eq, reindex.symm_apply_apply]
  have mapped_ne_successor : reindex index ≠ cyclicSucc support := by
    intro mapped_eq
    apply index_ne_successor
    apply reindex.injective
    rw [cyclic, mapped_eq, reindex.apply_symm_apply]
  have original := supported (reindex index) mapped_ne_support mapped_ne_successor
  simp only [reindexPoints_apply, reindex.apply_symm_apply]
  rw [cyclic, reindex.apply_symm_apply]
  exact original

lemma forwardWeaklySupported_polygon_principalTurn
    {excess : ℕ} (points : Fin (excess + 3) → ℝ × ℝ)
    (support : Fin (excess + 3)) (simple : CyclicSegmentSimple points)
    (supported : @ForwardWeaklySupported (excess + 2) points support) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) = 2 * Real.pi := by
  let reindex : Equiv.Perm (Fin (excess + 3)) :=
    finCycle (support - Fin.last (excess + 2))
  have cyclic : IsCyclicReindex reindex := isCyclicReindex_finCycle _
  have reindex_last : reindex (Fin.last (excess + 2)) = support := by
    exact finCycle_support_sub_last_apply_last support
  have inverse_support : reindex.symm support = Fin.last (excess + 2) := by
    apply reindex.injective
    rw [reindex.apply_symm_apply, reindex_last]
  have reindexed_simple : CyclicSegmentSimple (reindexPoints reindex points) :=
    cyclicSegmentSimple_reindexPoints cyclic simple
  have transferred_support := forwardWeaklySupported_reindexPoints cyclic supported
  have reindexed_supported : @ForwardWeaklySupported (excess + 2)
      (reindexPoints reindex points) (Fin.last (excess + 2)) := by
    rwa [inverse_support] at transferred_support
  have normalized := forwardWeaklySupported_polygon_principalTurn_last
    (reindexPoints reindex points) reindexed_simple reindexed_supported
  rw [polygonPrincipalTurnSum_reindexPoints cyclic points] at normalized
  exact normalized

lemma forwardWeaklySupported_polygon_cyclicHeadingTurnCount
    {excess : ℕ} (points : Fin (excess + 3) → ℝ × ℝ)
    (codes : Fin (excess + 3) → Fin 12) (support : Fin (excess + 3))
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index))
    (simple : CyclicSegmentSimple points)
    (supported : @ForwardWeaklySupported (excess + 2) points support) :
    cyclicHeadingTurnCount codes = 12 := by
  apply cyclicHeadingTurnCount_eq_of_principalTurnSum points codes 1 realized
  simpa using forwardWeaklySupported_polygon_principalTurn points support simple supported

lemma forwardWeaklySupported_polygon_cyclicHeadingTurnCount_of_size_ge_two
    {size : ℕ} (size_ge : 2 ≤ size) (points : Fin (size + 1) → ℝ × ℝ)
    (codes : Fin (size + 1) → Fin 12) (support : Fin (size + 1))
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index))
    (simple : CyclicSegmentSimple points)
    (supported : @ForwardWeaklySupported size points support) :
    cyclicHeadingTurnCount codes = 12 := by
  obtain ⟨excess, size_eq⟩ : ∃ excess, size = excess + 2 :=
    ⟨size - 2, (Nat.sub_add_cancel size_ge).symm⟩
  subst size
  exact forwardWeaklySupported_polygon_cyclicHeadingTurnCount
    points codes support realized simple supported

end Submission.WeakPolygonRotation
