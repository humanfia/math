import Submission.MixedContour

open Set

namespace Submission.PolygonRotation

open Submission.MixedContour

lemma turn_mem_slitPlane_of_zero_not_mem_segment {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    starRingEnd ℂ (scaledToComplex left) * scaledToComplex right ∈
      Complex.slitPlane := by
  have left_ne : left ≠ 0 := by
    intro left_zero
    apply zero_not_mem
    rw [← left_zero]
    exact left_mem_segment ℝ left right
  have right_ne : right ≠ 0 := by
    intro right_zero
    apply zero_not_mem
    rw [← right_zero]
    exact right_mem_segment ℝ left right
  by_contra not_slit
  obtain ⟨scale, scale_pos, relation⟩ :=
    antiparallel_of_turn_not_slit left_ne right_ne not_slit
  apply zero_not_mem
  refine ⟨scale / (1 + scale), 1 / (1 + scale), ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · field_simp
    ring
  · rw [relation]
    apply Prod.ext
    · change scale / (1 + scale) * left.1 + 1 / (1 + scale) * (-scale * left.1) = 0
      field_simp
      ring
    · change scale / (1 + scale) * left.2 + 1 / (1 + scale) * (-scale * left.2) = 0
      field_simp
      ring

lemma principalTurn_antisymm_of_zero_not_mem_segment {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    principalTurn left right + principalTurn right left = 0 := by
  have slit := turn_mem_slitPlane_of_zero_not_mem_segment zero_not_mem
  have product_eq :
      starRingEnd ℂ (scaledToComplex right) * scaledToComplex left =
        starRingEnd ℂ
          (starRingEnd ℂ (scaledToComplex left) * scaledToComplex right) := by
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  rw [principalTurn, principalTurn, product_eq, Complex.arg_conj,
    if_neg (Complex.slitPlane_arg_ne_pi slit)]
  ring

lemma principalTurn_eq_zero_of_cross_eq_zero_of_zero_not_mem_segment
    {left right : ℝ × ℝ} (cross_zero : cross left right = 0)
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    principalTurn left right = 0 := by
  let product := starRingEnd ℂ (scaledToComplex left) * scaledToComplex right
  have product_mem : product ∈ Complex.slitPlane :=
    turn_mem_slitPlane_of_zero_not_mem_segment zero_not_mem
  have product_im : product.im = 0 := by
    dsimp only [product]
    rw [scaledToComplex_cross_im, cross_zero, mul_zero]
  have product_re : 0 ≤ product.re := by
    rw [Complex.mem_slitPlane_iff] at product_mem
    exact (product_mem.resolve_right (by simpa using product_im)).le
  rw [principalTurn, Complex.arg_eq_zero_iff]
  exact ⟨product_re, product_im⟩

lemma zero_not_mem_segment_left_add {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    (0 : ℝ × ℝ) ∉ segment ℝ left (left + right) := by
  intro zero_mem
  rcases zero_mem with ⟨a, b, a_nonneg, b_nonneg, ab_eq, combination⟩
  apply zero_not_mem
  rw [mem_segment_iff_div]
  refine ⟨1, b, zero_le_one, b_nonneg, by positivity, ?_⟩
  have combination_fst := congrArg Prod.fst combination
  have combination_snd := congrArg Prod.snd combination
  apply Prod.ext
  · change 1 / (1 + b) * left.1 + b / (1 + b) * right.1 = 0
    change a * left.1 + b * (left.1 + right.1) = 0 at combination_fst
    field_simp
    linear_combination combination_fst - left.1 * ab_eq
  · change 1 / (1 + b) * left.2 + b / (1 + b) * right.2 = 0
    change a * left.2 + b * (left.2 + right.2) = 0 at combination_snd
    field_simp
    linear_combination combination_snd - left.2 * ab_eq

lemma zero_not_mem_segment_add_right {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    (0 : ℝ × ℝ) ∉ segment ℝ (left + right) right := by
  intro zero_mem
  rcases zero_mem with ⟨a, b, a_nonneg, b_nonneg, ab_eq, combination⟩
  apply zero_not_mem
  rw [mem_segment_iff_div]
  refine ⟨a, 1, a_nonneg, zero_le_one, by positivity, ?_⟩
  have combination_fst := congrArg Prod.fst combination
  have combination_snd := congrArg Prod.snd combination
  apply Prod.ext
  · change a / (a + 1) * left.1 + 1 / (a + 1) * right.1 = 0
    change a * (left.1 + right.1) + b * right.1 = 0 at combination_fst
    field_simp
    linear_combination combination_fst - right.1 * ab_eq
  · change a / (a + 1) * left.2 + 1 / (a + 1) * right.2 = 0
    change a * (left.2 + right.2) + b * right.2 = 0 at combination_snd
    field_simp
    linear_combination combination_snd - right.2 * ab_eq

lemma principalTurn_lt_pi_of_zero_not_mem_segment {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    principalTurn left right < Real.pi := by
  have slit := turn_mem_slitPlane_of_zero_not_mem_segment zero_not_mem
  apply lt_of_le_of_ne (principalTurn_le_pi left right)
  intro turn_eq
  apply Complex.slitPlane_arg_ne_pi slit
  simpa [principalTurn] using turn_eq


lemma zero_mem_segment_sub_origin_iff (left right origin : ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ segment ℝ (left - origin) (right - origin) ↔
      origin ∈ segment ℝ left right := by
  have translated := @mem_segment_translate ℝ (ℝ × ℝ) _ _ _ _ _
    origin 0 (left - origin) (right - origin)
  simpa using translated.symm

lemma zero_mem_segment_neg_iff (left right : ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ segment ℝ (-left) (-right) ↔
      (0 : ℝ × ℝ) ∈ segment ℝ left right := by
  constructor
  · rintro ⟨a, b, a_nonneg, b_nonneg, ab_eq, combination⟩
    refine ⟨a, b, a_nonneg, b_nonneg, ab_eq, ?_⟩
    have negated := congrArg Neg.neg combination
    simpa only [neg_add_rev, neg_smul, smul_neg, neg_neg, neg_zero, add_comm] using negated
  · rintro ⟨a, b, a_nonneg, b_nonneg, ab_eq, combination⟩
    refine ⟨a, b, a_nonneg, b_nonneg, ab_eq, ?_⟩
    rw [smul_neg, smul_neg, ← neg_add, combination, neg_zero]

lemma zero_mem_segment_origin_sub_iff (left right origin : ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ segment ℝ (origin - left) (origin - right) ↔
      origin ∈ segment ℝ left right := by
  rw [show origin - left = -(left - origin) by abel,
    show origin - right = -(right - origin) by abel,
    zero_mem_segment_neg_iff, zero_mem_segment_sub_origin_iff]

lemma exists_antiparallel_of_zero_mem_segment {left right : ℝ × ℝ}
    (left_ne : left ≠ 0) (right_ne : right ≠ 0)
    (zero_mem : (0 : ℝ × ℝ) ∈ segment ℝ left right) :
    ∃ scale : ℝ, 0 < scale ∧ right = (-scale) • left := by
  rcases zero_mem with ⟨a, b, a_nonneg, b_nonneg, ab_eq, combination⟩
  have a_pos : 0 < a := by
    apply lt_of_le_of_ne a_nonneg
    intro a_zero
    have a_eq : a = 0 := a_zero.symm
    have b_one : b = 1 := by linarith
    apply right_ne
    have combination' := combination
    rw [a_eq, zero_smul, zero_add, b_one, one_smul] at combination'
    exact combination'
  have b_pos : 0 < b := by
    apply lt_of_le_of_ne b_nonneg
    intro b_zero
    have b_eq : b = 0 := b_zero.symm
    have a_one : a = 1 := by linarith
    apply left_ne
    have combination' := combination
    rw [b_eq, zero_smul, add_zero, a_one, one_smul] at combination'
    exact combination'
  refine ⟨a / b, div_pos a_pos b_pos, ?_⟩
  have combination_fst := congrArg Prod.fst combination
  have combination_snd := congrArg Prod.snd combination
  apply Prod.ext
  · change right.1 = -(a / b) * left.1
    change a * left.1 + b * right.1 = 0 at combination_fst
    field_simp
    nlinarith
  · change right.2 = -(a / b) * left.2
    change a * left.2 + b * right.2 = 0 at combination_snd
    field_simp
    nlinarith

lemma zero_not_mem_segment_of_turn_mem_slitPlane {left right : ℝ × ℝ}
    (left_ne : left ≠ 0) (right_ne : right ≠ 0)
    (turn_mem : starRingEnd ℂ (scaledToComplex left) * scaledToComplex right ∈
      Complex.slitPlane) :
    (0 : ℝ × ℝ) ∉ segment ℝ left right := by
  intro zero_mem
  obtain ⟨scale, scale_pos, relation⟩ :=
    exists_antiparallel_of_zero_mem_segment left_ne right_ne zero_mem
  have mapped_left_ne : scaledToComplex left ≠ 0 :=
    (scaledToComplex_eq_zero_iff left).not.mpr left_ne
  have norm_pos : 0 < Complex.normSq (scaledToComplex left) :=
    Complex.normSq_pos.2 mapped_left_ne
  have product_eq :
      starRingEnd ℂ (scaledToComplex left) * scaledToComplex right =
        ((-scale * Complex.normSq (scaledToComplex left) : ℝ) : ℂ) := by
    rw [relation, scaledToComplex_smul]
    rw [show ((-scale : ℝ) : ℂ) * scaledToComplex left =
      scaledToComplex left * ((-scale : ℝ) : ℂ) by ring]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (scaledToComplex left)) (scaledToComplex left),
      Complex.mul_conj]
    norm_num
    ring
  rw [product_eq, Complex.ofReal_mem_slitPlane] at turn_mem
  nlinarith

lemma principalTurn_triangle_split {left right : ℝ × ℝ}
    (zero_not_mem : (0 : ℝ × ℝ) ∉ segment ℝ left right) :
    principalTurn left right =
      principalTurn left (left + right) + principalTurn (left + right) right := by
  have zero_not_left_add := zero_not_mem_segment_left_add zero_not_mem
  have zero_not_add_right := zero_not_mem_segment_add_right zero_not_mem
  have left_ne : left ≠ 0 := by
    intro left_zero
    apply zero_not_mem
    rw [← left_zero]
    exact left_mem_segment ℝ left right
  have right_ne : right ≠ 0 := by
    intro right_zero
    apply zero_not_mem
    rw [← right_zero]
    exact right_mem_segment ℝ left right
  have add_ne : left + right ≠ 0 := by
    intro add_zero
    apply zero_not_left_add
    rw [add_zero]
    exact right_mem_segment ℝ left 0
  have edges_ne : ∀ index : Fin 3, (![left, left + right, right] index) ≠ 0 := by
    intro index
    fin_cases index
    · exact left_ne
    · exact add_ne
    · exact right_ne
  obtain ⟨turns, turns_eq⟩ :=
    cyclic_principalTurn_quantized ![left, left + right, right] edges_ne
  have turns_expanded :
      principalTurn left (left + right) + principalTurn (left + right) right +
          principalTurn right left = (turns : ℝ) * (2 * Real.pi) := by
    simpa [cyclicSucc, Fin.sum_univ_succ, add_assoc] using turns_eq
  have reverse := principalTurn_antisymm_of_zero_not_mem_segment zero_not_mem
  have turn_equation :
      principalTurn left (left + right) + principalTurn (left + right) right -
          principalTurn left right = (turns : ℝ) * (2 * Real.pi) := by
    linarith
  have cross_left_add : cross left (left + right) = cross left right := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    ring
  have cross_add_right : cross (left + right) right = cross left right := by
    simp only [cross, Prod.fst_add, Prod.snd_add]
    ring
  rcases lt_trichotomy (cross left right) 0 with cross_neg | cross_zero | cross_pos
  · have first_neg : principalTurn left (left + right) < 0 := by
      apply principalTurn_neg_of_cross_neg
      rwa [cross_left_add]
    have second_neg : principalTurn (left + right) right < 0 := by
      apply principalTurn_neg_of_cross_neg
      rwa [cross_add_right]
    have original_neg : principalTurn left right < 0 :=
      principalTurn_neg_of_cross_neg cross_neg
    have first_lower := principalTurn_gt_neg_pi left (left + right)
    have second_lower := principalTurn_gt_neg_pi (left + right) right
    have original_lower := principalTurn_gt_neg_pi left right
    have difference_lower : -2 * Real.pi <
        principalTurn left (left + right) + principalTurn (left + right) right -
          principalTurn left right := by
      nlinarith
    have difference_upper :
        principalTurn left (left + right) + principalTurn (left + right) right -
          principalTurn left right < 2 * Real.pi := by
      nlinarith [Real.pi_pos]
    have turns_lower_real : (-1 : ℝ) < turns := by
      rw [turn_equation] at difference_lower
      nlinarith [Real.pi_pos]
    have turns_upper_real : (turns : ℝ) < 1 := by
      rw [turn_equation] at difference_upper
      nlinarith [Real.pi_pos]
    have turns_lower : (-1 : ℤ) < turns := by exact_mod_cast turns_lower_real
    have turns_upper : turns < (1 : ℤ) := by exact_mod_cast turns_upper_real
    have turns_zero : turns = 0 := by omega
    rw [turns_zero] at turn_equation
    norm_num at turn_equation
    linarith
  · have first_zero := principalTurn_eq_zero_of_cross_eq_zero_of_zero_not_mem_segment
      (cross_zero := cross_left_add.trans cross_zero) zero_not_left_add
    have second_zero := principalTurn_eq_zero_of_cross_eq_zero_of_zero_not_mem_segment
      (cross_zero := cross_add_right.trans cross_zero) zero_not_add_right
    have original_zero := principalTurn_eq_zero_of_cross_eq_zero_of_zero_not_mem_segment
      cross_zero zero_not_mem
    rw [first_zero, second_zero, original_zero]
    ring
  · have first_pos : 0 < principalTurn left (left + right) := by
      apply principalTurn_pos_of_cross_pos
      rwa [cross_left_add]
    have second_pos : 0 < principalTurn (left + right) right := by
      apply principalTurn_pos_of_cross_pos
      rwa [cross_add_right]
    have original_pos : 0 < principalTurn left right :=
      principalTurn_pos_of_cross_pos cross_pos
    have first_upper := principalTurn_lt_pi_of_zero_not_mem_segment zero_not_left_add
    have second_upper := principalTurn_lt_pi_of_zero_not_mem_segment zero_not_add_right
    have original_upper := principalTurn_lt_pi_of_zero_not_mem_segment zero_not_mem
    have difference_lower : -2 * Real.pi <
        principalTurn left (left + right) + principalTurn (left + right) right -
          principalTurn left right := by
      nlinarith [Real.pi_pos]
    have difference_upper :
        principalTurn left (left + right) + principalTurn (left + right) right -
          principalTurn left right < 2 * Real.pi := by
      nlinarith [Real.pi_pos]
    have turns_lower_real : (-1 : ℝ) < turns := by
      rw [turn_equation] at difference_lower
      nlinarith [Real.pi_pos]
    have turns_upper_real : (turns : ℝ) < 1 := by
      rw [turn_equation] at difference_upper
      nlinarith [Real.pi_pos]
    have turns_lower : (-1 : ℤ) < turns := by exact_mod_cast turns_lower_real
    have turns_upper : turns < (1 : ℤ) := by exact_mod_cast turns_upper_real
    have turns_zero : turns = 0 := by omega
    rw [turns_zero] at turn_equation
    norm_num at turn_equation
    linarith


lemma disjoint_segment_cyclicTurnSum_eq_zero {a b c d : ℝ × ℝ}
    (segments_disjoint : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    principalTurn (c - a) (d - a) + principalTurn (d - a) (d - b) +
        principalTurn (d - b) (c - b) + principalTurn (c - b) (c - a) = 0 := by
  let moving : Set.Icc (0 : ℝ) 1 → ℝ × ℝ := fun amount =>
    (AffineMap.lineMap d c) amount.1
  let edges : Set.Icc (0 : ℝ) 1 → Fin 4 → ℝ × ℝ := fun amount =>
    ![c - a, moving amount - a, moving amount - b, c - b]
  have moving_mem (amount : Set.Icc (0 : ℝ) 1) :
      moving amount ∈ segment ℝ c d := by
    rw [segment_symm]
    exact lineMap_mem_segment ℝ d c amount.2
  have endpoint_not_mem_left (point : ℝ × ℝ) (point_mem : point ∈ segment ℝ c d) :
      point ∉ segment ℝ a b := by
    intro point_mem_left
    exact (Set.disjoint_left.1 segments_disjoint point_mem_left) point_mem
  have endpoint_not_mem_right (point : ℝ × ℝ) (point_mem : point ∈ segment ℝ a b) :
      point ∉ segment ℝ c d :=
    Set.disjoint_left.1 segments_disjoint point_mem
  have turn_zero_avoid (amount : Set.Icc (0 : ℝ) 1) (index : Fin 4) :
      (0 : ℝ × ℝ) ∉ segment ℝ (edges amount index) (edges amount (cyclicSucc index)) := by
    fin_cases index
    · change (0 : ℝ × ℝ) ∉ segment ℝ (c - a) (moving amount - a)
      rw [zero_mem_segment_sub_origin_iff]
      intro a_mem
      apply endpoint_not_mem_right a (left_mem_segment ℝ a b)
      exact (convex_segment c d).segment_subset
        (left_mem_segment ℝ c d) (moving_mem amount) a_mem
    · change (0 : ℝ × ℝ) ∉ segment ℝ (moving amount - a) (moving amount - b)
      rw [show moving amount - a = -(a - moving amount) by abel,
        show moving amount - b = -(b - moving amount) by abel,
        zero_mem_segment_neg_iff, zero_mem_segment_sub_origin_iff]
      exact endpoint_not_mem_left (moving amount) (moving_mem amount)
    · change (0 : ℝ × ℝ) ∉ segment ℝ (moving amount - b) (c - b)
      rw [zero_mem_segment_sub_origin_iff]
      intro b_mem
      apply endpoint_not_mem_right b (right_mem_segment ℝ a b)
      exact (convex_segment c d).segment_subset
        (moving_mem amount) (left_mem_segment ℝ c d) b_mem
    · change (0 : ℝ × ℝ) ∉ segment ℝ (c - b) (c - a)
      rw [zero_mem_segment_origin_sub_iff, segment_symm]
      exact endpoint_not_mem_left c (left_mem_segment ℝ c d)
  have edge_continuous (index : Fin 4) :
      Continuous fun amount => edges amount index := by
    fin_cases index <;> dsimp [edges, moving] <;> fun_prop
  have edge_ne (amount : Set.Icc (0 : ℝ) 1) (index : Fin 4) :
      edges amount index ≠ 0 := by
    intro edge_zero
    apply turn_zero_avoid amount index
    rw [edge_zero]
    exact left_mem_segment ℝ 0 (edges amount (cyclicSucc index))
  let start : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let finish : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have turn_sum_eq := cyclicPrincipalTurnSum_eq_of_continuous (edges := edges) edge_continuous edge_ne
    (fun amount index =>
      turn_mem_slitPlane_of_zero_not_mem_segment (turn_zero_avoid amount index)) start finish
  have start_edges : edges start = ![c - a, d - a, d - b, c - b] := by
    funext index
    fin_cases index <;> simp [edges, moving, start, AffineMap.lineMap_apply]
  have finish_edges : edges finish = ![c - a, c - a, c - b, c - b] := by
    funext index
    fin_cases index <;> simp [edges, moving, finish, AffineMap.lineMap_apply]
  rw [start_edges, finish_edges] at turn_sum_eq
  have reverse_zero_avoid : (0 : ℝ × ℝ) ∉ segment ℝ (c - b) (c - a) := by
    rw [zero_mem_segment_origin_sub_iff, segment_symm]
    exact endpoint_not_mem_left c (left_mem_segment ℝ c d)
  have reverse := principalTurn_antisymm_of_zero_not_mem_segment reverse_zero_avoid
  norm_num [Fin.sum_univ_succ, cyclicSucc, principalTurn_self] at turn_sum_eq
  linarith

lemma disjoint_segment_turn_square {a b c d : ℝ × ℝ}
    (segments_disjoint : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    principalTurn (c - a) (d - a) + principalTurn (d - a) (d - b) =
      principalTurn (c - a) (c - b) + principalTurn (c - b) (d - b) := by
  have cyclic_sum := disjoint_segment_cyclicTurnSum_eq_zero segments_disjoint
  have c_not_mem : c ∉ segment ℝ a b := by
    intro c_mem
    exact (Set.disjoint_left.1 segments_disjoint c_mem) (left_mem_segment ℝ c d)
  have b_not_mem : b ∉ segment ℝ c d := by
    exact Set.disjoint_left.1 segments_disjoint (right_mem_segment ℝ a b)
  have first_zero_avoid : (0 : ℝ × ℝ) ∉ segment ℝ (c - a) (c - b) := by
    rwa [zero_mem_segment_origin_sub_iff]
  have second_zero_avoid : (0 : ℝ × ℝ) ∉ segment ℝ (c - b) (d - b) := by
    rwa [zero_mem_segment_sub_origin_iff]
  have first_reverse := principalTurn_antisymm_of_zero_not_mem_segment first_zero_avoid
  have second_reverse := principalTurn_antisymm_of_zero_not_mem_segment second_zero_avoid
  linarith

lemma triangular_turn_telescope (horizontal vertical : ℕ → ℕ → ℝ) :
    ∀ maximum : ℕ,
      (∀ i j, i < j → j ≤ maximum →
        horizontal i j + vertical i j = vertical i (j - 1) + horizontal (i + 1) j) →
      (∑ i ∈ Finset.range (maximum + 1), (horizontal i i + vertical i i)) =
        (∑ j ∈ Finset.range (maximum + 1), horizontal 0 j) +
          ∑ i ∈ Finset.range (maximum + 1), vertical i maximum := by
  intro maximum square
  induction maximum with
  | zero => simp
  | succ maximum induction_hypothesis =>
      let next := maximum + 1
      have previous_telescope := induction_hypothesis fun i j index_lt index_le =>
        square i j index_lt (by omega)
      have square_sum :
          (∑ i ∈ Finset.range next, (horizontal i next + vertical i next)) =
            ∑ i ∈ Finset.range next,
              (vertical i (next - 1) + horizontal (i + 1) next) := by
        apply Finset.sum_congr rfl
        intro index index_mem
        exact square index next (Finset.mem_range.mp index_mem) (by omega)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at square_sum
      have shifted_horizontal :
          (∑ i ∈ Finset.range next, horizontal (i + 1) next) + horizontal 0 next =
            (∑ i ∈ Finset.range next, horizontal i next) + horizontal next next := by
        calc
          (∑ i ∈ Finset.range next, horizontal (i + 1) next) + horizontal 0 next =
              ∑ i ∈ Finset.range (next + 1), horizontal i next :=
                (Finset.sum_range_succ' (fun i => horizontal i next) next).symm
          _ = (∑ i ∈ Finset.range next, horizontal i next) + horizontal next next :=
                Finset.sum_range_succ (fun i => horizontal i next) next
      dsimp only [next] at square_sum shifted_horizontal
      have diagonal_expand :
          (∑ i ∈ Finset.range (maximum + 2), (horizontal i i + vertical i i)) =
            (∑ i ∈ Finset.range (maximum + 1), (horizontal i i + vertical i i)) +
              (horizontal (maximum + 1) (maximum + 1) +
                vertical (maximum + 1) (maximum + 1)) := by
        simpa [Nat.add_assoc] using Finset.sum_range_succ
          (fun i => horizontal i i + vertical i i) (maximum + 1)
      have horizontal_expand :
          (∑ j ∈ Finset.range (maximum + 2), horizontal 0 j) =
            (∑ j ∈ Finset.range (maximum + 1), horizontal 0 j) +
              horizontal 0 (maximum + 1) := by
        simpa [Nat.add_assoc] using Finset.sum_range_succ
          (fun j => horizontal 0 j) (maximum + 1)
      have vertical_expand :
          (∑ i ∈ Finset.range (maximum + 2), vertical i (maximum + 1)) =
            (∑ i ∈ Finset.range (maximum + 1), vertical i (maximum + 1)) +
              vertical (maximum + 1) (maximum + 1) := by
        simpa [Nat.add_assoc] using Finset.sum_range_succ
          (fun i => vertical i (maximum + 1)) (maximum + 1)
      change
        (∑ i ∈ Finset.range (maximum + 2), (horizontal i i + vertical i i)) =
          (∑ j ∈ Finset.range (maximum + 2), horizontal 0 j) +
            ∑ i ∈ Finset.range (maximum + 2), vertical i (maximum + 1)
      rw [diagonal_expand, previous_telescope, horizontal_expand, vertical_expand]
      have previous_index : maximum + 1 - 1 = maximum := by omega
      rw [previous_index] at square_sum
      linarith

def cyclicNatPoint {size : ℕ} (points : Fin (size + 1) → ℝ × ℝ)
    (index : ℕ) : ℝ × ℝ :=
  points ⟨index % (size + 1), Nat.mod_lt _ (by omega)⟩

@[simp] lemma cyclicNatPoint_eq_of_lt {size index : ℕ}
    (points : Fin (size + 1) → ℝ × ℝ) (index_lt : index < size + 1) :
    cyclicNatPoint points index = points ⟨index, index_lt⟩ := by
  simp [cyclicNatPoint, Nat.mod_eq_of_lt index_lt]

lemma polygon_internal_turns_eq_fans {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (simple : CyclicSegmentSimple points) :
    (∑ i ∈ Finset.range (size + 1),
      principalTurn (cyclicNatPoint points (i + 1) - cyclicNatPoint points i)
        (cyclicNatPoint points (i + 2) - cyclicNatPoint points (i + 1))) =
      (∑ j ∈ Finset.range (size + 1),
        principalTurn (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
          (cyclicNatPoint points (j + 2) - cyclicNatPoint points 0)) +
      ∑ i ∈ Finset.range (size + 1),
        principalTurn (cyclicNatPoint points (size + 2) - cyclicNatPoint points i)
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 1)) := by
  let horizontal (i j : ℕ) : ℝ :=
    principalTurn (cyclicNatPoint points (j + 1) - cyclicNatPoint points i)
      (cyclicNatPoint points (j + 2) - cyclicNatPoint points i)
  let vertical (i j : ℕ) : ℝ :=
    principalTurn (cyclicNatPoint points (j + 2) - cyclicNatPoint points i)
      (cyclicNatPoint points (j + 2) - cyclicNatPoint points (i + 1))
  have square (i j : ℕ) (index_lt : i < j) (index_le : j ≤ size) :
      horizontal i j + vertical i j =
        vertical i (j - 1) + horizontal (i + 1) j := by
    let leftIndex : Fin (size + 3) := ⟨i, by omega⟩
    let rightIndex : Fin (size + 3) := ⟨j + 1, by omega⟩
    have left_successor : cyclicSucc leftIndex = ⟨i + 1, by omega⟩ := by
      rw [cyclicSucc_eq_next (index := leftIndex) (by dsimp [leftIndex]; omega)]
    have right_successor : cyclicSucc rightIndex = ⟨j + 2, by omega⟩ := by
      rw [cyclicSucc_eq_next (index := rightIndex) (by dsimp [rightIndex]; omega)]
    have indices_ne : leftIndex ≠ rightIndex := by
      apply Fin.ne_of_val_ne
      dsimp [leftIndex, rightIndex]
      omega
    have left_next_ne : cyclicSucc leftIndex ≠ rightIndex := by
      rw [left_successor]
      apply Fin.ne_of_val_ne
      dsimp [rightIndex]
      omega
    have right_next_ne : cyclicSucc rightIndex ≠ leftIndex := by
      rw [right_successor]
      apply Fin.ne_of_val_ne
      dsimp [leftIndex]
      omega
    have simple_pair := simple.2 leftIndex rightIndex indices_ne
    rw [if_neg left_next_ne, if_neg right_next_ne] at simple_pair
    have segments_disjoint : Disjoint
        (segment ℝ (cyclicNatPoint points i) (cyclicNatPoint points (i + 1)))
        (segment ℝ (cyclicNatPoint points (j + 1)) (cyclicNatPoint points (j + 2))) := by
      rw [cyclicSegment, cyclicSegment, left_successor, right_successor] at simple_pair
      rw [cyclicNatPoint_eq_of_lt (index := i) points (by omega),
        cyclicNatPoint_eq_of_lt (index := i + 1) points (by omega),
        cyclicNatPoint_eq_of_lt (index := j + 1) points (by omega),
        cyclicNatPoint_eq_of_lt (index := j + 2) points (by omega)]
      simpa [leftIndex, rightIndex] using simple_pair
    have square_identity := disjoint_segment_turn_square segments_disjoint
    dsimp only [horizontal, vertical]
    simpa only [show j - 1 + 2 = j + 1 by omega,
      show j - 1 + 1 = j by omega] using square_identity
  have telescope := triangular_turn_telescope horizontal vertical size square
  have diagonal_eq :
      (∑ i ∈ Finset.range (size + 1),
        principalTurn (cyclicNatPoint points (i + 1) - cyclicNatPoint points i)
          (cyclicNatPoint points (i + 2) - cyclicNatPoint points (i + 1))) =
        ∑ i ∈ Finset.range (size + 1), (horizontal i i + vertical i i) := by
    apply Finset.sum_congr rfl
    intro index index_mem
    have index_lt : index < size + 1 := Finset.mem_range.mp index_mem
    let edgeIndex : Fin (size + 3) := ⟨index, by omega⟩
    have successor_eq : cyclicSucc edgeIndex = ⟨index + 1, by omega⟩ := by
      rw [cyclicSucc_eq_next (index := edgeIndex) (by dsimp [edgeIndex]; omega)]
    let successorIndex : Fin (size + 3) := ⟨index + 1, by omega⟩
    have concrete_successor_eq : cyclicSucc successorIndex = ⟨index + 2, by omega⟩ := by
      exact cyclicSucc_eq_next (index := successorIndex) (by dsimp [successorIndex]; omega)
    have left_ne := cyclicSegmentSimple_polygonEdge_ne_zero (size_pos := by omega)
      simple edgeIndex
    have right_ne := cyclicSegmentSimple_polygonEdge_ne_zero (size_pos := by omega)
      simple (cyclicSucc edgeIndex)
    have turn_mem := cyclicSegmentSimple_adjacent_turn_mem_slitPlane (size_pos := by omega)
      simple edgeIndex
    have zero_not := zero_not_mem_segment_of_turn_mem_slitPlane left_ne right_ne turn_mem
    have split := principalTurn_triangle_split zero_not
    rw [polygonEdge, polygonEdge, successor_eq, show (⟨index + 1, by omega⟩ : Fin (size + 3)) = successorIndex by rfl, concrete_successor_eq] at split
    have diagonal_add :
        (cyclicNatPoint points (index + 1) - cyclicNatPoint points index) +
            (cyclicNatPoint points (index + 2) - cyclicNatPoint points (index + 1)) =
          cyclicNatPoint points (index + 2) - cyclicNatPoint points index := by
      abel
    dsimp only [horizontal, vertical]
    rw [← diagonal_add]
    rw [cyclicNatPoint_eq_of_lt (index := index) points (by omega),
      cyclicNatPoint_eq_of_lt (index := index + 1) points (by omega),
      cyclicNatPoint_eq_of_lt (index := index + 2) points (by omega)]
    simpa [edgeIndex, successorIndex] using split
  rw [diagonal_eq, telescope]

lemma polygon_principalTurn_sum_eq_internal_endpoints {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) :
    (∑ index, principalTurn (polygonEdge points index)
      (polygonEdge points (cyclicSucc index))) =
      (∑ i ∈ Finset.range (size + 1),
        principalTurn (cyclicNatPoint points (i + 1) - cyclicNatPoint points i)
          (cyclicNatPoint points (i + 2) - cyclicNatPoint points (i + 1))) +
      principalTurn
        (cyclicNatPoint points (size + 2) - cyclicNatPoint points (size + 1))
        (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)) +
      principalTurn
        (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2))
        (cyclicNatPoint points 1 - cyclicNatPoint points 0) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have internal_eq :
      (∑ index : Fin (size + 1),
        principalTurn (polygonEdge points index.castSucc.castSucc)
          (polygonEdge points (cyclicSucc index.castSucc.castSucc))) =
        ∑ i ∈ Finset.range (size + 1),
          principalTurn (cyclicNatPoint points (i + 1) - cyclicNatPoint points i)
            (cyclicNatPoint points (i + 2) - cyclicNatPoint points (i + 1)) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro index index_mem
    have index_lt : index < size + 1 := Finset.mem_range.mp index_mem
    simp only [dif_pos index_lt]
    let edgeIndex : Fin (size + 3) := ⟨index, by omega⟩
    have successor_eq : cyclicSucc edgeIndex = ⟨index + 1, by omega⟩ := by
      exact cyclicSucc_eq_next (index := edgeIndex) (by dsimp [edgeIndex]; omega)
    let successorIndex : Fin (size + 3) := ⟨index + 1, by omega⟩
    have second_successor_eq : cyclicSucc successorIndex = ⟨index + 2, by omega⟩ := by
      exact cyclicSucc_eq_next (index := successorIndex) (by dsimp [successorIndex]; omega)
    change principalTurn (polygonEdge points edgeIndex)
      (polygonEdge points (cyclicSucc edgeIndex)) = _
    rw [polygonEdge, polygonEdge, successor_eq,
      show (⟨index + 1, by omega⟩ : Fin (size + 3)) = successorIndex by rfl,
      second_successor_eq]
    rw [cyclicNatPoint_eq_of_lt (index := index) points (by omega),
      cyclicNatPoint_eq_of_lt (index := index + 1) points (by omega),
      cyclicNatPoint_eq_of_lt (index := index + 2) points (by omega)]
  rw [internal_eq]
  simp only [polygonEdge]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · rfl
    · rw [cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega),
        cyclicNatPoint_eq_of_lt (index := size + 1) points (by omega),
        cyclicNatPoint_eq_of_lt (index := 0) points (by omega)]
      simp [cyclicSucc, Fin.last]
  · rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
      cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega),
      cyclicNatPoint_eq_of_lt (index := 1) points (by omega)]
    simp [cyclicSucc, Fin.last]

lemma cross_smul_right (left right : ℝ × ℝ) (scale : ℝ) :
    cross left (scale • right) = scale * cross left right := by
  change left.1 * (scale * right.2) - left.2 * (scale * right.1) =
    scale * (left.1 * right.2 - left.2 * right.1)
  ring


lemma zero_not_mem_segment_of_cross_ne {left right : ℝ × ℝ}
    (cross_ne : cross left right ≠ 0) :
    (0 : ℝ × ℝ) ∉ segment ℝ left right := by
  have left_ne : left ≠ 0 := by
    intro left_zero
    apply cross_ne
    simp [left_zero, cross]
  have right_ne : right ≠ 0 := by
    intro right_zero
    apply cross_ne
    simp [right_zero, cross]
  intro zero_mem
  obtain ⟨scale, scale_pos, relation⟩ :=
    exists_antiparallel_of_zero_mem_segment left_ne right_ne zero_mem
  apply cross_ne
  rw [relation, cross_smul_right]
  unfold cross
  ring

lemma principalTurn_same_openHalfPlane {base left right : ℝ × ℝ} {orientation : ℤ}
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (left_side : 0 < (orientation : ℝ) * cross base left)
    (right_side : 0 < (orientation : ℝ) * cross base right) :
    principalTurn left right = principalTurn base right - principalTurn base left := by
  have base_left_cross_ne : cross base left ≠ 0 := by
    intro cross_zero
    rw [cross_zero, mul_zero] at left_side
    exact (lt_irrefl 0) left_side
  have base_right_cross_ne : cross base right ≠ 0 := by
    intro cross_zero
    rw [cross_zero, mul_zero] at right_side
    exact (lt_irrefl 0) right_side
  have base_ne : base ≠ 0 := by
    intro base_zero
    apply base_left_cross_ne
    simp [base_zero, cross]
  have left_ne : left ≠ 0 := by
    intro left_zero
    apply base_left_cross_ne
    simp [left_zero, cross]
  have right_ne : right ≠ 0 := by
    intro right_zero
    apply base_right_cross_ne
    simp [right_zero, cross]
  have base_left_zero_not := zero_not_mem_segment_of_cross_ne base_left_cross_ne
  have base_right_zero_not := zero_not_mem_segment_of_cross_ne base_right_cross_ne
  have left_right_zero_not : (0 : ℝ × ℝ) ∉ segment ℝ left right := by
    intro zero_mem
    obtain ⟨scale, scale_pos, relation⟩ :=
      exists_antiparallel_of_zero_mem_segment left_ne right_ne zero_mem
    rw [relation, cross_smul_right] at right_side
    rcases orientation_cases with rfl | rfl
    · norm_num at left_side right_side ⊢
      nlinarith [mul_pos scale_pos left_side]
    · norm_num at left_side right_side ⊢
      nlinarith [mul_pos scale_pos (neg_pos.mpr left_side)]
  have coe_eq :
      (principalTurn left right : Real.Angle) =
        ((principalTurn base right - principalTurn base left : ℝ) : Real.Angle) := by
    rw [principalTurn_coe_angle left_ne right_ne,
      Real.Angle.coe_sub,
      principalTurn_coe_angle base_ne right_ne,
      principalTurn_coe_angle base_ne left_ne]
    abel
  have left_potential_lower := principalTurn_gt_neg_pi base left
  have left_potential_upper := principalTurn_lt_pi_of_zero_not_mem_segment base_left_zero_not
  have right_potential_lower := principalTurn_gt_neg_pi base right
  have right_potential_upper := principalTurn_lt_pi_of_zero_not_mem_segment base_right_zero_not
  have potential_difference_bounds :
      -Real.pi < principalTurn base right - principalTurn base left ∧
        principalTurn base right - principalTurn base left ≤ Real.pi := by
    rcases orientation_cases with rfl | rfl
    · have left_pos : 0 < principalTurn base left := by
        apply principalTurn_pos_of_cross_pos
        simpa using left_side
      have right_pos : 0 < principalTurn base right := by
        apply principalTurn_pos_of_cross_pos
        simpa using right_side
      constructor <;> linarith
    · have left_neg : principalTurn base left < 0 := by
        apply principalTurn_neg_of_cross_neg
        norm_num at left_side ⊢
        exact left_side
      have right_neg : principalTurn base right < 0 := by
        apply principalTurn_neg_of_cross_neg
        norm_num at right_side ⊢
        exact right_side
      constructor <;> linarith
  have turn_bounds :
      -Real.pi < principalTurn left right ∧ principalTurn left right ≤ Real.pi :=
    ⟨principalTurn_gt_neg_pi left right,
      (principalTurn_lt_pi_of_zero_not_mem_segment left_right_zero_not).le⟩
  have left_toReal : (principalTurn left right : Real.Angle).toReal =
      principalTurn left right :=
    Real.Angle.toReal_coe_eq_self_iff.mpr turn_bounds
  have right_toReal :
      ((principalTurn base right - principalTurn base left : ℝ) : Real.Angle).toReal =
        principalTurn base right - principalTurn base left :=
    Real.Angle.toReal_coe_eq_self_iff.mpr potential_difference_bounds
  calc
    principalTurn left right = (principalTurn left right : Real.Angle).toReal := left_toReal.symm
    _ = ((principalTurn base right - principalTurn base left : ℝ) : Real.Angle).toReal :=
      congrArg Real.Angle.toReal coe_eq
    _ = principalTurn base right - principalTurn base left := right_toReal

lemma principalTurn_neg_self (vector : ℝ × ℝ) (vector_ne : vector ≠ 0) :
    principalTurn (-vector) vector = Real.pi := by
  have mapped_ne : scaledToComplex vector ≠ 0 :=
    (scaledToComplex_eq_zero_iff vector).not.mpr vector_ne
  have norm_pos : 0 < Complex.normSq (scaledToComplex vector) :=
    Complex.normSq_pos.2 mapped_ne
  have product_eq :
      starRingEnd ℂ (scaledToComplex (-vector)) * scaledToComplex vector =
        ((-Complex.normSq (scaledToComplex vector) : ℝ) : ℂ) := by
    rw [show -vector = (-1 : ℝ) • vector by simp, scaledToComplex_smul]
    norm_num
    rw [mul_comm (starRingEnd ℂ (scaledToComplex vector)) (scaledToComplex vector),
      Complex.mul_conj]
  rw [principalTurn, product_eq, Complex.arg_ofReal_of_neg (neg_neg_of_pos norm_pos)]

lemma principalTurn_halfPlane_endpoint_sum {base middle : ℝ × ℝ} {orientation : ℤ}
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (middle_side : 0 < (orientation : ℝ) * cross base middle) :
    principalTurn base middle + principalTurn middle (-base) =
      (orientation : ℝ) * Real.pi := by
  have cross_ne : cross base middle ≠ 0 := by
    intro cross_zero
    rw [cross_zero, mul_zero] at middle_side
    exact (lt_irrefl 0) middle_side
  have base_ne : base ≠ 0 := by
    intro base_zero
    apply cross_ne
    simp [base_zero, cross]
  have middle_ne : middle ≠ 0 := by
    intro middle_zero
    apply cross_ne
    simp [middle_zero, cross]
  have neg_base_ne : -base ≠ 0 := neg_ne_zero.mpr base_ne
  have middle_cross : cross middle (-base) = cross base middle := by
    unfold cross
    simp
    ring
  have first_zero_not := zero_not_mem_segment_of_cross_ne cross_ne
  have second_zero_not := zero_not_mem_segment_of_cross_ne
    (show cross middle (-base) ≠ 0 by rwa [middle_cross])
  have edges_ne : ∀ index : Fin 3, (![base, middle, -base] index) ≠ 0 := by
    intro index
    fin_cases index
    · exact base_ne
    · exact middle_ne
    · exact neg_base_ne
  obtain ⟨turns, turns_eq⟩ :=
    cyclic_principalTurn_quantized ![base, middle, -base] edges_ne
  have turns_expanded :
      principalTurn base middle + principalTurn middle (-base) +
          principalTurn (-base) base = (turns : ℝ) * (2 * Real.pi) := by
    simpa [cyclicSucc, Fin.sum_univ_succ, add_assoc] using turns_eq
  rw [principalTurn_neg_self base base_ne] at turns_expanded
  rcases orientation_cases with rfl | rfl
  · norm_num at middle_side ⊢
    have first_pos := principalTurn_pos_of_cross_pos middle_side
    have second_pos : 0 < principalTurn middle (-base) := by
      apply principalTurn_pos_of_cross_pos
      rwa [middle_cross]
    have first_upper := principalTurn_lt_pi_of_zero_not_mem_segment first_zero_not
    have second_upper := principalTurn_lt_pi_of_zero_not_mem_segment second_zero_not
    have turns_lower_real : (0 : ℝ) < turns := by
      nlinarith [turns_expanded, Real.pi_pos]
    have turns_upper_real : (turns : ℝ) < 2 := by
      nlinarith [turns_expanded, Real.pi_pos]
    have turns_lower : (0 : ℤ) < turns := by exact_mod_cast turns_lower_real
    have turns_upper : turns < (2 : ℤ) := by exact_mod_cast turns_upper_real
    have turns_one : turns = 1 := by omega
    rw [turns_one] at turns_expanded
    norm_num at turns_expanded
    linarith
  · norm_num at middle_side ⊢
    have first_neg := principalTurn_neg_of_cross_neg middle_side
    have second_neg : principalTurn middle (-base) < 0 := by
      apply principalTurn_neg_of_cross_neg
      rwa [middle_cross]
    have first_lower := principalTurn_gt_neg_pi base middle
    have second_lower := principalTurn_gt_neg_pi middle (-base)
    have turns_lower_real : (-1 : ℝ) < turns := by
      nlinarith [turns_expanded, Real.pi_pos]
    have turns_upper_real : (turns : ℝ) < 1 := by
      nlinarith [turns_expanded, Real.pi_pos]
    have turns_lower : (-1 : ℤ) < turns := by exact_mod_cast turns_lower_real
    have turns_upper : turns < (1 : ℤ) := by exact_mod_cast turns_upper_real
    have turns_zero : turns = 0 := by omega
    rw [turns_zero] at turns_expanded
    norm_num at turns_expanded
    linarith

lemma principalTurn_halfPlane_fan (base : ℝ × ℝ) (middle : ℕ → ℝ × ℝ)
    (count : ℕ) {orientation : ℤ}
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (middle_side : ∀ index, index ≤ count →
      0 < (orientation : ℝ) * cross base (middle index)) :
    principalTurn base (middle 0) +
        (∑ index ∈ Finset.range count,
          principalTurn (middle index) (middle (index + 1))) +
        principalTurn (middle count) (-base) =
      (orientation : ℝ) * Real.pi := by
  have internal_eq :
      (∑ index ∈ Finset.range count,
        principalTurn (middle index) (middle (index + 1))) =
      ∑ index ∈ Finset.range count,
        (principalTurn base (middle (index + 1)) -
          principalTurn base (middle index)) := by
    apply Finset.sum_congr rfl
    intro index index_mem
    have index_lt : index < count := Finset.mem_range.mp index_mem
    exact principalTurn_same_openHalfPlane orientation_cases
      (middle_side index (by omega)) (middle_side (index + 1) (by omega))
  rw [internal_eq, Finset.sum_range_sub (fun index => principalTurn base (middle index)) count]
  have endpoint := principalTurn_halfPlane_endpoint_sum orientation_cases
    (middle_side count le_rfl)
  linarith

lemma supported_polygon_principalTurn_last {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (orientation : ℤ)
    (orientation_cases : orientation = 1 ∨ orientation = -1)
    (simple : CyclicSegmentSimple points)
    (supported : @StrictlySupported (size + 2) points (Fin.last (size + 2))
      (orientation : ℝ)) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      (orientation : ℝ) * (2 * Real.pi) := by
  let base := cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)
  let firstMiddle (index : ℕ) :=
    cyclicNatPoint points (index + 1) - cyclicNatPoint points 0
  let secondMiddle (index : ℕ) :=
    cyclicNatPoint points (size + 2) - cyclicNatPoint points (index + 1)
  have first_side (index : ℕ) (index_le : index ≤ size) :
      0 < (orientation : ℝ) * cross base (firstMiddle index) := by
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
    simpa [pointIndex, Fin.last] using point_supported
  have second_side (index : ℕ) (index_le : index ≤ size) :
      0 < (orientation : ℝ) * cross (-base) (secondMiddle index) := by
    have first := first_side index index_le
    have cross_eq : cross (-base) (secondMiddle index) = cross base (firstMiddle index) := by
      dsimp only [base, firstMiddle, secondMiddle]
      unfold cross
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
      ring
    rwa [cross_eq]
  have first_fan := principalTurn_halfPlane_fan base firstMiddle size
    orientation_cases first_side
  have second_fan := principalTurn_halfPlane_fan (-base) secondMiddle size
    orientation_cases second_side
  have first_fan_expanded :
      principalTurn base (firstMiddle 0) +
          (∑ index ∈ Finset.range (size + 1),
            principalTurn (cyclicNatPoint points (index + 1) - cyclicNatPoint points 0)
              (cyclicNatPoint points (index + 2) - cyclicNatPoint points 0)) =
        (orientation : ℝ) * Real.pi := by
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
      (orientation : ℝ) * Real.pi := by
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

lemma finCycle_support_sub_last_apply_last {size : ℕ} (support : Fin (size + 1)) :
    finCycle (support - Fin.last size) (Fin.last size) = support := by
  simp only [finCycle_apply]
  abel

lemma supported_polygon_principalTurn_direct
    (orientation : ℤ) (orientation_cases : orientation = 1 ∨ orientation = -1) :
    ∀ (excess : ℕ) (points : Fin (excess + 3) → ℝ × ℝ)
      (support : Fin (excess + 3)),
      CyclicSegmentSimple points →
      @StrictlySupported (excess + 2) points support (orientation : ℝ) →
      (∑ index, principalTurn (polygonEdge points index)
          (polygonEdge points (cyclicSucc index))) =
        (orientation : ℝ) * (2 * Real.pi) := by
  intro excess points support simple supported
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
  have transferred_support := strictlySupported_reindexPoints cyclic supported
  have reindexed_supported : @StrictlySupported (excess + 2)
      (reindexPoints reindex points) (Fin.last (excess + 2)) (orientation : ℝ) := by
    rwa [inverse_support] at transferred_support
  have normalized := supported_polygon_principalTurn_last
    (reindexPoints reindex points) orientation orientation_cases
    reindexed_simple reindexed_supported
  rw [polygonPrincipalTurnSum_reindexPoints cyclic points] at normalized
  exact normalized

lemma supported_polygon_cyclicHeadingTurnCount_direct
    (orientation : ℤ) (orientation_cases : orientation = 1 ∨ orientation = -1)
    {excess : ℕ} (points : Fin (excess + 3) → ℝ × ℝ)
    (codes : Fin (excess + 3) → Fin 12) (support : Fin (excess + 3))
    (realized : ∀ index,
      SegmentHasHeading (points index) (points (cyclicSucc index)) (codes index))
    (simple : CyclicSegmentSimple points)
    (supported : @StrictlySupported (excess + 2) points support (orientation : ℝ)) :
    cyclicHeadingTurnCount codes = 12 * orientation := by
  apply cyclicHeadingTurnCount_eq_of_principalTurnSum points codes orientation realized
  exact supported_polygon_principalTurn_direct orientation orientation_cases
    excess points support simple supported

lemma principalTurn_neg_neg (left right : ℝ × ℝ) :
    principalTurn (-left) (-right) = principalTurn left right := by
  unfold principalTurn
  simp [scaledToComplex]
  congr 1
  ring

lemma polygon_fan_overlap_telescope {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (simple : CyclicSegmentSimple points) :
    (∑ i ∈ Finset.range size,
        principalTurn
          (cyclicNatPoint points (i + 1) - cyclicNatPoint points 0)
          (cyclicNatPoint points (i + 2) - cyclicNatPoint points 0)) -
      (∑ i ∈ Finset.range size,
        principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 1))
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 2))) =
      principalTurn
          (cyclicNatPoint points (size + 1) - cyclicNatPoint points (size + 2))
          (cyclicNatPoint points (size + 1) - cyclicNatPoint points 0) -
        principalTurn
          (cyclicNatPoint points 1 - cyclicNatPoint points (size + 2))
          (cyclicNatPoint points 1 - cyclicNatPoint points 0) := by
  let crossTurn (i : ℕ) :=
    principalTurn
      (cyclicNatPoint points (i + 1) - cyclicNatPoint points (size + 2))
      (cyclicNatPoint points (i + 1) - cyclicNatPoint points 0)
  have square (i : ℕ) (index_mem : i ∈ Finset.range size) :
      principalTurn
          (cyclicNatPoint points (i + 1) - cyclicNatPoint points 0)
          (cyclicNatPoint points (i + 2) - cyclicNatPoint points 0) -
        principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 1))
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 2)) =
      crossTurn (i + 1) - crossTurn i := by
    have index_lt : i < size := Finset.mem_range.mp index_mem
    let edgeIndex : Fin (size + 3) := ⟨i + 1, by omega⟩
    let closingIndex : Fin (size + 3) := Fin.last (size + 2)
    have edge_succ : cyclicSucc edgeIndex = ⟨i + 2, by omega⟩ := by
      exact cyclicSucc_eq_next (index := edgeIndex) (by dsimp [edgeIndex]; omega)
    have closing_succ : cyclicSucc closingIndex = (0 : Fin (size + 3)) := by
      exact cyclicSucc_last
    have indices_ne : edgeIndex ≠ closingIndex := by
      apply Fin.ne_of_val_ne
      simp [edgeIndex, closingIndex]
      omega
    have edge_succ_ne : cyclicSucc edgeIndex ≠ closingIndex := by
      rw [edge_succ]
      apply Fin.ne_of_val_ne
      simp [closingIndex]
      omega
    have closing_succ_ne : cyclicSucc closingIndex ≠ edgeIndex := by
      rw [closing_succ]
      apply Fin.ne_of_val_ne
      simp [edgeIndex]
    have disjoint := simple.2 edgeIndex closingIndex indices_ne
    rw [if_neg edge_succ_ne, if_neg closing_succ_ne] at disjoint
    change Disjoint
      (segment ℝ (points edgeIndex) (points (cyclicSucc edgeIndex)))
      (segment ℝ (points closingIndex) (points (cyclicSucc closingIndex))) at disjoint
    rw [edge_succ, closing_succ] at disjoint
    have squareIdentity := disjoint_segment_turn_square (Disjoint.symm disjoint)
    dsimp only [crossTurn]
    rw [cyclicNatPoint_eq_of_lt (index := 0) points (by omega),
      cyclicNatPoint_eq_of_lt (index := i + 1) points (by omega),
      cyclicNatPoint_eq_of_lt (index := i + 2) points (by omega),
      cyclicNatPoint_eq_of_lt (index := size + 2) points (by omega)]
    dsimp only [edgeIndex, closingIndex] at squareIdentity
    simp only [Fin.last] at squareIdentity
    have negNeg := principalTurn_neg_neg
      (points ⟨i + 1, by omega⟩ - points ⟨size + 2, by omega⟩)
      (points ⟨i + 2, by omega⟩ - points ⟨size + 2, by omega⟩)
    simp only [neg_sub] at negNeg
    rw [negNeg]
    simp only [Fin.zero_eta]
    linarith
  have summed := Finset.sum_congr rfl square
  simp only [Finset.sum_sub_distrib] at summed
  have telescoped := Finset.sum_range_sub crossTurn size
  simp only [Finset.sum_sub_distrib] at telescoped
  rw [telescoped] at summed
  dsimp only [crossTurn] at summed
  simp only [zero_add] at summed
  simpa [crossTurn] using summed


lemma polygon_first_fan_add_first_turn_eq_last_fan_add_last_turn {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (simple : CyclicSegmentSimple points) :
    (∑ j ∈ Finset.range (size + 1),
        principalTurn
          (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
          (cyclicNatPoint points (j + 2) - cyclicNatPoint points 0)) +
      principalTurn
        (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2))
        (cyclicNatPoint points 1 - cyclicNatPoint points 0) =
    (∑ i ∈ Finset.range (size + 1),
        principalTurn
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points i)
          (cyclicNatPoint points (size + 2) - cyclicNatPoint points (i + 1))) +
      principalTurn
        (cyclicNatPoint points (size + 2) - cyclicNatPoint points (size + 1))
        (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)) := by
  have overlap := polygon_fan_overlap_telescope points simple
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  let firstEdge := cyclicNatPoint points 1 - cyclicNatPoint points 0
  let closingEdge := cyclicNatPoint points 0 - cyclicNatPoint points (size + 2)
  let lastEdge :=
    cyclicNatPoint points (size + 2) - cyclicNatPoint points (size + 1)
  have closing_first_sum :
      closingEdge + firstEdge =
        cyclicNatPoint points 1 - cyclicNatPoint points (size + 2) := by
    dsimp only [closingEdge, firstEdge]
    abel
  have last_closing_sum :
      lastEdge + closingEdge =
        cyclicNatPoint points 0 - cyclicNatPoint points (size + 1) := by
    dsimp only [lastEdge, closingEdge]
    abel
  let closingIndex : Fin (size + 3) := Fin.last (size + 2)
  let lastPathIndex : Fin (size + 3) := ⟨size + 1, by omega⟩
  have closing_zero_not : (0 : ℝ × ℝ) ∉ segment ℝ closingEdge firstEdge := by
    have slit := cyclicSegmentSimple_adjacent_turn_mem_slitPlane
      (points := points) (size_pos := by omega) simple closingIndex
    have closing_succ : cyclicSucc closingIndex = (0 : Fin (size + 3)) := cyclicSucc_last
    have zero_succ : cyclicSucc (0 : Fin (size + 3)) = ⟨1, by omega⟩ := by
      apply Fin.ext
      simp [cyclicSucc]
    rw [polygonEdge, polygonEdge, closing_succ, zero_succ] at slit
    have closing_ne := cyclicSegmentSimple_polygonEdge_ne_zero
      (size_pos := by omega) simple closingIndex
    have first_ne := cyclicSegmentSimple_polygonEdge_ne_zero
      (size_pos := by omega) simple (0 : Fin (size + 3))
    rw [polygonEdge, closing_succ] at closing_ne
    rw [polygonEdge, zero_succ] at first_ne
    apply zero_not_mem_segment_of_turn_mem_slitPlane
    · simpa [closingEdge, closingIndex, cyclicNatPoint, Fin.last,
        Nat.mod_eq_of_lt] using closing_ne
    · simpa [firstEdge, cyclicNatPoint, Nat.mod_eq_of_lt] using first_ne
    · simpa [closingEdge, firstEdge, closingIndex, cyclicNatPoint, Fin.last,
        Nat.mod_eq_of_lt] using slit
  have last_zero_not : (0 : ℝ × ℝ) ∉ segment ℝ lastEdge closingEdge := by
    have slit := cyclicSegmentSimple_adjacent_turn_mem_slitPlane
      (points := points) (size_pos := by omega) simple lastPathIndex
    have last_succ : cyclicSucc lastPathIndex = closingIndex := by
      exact cyclicSucc_eq_next (index := lastPathIndex) (by dsimp [lastPathIndex]; omega)
    have closing_succ : cyclicSucc closingIndex = (0 : Fin (size + 3)) := cyclicSucc_last
    rw [polygonEdge, polygonEdge, last_succ, closing_succ] at slit
    have last_ne := cyclicSegmentSimple_polygonEdge_ne_zero
      (size_pos := by omega) simple lastPathIndex
    have closing_ne := cyclicSegmentSimple_polygonEdge_ne_zero
      (size_pos := by omega) simple closingIndex
    rw [polygonEdge, last_succ] at last_ne
    rw [polygonEdge, closing_succ] at closing_ne
    apply zero_not_mem_segment_of_turn_mem_slitPlane
    · simpa [lastEdge, lastPathIndex, closingIndex, cyclicNatPoint, Fin.last,
        Nat.mod_eq_of_lt] using last_ne
    · simpa [closingEdge, closingIndex, cyclicNatPoint, Fin.last,
        Nat.mod_eq_of_lt] using closing_ne
    · simpa [lastEdge, closingEdge, lastPathIndex, closingIndex, cyclicNatPoint,
        Fin.last, Nat.mod_eq_of_lt] using slit
  have firstSplit := principalTurn_triangle_split closing_zero_not
  have lastSplit := principalTurn_triangle_split last_zero_not
  rw [closing_first_sum] at firstSplit
  rw [last_closing_sum] at lastSplit
  have firstNegNeg := principalTurn_neg_neg closingEdge
    (cyclicNatPoint points 1 - cyclicNatPoint points (size + 2))
  have lastNegNegFirst := principalTurn_neg_neg lastEdge
    (cyclicNatPoint points 0 - cyclicNatPoint points (size + 1))
  have lastNegNegSecond := principalTurn_neg_neg
    (cyclicNatPoint points 0 - cyclicNatPoint points (size + 1)) closingEdge
  dsimp only [firstEdge, closingEdge, lastEdge] at firstSplit lastSplit
  dsimp only [closingEdge, lastEdge] at firstNegNeg lastNegNegFirst lastNegNegSecond
  simp only [neg_sub] at firstNegNeg lastNegNegFirst lastNegNegSecond
  linarith


lemma polygon_principalTurn_sum_eq_two_mul_first_fan {size : ℕ}
    (points : Fin (size + 3) → ℝ × ℝ) (simple : CyclicSegmentSimple points) :
    (∑ index, principalTurn (polygonEdge points index)
        (polygonEdge points (cyclicSucc index))) =
      2 * ((∑ j ∈ Finset.range (size + 1),
          principalTurn
            (cyclicNatPoint points (j + 1) - cyclicNatPoint points 0)
            (cyclicNatPoint points (j + 2) - cyclicNatPoint points 0)) +
        principalTurn
          (cyclicNatPoint points 0 - cyclicNatPoint points (size + 2))
          (cyclicNatPoint points 1 - cyclicNatPoint points 0)) := by
  have internalFans := polygon_internal_turns_eq_fans points simple
  have decomposition := polygon_principalTurn_sum_eq_internal_endpoints points
  have fanEndpoints :=
    polygon_first_fan_add_first_turn_eq_last_fan_add_last_turn points simple
  linarith



end Submission.PolygonRotation
