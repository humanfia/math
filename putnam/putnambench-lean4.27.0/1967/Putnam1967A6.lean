import Mathlib

open Nat Topology Filter

abbrev putnam_1967_a6_solution : ℕ := 8

noncomputable def putnam_1967_a6_cuts (m0 c0 m1 c1 : ℝ) : Finset ℝ :=
  insert 0 ((if m0 = 0 then ∅ else {-c0 / m0}) ∪ (if m1 = 0 then ∅ else {-c1 / m1}))

lemma putnam_1967_a6_cuts_card_le (m0 c0 m1 c1 : ℝ) :
    (putnam_1967_a6_cuts m0 c0 m1 c1).card ≤ 3 := by
  classical
  let A : Finset ℝ := if m0 = 0 then ∅ else {-c0 / m0}
  let B : Finset ℝ := if m1 = 0 then ∅ else {-c1 / m1}
  have hA : A.card ≤ 1 := by
    by_cases h0 : m0 = 0 <;> simp [A, h0]
  have hB : B.card ≤ 1 := by
    by_cases h1 : m1 = 0 <;> simp [B, h1]
  have hIns : (insert 0 (A ∪ B)).card ≤ (A ∪ B).card + 1 :=
    Finset.card_insert_le 0 (A ∪ B)
  have hUnion : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
  unfold putnam_1967_a6_cuts
  change (insert 0 (A ∪ B)).card ≤ 3
  omega

noncomputable def putnam_1967_a6_code (m0 c0 m1 c1 t : ℝ) : Fin 4 :=
  ⟨(putnam_1967_a6_cuts m0 c0 m1 c1).filter (fun r => r < t) |>.card, by
    have hfilter :=
      Finset.card_filter_le (putnam_1967_a6_cuts m0 c0 m1 c1) (fun r => r < t)
    have hcuts := putnam_1967_a6_cuts_card_le m0 c0 m1 c1
    omega⟩

lemma putnam_1967_a6_card_filter_lt_of_between (C : Finset ℝ) {u r t : ℝ}
    (hr : r ∈ C) (hur : u < r) (hrt : r < t) :
    (C.filter fun x => x < u).card < (C.filter fun x => x < t).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨r, by simp [hr, hrt], by simp [hur.not_gt]⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 (lt_trans hur hrt)⟩

lemma putnam_1967_a6_same_filter_count_same_side (C : Finset ℝ) {t u r : ℝ}
    (hr : r ∈ C) (htC : t ∉ C) (huC : u ∉ C)
    (hcnt : (C.filter fun x => x < t).card = (C.filter fun x => x < u).card) :
    (r < t ↔ r < u) ∧ (t < r ↔ u < r) := by
  have hrtu : r < t ↔ r < u := by
    constructor
    · intro hrt
      by_contra hnot
      have hur : u < r := by
        have hle : u ≤ r := le_of_not_gt hnot
        exact lt_of_le_of_ne hle (by intro h; exact huC (by simpa [h] using hr))
      have hlt := putnam_1967_a6_card_filter_lt_of_between C hr hur hrt
      rw [← hcnt] at hlt
      exact lt_irrefl _ hlt
    · intro hru
      by_contra hnot
      have htr : t < r := by
        have hle : t ≤ r := le_of_not_gt hnot
        exact lt_of_le_of_ne hle (by intro h; exact htC (by simpa [h] using hr))
      have hlt := putnam_1967_a6_card_filter_lt_of_between C hr htr hru
      rw [hcnt] at hlt
      exact lt_irrefl _ hlt
  refine ⟨hrtu, ?_⟩
  constructor
  · intro htr
    by_contra hnot
    have hru : r < u := by
      have hle : r ≤ u := le_of_not_gt hnot
      exact lt_of_le_of_ne hle (by intro h; exact huC (by simpa [← h] using hr))
    exact htr.not_gt (hrtu.mpr hru)
  · intro hur
    by_contra hnot
    have hrt : r < t := by
      have hle : r ≤ t := le_of_not_gt hnot
      exact lt_of_le_of_ne hle (by intro h; exact htC (by simpa [← h] using hr))
    exact hur.not_gt (hrtu.mp hrt)

lemma putnam_1967_a6_root_mem_cuts_left {m0 c0 m1 c1 : ℝ} (hm0 : m0 ≠ 0) :
    -c0 / m0 ∈ putnam_1967_a6_cuts m0 c0 m1 c1 := by
  classical
  unfold putnam_1967_a6_cuts
  simp [hm0]

lemma putnam_1967_a6_root_mem_cuts_right {m0 c0 m1 c1 : ℝ} (hm1 : m1 ≠ 0) :
    -c1 / m1 ∈ putnam_1967_a6_cuts m0 c0 m1 c1 := by
  classical
  unfold putnam_1967_a6_cuts
  simp [hm1]

lemma putnam_1967_a6_zero_mem_cuts (m0 c0 m1 c1 : ℝ) :
    0 ∈ putnam_1967_a6_cuts m0 c0 m1 c1 := by
  classical
  unfold putnam_1967_a6_cuts
  simp

lemma putnam_1967_a6_ne_root_of_affine_ne_zero {m c t : ℝ} (hm : m ≠ 0)
    (h : m * t + c ≠ 0) : t ≠ -c / m := by
  intro ht
  apply h
  rw [ht]
  field_simp [hm]
  ring

lemma putnam_1967_a6_not_mem_cuts_of_affine_ne_zero {m0 c0 m1 c1 t : ℝ}
    (ht0 : t ≠ 0) (h0 : m0 * t + c0 ≠ 0) (h1 : m1 * t + c1 ≠ 0) :
    t ∉ putnam_1967_a6_cuts m0 c0 m1 c1 := by
  classical
  unfold putnam_1967_a6_cuts
  by_cases hm0 : m0 = 0 <;> by_cases hm1 : m1 = 0 <;>
    simp [hm0, hm1, ht0, putnam_1967_a6_ne_root_of_affine_ne_zero, h0, h1]

lemma putnam_1967_a6_real_sign_eq_of_pos_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpos : (0 < x ↔ 0 < y)) : Real.sign x = Real.sign y := by
  by_cases hxpos : 0 < x
  · have hypos : 0 < y := hpos.mp hxpos
    rw [Real.sign_of_pos hxpos, Real.sign_of_pos hypos]
  · have hxneg : x < 0 := by
      have hxle : x ≤ 0 := le_of_not_gt hxpos
      exact lt_of_le_of_ne hxle hx
    have hypos_not : ¬ 0 < y := by
      intro hypos
      exact hxpos (hpos.mpr hypos)
    have hyneg : y < 0 := by
      have hyle : y ≤ 0 := le_of_not_gt hypos_not
      exact lt_of_le_of_ne hyle hy
    rw [Real.sign_of_neg hxneg, Real.sign_of_neg hyneg]

lemma putnam_1967_a6_neg_iff_of_ne_of_pos_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpos : (0 < x ↔ 0 < y)) : (x < 0 ↔ y < 0) := by
  constructor
  · intro hxneg
    have hxpos : ¬ 0 < x := not_lt_of_gt hxneg
    have hypos : ¬ 0 < y := fun hypos => hxpos (hpos.mpr hypos)
    have hyle : y ≤ 0 := le_of_not_gt hypos
    exact lt_of_le_of_ne hyle hy
  · intro hyneg
    have hypos : ¬ 0 < y := not_lt_of_gt hyneg
    have hxpos : ¬ 0 < x := fun hxpos => hypos (hpos.mp hxpos)
    have hxle : x ≤ 0 := le_of_not_gt hxpos
    exact lt_of_le_of_ne hxle hx

lemma putnam_1967_a6_mul_pos_congr_of_pos_iff {p q r s : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hp_pos : (0 < p ↔ 0 < r)) (hq_pos : (0 < q ↔ 0 < s)) :
    (0 < p * q ↔ 0 < r * s) := by
  have hp_neg := putnam_1967_a6_neg_iff_of_ne_of_pos_iff hp hr hp_pos
  have hq_neg := putnam_1967_a6_neg_iff_of_ne_of_pos_iff hq hs hq_pos
  rw [mul_pos_iff, mul_pos_iff]
  tauto

lemma putnam_1967_a6_mul_neg_congr_of_pos_iff {p q r s : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hp_pos : (0 < p ↔ 0 < r)) (hq_pos : (0 < q ↔ 0 < s)) :
    (p * q < 0 ↔ r * s < 0) := by
  have hp_neg := putnam_1967_a6_neg_iff_of_ne_of_pos_iff hp hr hp_pos
  have hq_neg := putnam_1967_a6_neg_iff_of_ne_of_pos_iff hq hs hq_pos
  rw [mul_neg_iff, mul_neg_iff]
  tauto

lemma putnam_1967_a6_pos_iff_mul_neg_of_neg_left {d x : ℝ} (hdneg : d < 0) :
    (0 < x ↔ d * x < 0) := by
  rw [mul_neg_iff]
  constructor
  · intro hx
    exact Or.inr ⟨hdneg, hx⟩
  · intro h
    rcases h with ⟨hdpos, _⟩ | ⟨_, hxpos⟩
    · linarith
    · exact hxpos

lemma putnam_1967_a6_pos_iff_of_scaled_products {d x y p q r s : ℝ}
    (hd : d ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : d * x = p * q) (hy : d * y = r * s)
    (hp_pos : (0 < p ↔ 0 < r)) (hq_pos : (0 < q ↔ 0 < s)) :
    (0 < x ↔ 0 < y) := by
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · constructor
    · intro hxpos
      have hdxneg : d * x < 0 := (putnam_1967_a6_pos_iff_mul_neg_of_neg_left hdneg).mp hxpos
      have hpqneg : p * q < 0 := by rwa [hx] at hdxneg
      have hrsneg : r * s < 0 :=
        (putnam_1967_a6_mul_neg_congr_of_pos_iff hp hq hr hs hp_pos hq_pos).mp hpqneg
      have hdyneg : d * y < 0 := by rwa [hy]
      exact (putnam_1967_a6_pos_iff_mul_neg_of_neg_left hdneg).mpr hdyneg
    · intro hypos
      have hdyneg : d * y < 0 := (putnam_1967_a6_pos_iff_mul_neg_of_neg_left hdneg).mp hypos
      have hrsneg : r * s < 0 := by rwa [hy] at hdyneg
      have hpqneg : p * q < 0 :=
        (putnam_1967_a6_mul_neg_congr_of_pos_iff hp hq hr hs hp_pos hq_pos).mpr hrsneg
      have hdxneg : d * x < 0 := by rwa [hx]
      exact (putnam_1967_a6_pos_iff_mul_neg_of_neg_left hdneg).mpr hdxneg
  · constructor
    · intro hxpos
      have hdxpos : 0 < d * x := (mul_pos_iff_of_pos_left hdpos).mpr hxpos
      have hpqpos : 0 < p * q := by rwa [hx] at hdxpos
      have hrspos : 0 < r * s :=
        (putnam_1967_a6_mul_pos_congr_of_pos_iff hp hq hr hs hp_pos hq_pos).mp hpqpos
      have hdypos : 0 < d * y := by rwa [hy]
      exact (mul_pos_iff_of_pos_left hdpos).mp hdypos
    · intro hypos
      have hdypos : 0 < d * y := (mul_pos_iff_of_pos_left hdpos).mpr hypos
      have hrspos : 0 < r * s := by rwa [hy] at hdypos
      have hpqpos : 0 < p * q :=
        (putnam_1967_a6_mul_pos_congr_of_pos_iff hp hq hr hs hp_pos hq_pos).mpr hrspos
      have hdxpos : 0 < d * x := by rwa [hx]
      exact (mul_pos_iff_of_pos_left hdpos).mp hdxpos

lemma putnam_1967_a6_affine_pos_iff_root_lt {m c t : ℝ} (hm : m ≠ 0) (hmpos : 0 < m) :
    (0 < m * t + c ↔ -c / m < t) := by
  have hrewrite : m * t + c = m * (t - (-c / m)) := by
    field_simp [hm]
    ring
  rw [hrewrite, mul_pos_iff_of_pos_left hmpos, sub_pos]

lemma putnam_1967_a6_affine_pos_iff_lt_root {m c t : ℝ} (hm : m ≠ 0) (hmneg : m < 0) :
    (0 < m * t + c ↔ t < -c / m) := by
  have hmpos : 0 < -m := by linarith
  have hrewrite : m * t + c = (-m) * ((-c / m) - t) := by
    field_simp [hm]
    ring
  rw [hrewrite, mul_pos_iff_of_pos_left hmpos, sub_pos]

lemma putnam_1967_a6_affine_pos_congr_of_same_side {m c t u : ℝ} (hm : m ≠ 0)
    (hroot : (-c / m < t ↔ -c / m < u))
    (hroot' : (t < -c / m ↔ u < -c / m)) :
    (0 < m * t + c ↔ 0 < m * u + c) := by
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · rw [putnam_1967_a6_affine_pos_iff_lt_root hm hmneg,
      putnam_1967_a6_affine_pos_iff_lt_root hm hmneg]
    exact hroot'
  · rw [putnam_1967_a6_affine_pos_iff_root_lt hm hmpos,
      putnam_1967_a6_affine_pos_iff_root_lt hm hmpos]
    exact hroot

lemma putnam_1967_a6_pos_iff_of_decide_eq {x y : ℝ}
    (h : decide (0 < x) = decide (0 < y)) : (0 < x ↔ 0 < y) := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp [hx, hy] at h ⊢

lemma putnam_1967_a6_solve0 (a b x : Fin 4 → ℝ)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 0 * b 1 - a 1 * b 0) * x 0 =
      (a 1 * b 2 - a 2 * b 1) * x 2 + (a 1 * b 3 - a 3 * b 1) * x 3 := by
  rw [Fin.sum_univ_four] at hA hB
  linear_combination (b 1) * hA - (a 1) * hB

lemma putnam_1967_a6_solve1 (a b x : Fin 4 → ℝ)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 0 * b 1 - a 1 * b 0) * x 1 =
      (a 2 * b 0 - a 0 * b 2) * x 2 + (a 3 * b 0 - a 0 * b 3) * x 3 := by
  rw [Fin.sum_univ_four] at hA hB
  linear_combination (a 0) * hB - (b 0) * hA

lemma putnam_1967_a6_affine0_eq (a b x : Fin 4 → ℝ)
    (hx3 : x 3 ≠ 0)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 0 * b 1 - a 1 * b 0) * x 0 =
      x 3 * ((a 1 * b 2 - a 2 * b 1) * (x 2 / x 3) + (a 1 * b 3 - a 3 * b 1)) := by
  calc
    (a 0 * b 1 - a 1 * b 0) * x 0 =
        (a 1 * b 2 - a 2 * b 1) * x 2 + (a 1 * b 3 - a 3 * b 1) * x 3 :=
      putnam_1967_a6_solve0 a b x hA hB
    _ = x 3 * ((a 1 * b 2 - a 2 * b 1) * (x 2 / x 3) + (a 1 * b 3 - a 3 * b 1)) := by
      field_simp [hx3]

lemma putnam_1967_a6_affine1_eq (a b x : Fin 4 → ℝ)
    (hx3 : x 3 ≠ 0)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 0 * b 1 - a 1 * b 0) * x 1 =
      x 3 * ((a 2 * b 0 - a 0 * b 2) * (x 2 / x 3) + (a 3 * b 0 - a 0 * b 3)) := by
  calc
    (a 0 * b 1 - a 1 * b 0) * x 1 =
        (a 2 * b 0 - a 0 * b 2) * x 2 + (a 3 * b 0 - a 0 * b 3) * x 3 :=
      putnam_1967_a6_solve1 a b x hA hB
    _ = x 3 * ((a 2 * b 0 - a 0 * b 2) * (x 2 / x 3) + (a 3 * b 0 - a 0 * b 3)) := by
      field_simp [hx3]

lemma putnam_1967_a6_affine0_ne (a b x : Fin 4 → ℝ)
    (hD : a 0 * b 1 - a 1 * b 0 ≠ 0)
    (hx0 : x 0 ≠ 0) (hx3 : x 3 ≠ 0)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 1 * b 2 - a 2 * b 1) * (x 2 / x 3) + (a 1 * b 3 - a 3 * b 1) ≠ 0 := by
  intro hzero
  have hmul := putnam_1967_a6_affine0_eq a b x hx3 hA hB
  have hzeroD : (a 0 * b 1 - a 1 * b 0) * x 0 = 0 := by
    rw [hmul, hzero, mul_zero]
  exact mul_ne_zero hD hx0 hzeroD

lemma putnam_1967_a6_affine1_ne (a b x : Fin 4 → ℝ)
    (hD : a 0 * b 1 - a 1 * b 0 ≠ 0)
    (hx1 : x 1 ≠ 0) (hx3 : x 3 ≠ 0)
    (hA : (∑ i : Fin 4, a i * x i) = 0)
    (hB : (∑ i : Fin 4, b i * x i) = 0) :
    (a 2 * b 0 - a 0 * b 2) * (x 2 / x 3) + (a 3 * b 0 - a 0 * b 3) ≠ 0 := by
  intro hzero
  have hmul := putnam_1967_a6_affine1_eq a b x hx3 hA hB
  have hzeroD : (a 0 * b 1 - a 1 * b 0) * x 1 = 0 := by
    rw [hmul, hzero, mul_zero]
  exact mul_ne_zero hD hx1 hzeroD

lemma putnam_1967_a6_upper_encard (a b : Fin 4 → ℝ)
    (hD : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    ({s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}.encard) ≤ (8 : ℕ∞) := by
  classical
  let S : Set (Fin 4 → ℝ) := {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}
  let D : ℝ := a 0 * b 1 - a 1 * b 0
  let m0 : ℝ := a 1 * b 2 - a 2 * b 1
  let c0 : ℝ := a 1 * b 3 - a 3 * b 1
  let m1 : ℝ := a 2 * b 0 - a 0 * b 2
  let c1 : ℝ := a 3 * b 0 - a 0 * b 3
  let codeMap : S → Bool × Fin 4 := fun p =>
    let x : Fin 4 → ℝ := Classical.choose p.property
    (decide (0 < x 3), putnam_1967_a6_code m0 c0 m1 c1 (x 2 / x 3))
  have hD' : D ≠ 0 := by simpa [D] using hD
  have hinj : Function.Injective codeMap := by
    intro p q hpq
    let x : Fin 4 → ℝ := Classical.choose p.property
    let y : Fin 4 → ℝ := Classical.choose q.property
    have hxspec := Classical.choose_spec p.property
    have hyspec := Classical.choose_spec q.property
    rcases hxspec with ⟨hxne, hxA, hxB, hxsign⟩
    rcases hyspec with ⟨hyne, hyA, hyB, hysign⟩
    have hxne' : ∀ i : Fin 4, x i ≠ 0 := by simpa [x] using hxne
    have hyne' : ∀ i : Fin 4, y i ≠ 0 := by simpa [y] using hyne
    have hxA' : (∑ i : Fin 4, a i * x i) = 0 := by simpa [x] using hxA
    have hxB' : (∑ i : Fin 4, b i * x i) = 0 := by simpa [x] using hxB
    have hyA' : (∑ i : Fin 4, a i * y i) = 0 := by simpa [y] using hyA
    have hyB' : (∑ i : Fin 4, b i * y i) = 0 := by simpa [y] using hyB
    have hxsign' : ∀ i : Fin 4, p.val i = Real.sign (x i) := by simpa [x] using hxsign
    have hysign' : ∀ i : Fin 4, q.val i = Real.sign (y i) := by simpa [y] using hysign
    let tx : ℝ := x 2 / x 3
    let ty : ℝ := y 2 / y 3
    have hpair : (decide (0 < x 3), putnam_1967_a6_code m0 c0 m1 c1 tx) =
        (decide (0 < y 3), putnam_1967_a6_code m0 c0 m1 c1 ty) := by
      simpa [codeMap, x, y, tx, ty] using hpq
    have hbit : decide (0 < x 3) = decide (0 < y 3) := congrArg Prod.fst hpair
    have hcode : putnam_1967_a6_code m0 c0 m1 c1 tx =
        putnam_1967_a6_code m0 c0 m1 c1 ty := congrArg Prod.snd hpair
    have h3pos : 0 < x 3 ↔ 0 < y 3 := putnam_1967_a6_pos_iff_of_decide_eq hbit
    have hsign3 : Real.sign (x 3) = Real.sign (y 3) :=
      putnam_1967_a6_real_sign_eq_of_pos_iff (hxne' 3) (hyne' 3) h3pos
    have htx0 : tx ≠ 0 := div_ne_zero (hxne' 2) (hxne' 3)
    have hty0 : ty ≠ 0 := div_ne_zero (hyne' 2) (hyne' 3)
    have hxaff0 : m0 * tx + c0 ≠ 0 := by
      simpa [m0, c0, tx] using
        putnam_1967_a6_affine0_ne a b x hD (hxne' 0) (hxne' 3) hxA' hxB'
    have hxaff1 : m1 * tx + c1 ≠ 0 := by
      simpa [m1, c1, tx] using
        putnam_1967_a6_affine1_ne a b x hD (hxne' 1) (hxne' 3) hxA' hxB'
    have hyaff0 : m0 * ty + c0 ≠ 0 := by
      simpa [m0, c0, ty] using
        putnam_1967_a6_affine0_ne a b y hD (hyne' 0) (hyne' 3) hyA' hyB'
    have hyaff1 : m1 * ty + c1 ≠ 0 := by
      simpa [m1, c1, ty] using
        putnam_1967_a6_affine1_ne a b y hD (hyne' 1) (hyne' 3) hyA' hyB'
    have htxC : tx ∉ putnam_1967_a6_cuts m0 c0 m1 c1 :=
      putnam_1967_a6_not_mem_cuts_of_affine_ne_zero htx0 hxaff0 hxaff1
    have htyC : ty ∉ putnam_1967_a6_cuts m0 c0 m1 c1 :=
      putnam_1967_a6_not_mem_cuts_of_affine_ne_zero hty0 hyaff0 hyaff1
    have hcnt : ((putnam_1967_a6_cuts m0 c0 m1 c1).filter fun r => r < tx).card =
        ((putnam_1967_a6_cuts m0 c0 m1 c1).filter fun r => r < ty).card := by
      have hval := congrArg Fin.val hcode
      simpa [putnam_1967_a6_code] using hval
    have hzeroSides := putnam_1967_a6_same_filter_count_same_side
      (putnam_1967_a6_cuts m0 c0 m1 c1)
      (putnam_1967_a6_zero_mem_cuts m0 c0 m1 c1) htxC htyC hcnt
    have htpos : 0 < tx ↔ 0 < ty := hzeroSides.1
    have hx2eq : (1 : ℝ) * x 2 = x 3 * tx := by
      change (1 : ℝ) * x 2 = x 3 * (x 2 / x 3)
      field_simp [hxne' 3]
    have hy2eq : (1 : ℝ) * y 2 = y 3 * ty := by
      change (1 : ℝ) * y 2 = y 3 * (y 2 / y 3)
      field_simp [hyne' 3]
    have h2pos : 0 < x 2 ↔ 0 < y 2 :=
      putnam_1967_a6_pos_iff_of_scaled_products (by norm_num : (1 : ℝ) ≠ 0)
        (hxne' 3) htx0 (hyne' 3) hty0 hx2eq hy2eq h3pos htpos
    have hsign2 : Real.sign (x 2) = Real.sign (y 2) :=
      putnam_1967_a6_real_sign_eq_of_pos_iff (hxne' 2) (hyne' 2) h2pos
    have haff0pos : 0 < m0 * tx + c0 ↔ 0 < m0 * ty + c0 := by
      by_cases hm0 : m0 = 0
      · simp [hm0]
      · have hsides := putnam_1967_a6_same_filter_count_same_side
          (putnam_1967_a6_cuts m0 c0 m1 c1)
          (putnam_1967_a6_root_mem_cuts_left (m1 := m1) (c1 := c1) hm0) htxC htyC hcnt
        exact putnam_1967_a6_affine_pos_congr_of_same_side hm0 hsides.1 hsides.2
    have haff1pos : 0 < m1 * tx + c1 ↔ 0 < m1 * ty + c1 := by
      by_cases hm1 : m1 = 0
      · simp [hm1]
      · have hsides := putnam_1967_a6_same_filter_count_same_side
          (putnam_1967_a6_cuts m0 c0 m1 c1)
          (putnam_1967_a6_root_mem_cuts_right (m0 := m0) (c0 := c0) hm1) htxC htyC hcnt
        exact putnam_1967_a6_affine_pos_congr_of_same_side hm1 hsides.1 hsides.2
    have hx0eq : D * x 0 = x 3 * (m0 * tx + c0) := by
      simpa [D, m0, c0, tx] using putnam_1967_a6_affine0_eq a b x (hxne' 3) hxA' hxB'
    have hy0eq : D * y 0 = y 3 * (m0 * ty + c0) := by
      simpa [D, m0, c0, ty] using putnam_1967_a6_affine0_eq a b y (hyne' 3) hyA' hyB'
    have hx1eq : D * x 1 = x 3 * (m1 * tx + c1) := by
      simpa [D, m1, c1, tx] using putnam_1967_a6_affine1_eq a b x (hxne' 3) hxA' hxB'
    have hy1eq : D * y 1 = y 3 * (m1 * ty + c1) := by
      simpa [D, m1, c1, ty] using putnam_1967_a6_affine1_eq a b y (hyne' 3) hyA' hyB'
    have h0pos : 0 < x 0 ↔ 0 < y 0 :=
      putnam_1967_a6_pos_iff_of_scaled_products hD' (hxne' 3) hxaff0 (hyne' 3) hyaff0
        hx0eq hy0eq h3pos haff0pos
    have h1pos : 0 < x 1 ↔ 0 < y 1 :=
      putnam_1967_a6_pos_iff_of_scaled_products hD' (hxne' 3) hxaff1 (hyne' 3) hyaff1
        hx1eq hy1eq h3pos haff1pos
    have hsign0 : Real.sign (x 0) = Real.sign (y 0) :=
      putnam_1967_a6_real_sign_eq_of_pos_iff (hxne' 0) (hyne' 0) h0pos
    have hsign1 : Real.sign (x 1) = Real.sign (y 1) :=
      putnam_1967_a6_real_sign_eq_of_pos_iff (hxne' 1) (hyne' 1) h1pos
    apply Subtype.ext
    funext i
    fin_cases i
    · calc
        p.val 0 = Real.sign (x 0) := hxsign' 0
        _ = Real.sign (y 0) := hsign0
        _ = q.val 0 := (hysign' 0).symm
    · calc
        p.val 1 = Real.sign (x 1) := hxsign' 1
        _ = Real.sign (y 1) := hsign1
        _ = q.val 1 := (hysign' 1).symm
    · calc
        p.val 2 = Real.sign (x 2) := hxsign' 2
        _ = Real.sign (y 2) := hsign2
        _ = q.val 2 := (hysign' 2).symm
    · calc
        p.val 3 = Real.sign (x 3) := hxsign' 3
        _ = Real.sign (y 3) := hsign3
        _ = q.val 3 := (hysign' 3).symm
  have hcard := ENat.card_le_card_of_injective hinj
  have hcard' : S.encard ≤ (8 : ℕ∞) := by
    simpa [S] using hcard
  simpa [S]

noncomputable def putnam_1967_a6_exampleA : Fin 4 → ℝ := ![-1, -1, 1, 0]

noncomputable def putnam_1967_a6_exampleB : Fin 4 → ℝ := ![-1, 1, 0, 1]

noncomputable def putnam_1967_a6_exampleX : Fin 8 → Fin 4 → ℝ := ![
  ![1, 2, 3, -1],
  ![2, 1, 3, 1],
  ![2, -1, 1, 3],
  ![1, -2, -1, 3],
  ![-1, -2, -3, 1],
  ![-2, -1, -3, -1],
  ![-2, 1, -1, -3],
  ![-1, 2, 1, -3]
]

noncomputable def putnam_1967_a6_exampleS : Fin 8 → Fin 4 → ℝ := ![
  ![1, 1, 1, -1],
  ![1, 1, 1, 1],
  ![1, -1, 1, 1],
  ![1, -1, -1, 1],
  ![-1, -1, -1, 1],
  ![-1, -1, -1, -1],
  ![-1, 1, -1, -1],
  ![-1, 1, 1, -1]
]

lemma putnam_1967_a6_exampleX_spec (k : Fin 8) :
    (∀ i : Fin 4, putnam_1967_a6_exampleX k i ≠ 0) ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleA i * putnam_1967_a6_exampleX k i) = 0 ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleB i * putnam_1967_a6_exampleX k i) = 0 := by
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
    | intro i
      fin_cases i <;> norm_num [putnam_1967_a6_exampleX]
    | simp [putnam_1967_a6_exampleA, putnam_1967_a6_exampleB,
        putnam_1967_a6_exampleX, Fin.sum_univ_four]
      norm_num

lemma putnam_1967_a6_example_sign (k : Fin 8) :
    (fun i : Fin 4 => Real.sign (putnam_1967_a6_exampleX k i)) =
      putnam_1967_a6_exampleS k := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [putnam_1967_a6_exampleX, putnam_1967_a6_exampleS, Real.sign]

lemma putnam_1967_a6_exampleS_injective : Function.Injective putnam_1967_a6_exampleS := by
  intro k l h
  fin_cases k <;> fin_cases l <;>
    first
    | rfl
    | exfalso
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      norm_num [putnam_1967_a6_exampleS] at *

lemma putnam_1967_a6_example_lower :
    ({s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleA i * x i) = 0 ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleB i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}.encard) ≥ (8 : ℕ∞) := by
  classical
  let S : Set (Fin 4 → ℝ) := {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleA i * x i) = 0 ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleB i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}
  let emb : Fin 8 → S := fun k =>
    ⟨putnam_1967_a6_exampleS k, by
      rcases putnam_1967_a6_exampleX_spec k with ⟨hne, hA, hB⟩
      refine ⟨putnam_1967_a6_exampleX k, hne, hA, hB, ?_⟩
      intro i
      exact (congrFun (putnam_1967_a6_example_sign k) i).symm⟩
  have hinj : Function.Injective emb := by
    intro k l h
    apply putnam_1967_a6_exampleS_injective
    exact congrArg Subtype.val h
  have hcard := ENat.card_le_card_of_injective hinj
  have hlower : (8 : ℕ∞) ≤ S.encard := by
    simpa [S] using hcard
  simpa [S] using hlower

lemma putnam_1967_a6_example_encard :
    ({s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleA i * x i) = 0 ∧
      (∑ i : Fin 4, putnam_1967_a6_exampleB i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}.encard) = (8 : ℕ∞) := by
  apply le_antisymm
  · apply putnam_1967_a6_upper_encard
    norm_num [putnam_1967_a6_exampleA, putnam_1967_a6_exampleB]
  · exact putnam_1967_a6_example_lower

/--
Given real numbers $\{a_i\}$ and $\{b_i\}$, ($i=1,2,3,4$), such that $a_1b_2-a_2b_1 \neq 0$. Consider the set of all solutions $(x_1,x_2,x_3,x_4)$ of the simultaneous equations $a_1x_1+a_2x_2+a_3x_3+a_4x_4=0$ and $b_1x_1+b_2x_2+b_3x_3+b_4x_4=0$, for which no $x_i$ ($i=1,2,3,4$) is zero. Each such solution generates a $4$-tuple of plus and minus signs $(\text{signum }x_1,\text{signum }x_2,\text{signum }x_3,\text{signum }x_4)$. Determine, with a proof, the maximum number of distinct $4$-tuples possible.
-/
theorem putnam_1967_a6
(abneq0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop)
(habneq0 : abneq0 = (fun a b : Fin 4 → ℝ => a 0 * b 1 - a 1 * b 0 ≠ 0))
(numtuples : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℕ)
(hnumtuples : ∀ a b : Fin 4 → ℝ, numtuples a b = {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧ (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧ (∀ i : Fin 4, s i = Real.sign (x i))}.encard)
: (∃ a b : Fin 4 → ℝ, abneq0 a b ∧ numtuples a b = putnam_1967_a6_solution) ∧ (∀ a b : Fin 4 → ℝ, abneq0 a b → numtuples a b ≤ putnam_1967_a6_solution) := by
  constructor
  · refine ⟨putnam_1967_a6_exampleA, putnam_1967_a6_exampleB, ?_, ?_⟩
    · rw [habneq0]
      norm_num [putnam_1967_a6_exampleA, putnam_1967_a6_exampleB]
    · apply ENat.coe_inj.mp
      rw [hnumtuples putnam_1967_a6_exampleA putnam_1967_a6_exampleB]
      exact putnam_1967_a6_example_encard
  · intro a b hab
    have hD : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
      simpa [habneq0] using hab
    have hcast : (numtuples a b : ℕ∞) ≤ (8 : ℕ∞) := by
      rw [hnumtuples a b]
      exact putnam_1967_a6_upper_encard a b hD
    exact ENat.coe_le_coe.mp hcast
