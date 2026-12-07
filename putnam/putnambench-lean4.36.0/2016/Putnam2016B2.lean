import Mathlib

open Classical Polynomial Filter Topology Real Set Nat List

noncomputable abbrev putnam_2016_b2_solution : ℝ × ℝ := (3 / 4, 4 / 3)
-- (3 / 4, 4 / 3)

private def putnam_2016_b2_gapLeft (w : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (Nat.sqrt w)).image fun d => ((w ^ 2 + d ^ 2 : ℕ) : ℤ)

private def putnam_2016_b2_gapRight (w : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (Nat.sqrt w)).image fun d => (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ)

private def putnam_2016_b2_gapSet (w : ℕ) : Finset ℤ :=
  {((w ^ 2 : ℕ) : ℤ)} ∪ putnam_2016_b2_gapLeft w ∪ putnam_2016_b2_gapRight w

private lemma putnam_2016_b2_sq_inj_on_nat {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b :=
  Nat.pow_left_injective (by norm_num : 2 ≠ 0) h

private lemma putnam_2016_b2_gapLeft_card (w : ℕ) :
    (putnam_2016_b2_gapLeft w).card = Nat.sqrt w := by
  unfold putnam_2016_b2_gapLeft
  rw [Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro a ha b hb h
    apply putnam_2016_b2_sq_inj_on_nat
    have hnat : w ^ 2 + a ^ 2 = w ^ 2 + b ^ 2 := Int.ofNat.inj h
    exact Nat.add_left_cancel hnat

private lemma putnam_2016_b2_gapRight_card (w : ℕ) :
    (putnam_2016_b2_gapRight w).card = Nat.sqrt w := by
  unfold putnam_2016_b2_gapRight
  rw [Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro a ha b hb h
    have ha_le : a ^ 2 ≤ (w + 1) ^ 2 := by
      have hasqrt : a ≤ Nat.sqrt w := (Finset.mem_Icc.mp ha).2
      have hsqrt_le : Nat.sqrt w ≤ w := Nat.sqrt_le_self w
      exact pow_le_pow_left₀ (Nat.zero_le _) (le_trans hasqrt (le_trans hsqrt_le (Nat.le_succ w))) 2
    have hb_le : b ^ 2 ≤ (w + 1) ^ 2 := by
      have hbsqrt : b ≤ Nat.sqrt w := (Finset.mem_Icc.mp hb).2
      have hsqrt_le : Nat.sqrt w ≤ w := Nat.sqrt_le_self w
      exact pow_le_pow_left₀ (Nat.zero_le _) (le_trans hbsqrt (le_trans hsqrt_le (Nat.le_succ w))) 2
    have hnat : (w + 1) ^ 2 - a ^ 2 = (w + 1) ^ 2 - b ^ 2 := Int.ofNat.inj h
    apply putnam_2016_b2_sq_inj_on_nat
    omega

private lemma putnam_2016_b2_gap_disjoint_square_left (w : ℕ) :
    Disjoint ({((w ^ 2 : ℕ) : ℤ)} : Finset ℤ) (putnam_2016_b2_gapLeft w) := by
  rw [Finset.disjoint_left]
  intro x hx hxl
  simp only [Finset.mem_singleton] at hx
  rcases Finset.mem_image.mp hxl with ⟨d, hd, rfl⟩
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hgt : (w ^ 2 : ℕ) < w ^ 2 + d ^ 2 := by
    exact Nat.lt_add_of_pos_right (pow_pos hdpos 2)
  have hgtz : ((w ^ 2 : ℕ) : ℤ) < ((w ^ 2 + d ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hgt
  exact (ne_of_gt hgtz) hx

private lemma putnam_2016_b2_gap_disjoint_square_right {w : ℕ} (hw : 1 ≤ w) :
    Disjoint ({((w ^ 2 : ℕ) : ℤ)} : Finset ℤ) (putnam_2016_b2_gapRight w) := by
  rw [Finset.disjoint_left]
  intro x hx hxr
  simp only [Finset.mem_singleton] at hx
  rcases Finset.mem_image.mp hxr with ⟨d, hd, rfl⟩
  have hdle : d ^ 2 ≤ w := by
    exact (Nat.le_sqrt'.mp (Finset.mem_Icc.mp hd).2)
  have hgt : w ^ 2 < (w + 1) ^ 2 - d ^ 2 := by
    have hcalc : w ^ 2 + d ^ 2 < (w + 1) ^ 2 := by
      nlinarith
    exact Nat.lt_sub_of_add_lt hcalc
  have hgtz : ((w ^ 2 : ℕ) : ℤ) < (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hgt
  exact (ne_of_gt hgtz) hx

private lemma putnam_2016_b2_gap_disjoint_left_right (w : ℕ) :
    Disjoint (putnam_2016_b2_gapLeft w) (putnam_2016_b2_gapRight w) := by
  rw [Finset.disjoint_left]
  intro x hxl hxr
  rcases Finset.mem_image.mp hxl with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hxr with ⟨b, hb, heq⟩
  have hale : a ^ 2 ≤ w := Nat.le_sqrt'.mp (Finset.mem_Icc.mp ha).2
  have hble : b ^ 2 ≤ w := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hb).2
  have hleft_le : w ^ 2 + a ^ 2 ≤ w ^ 2 + w := Nat.add_le_add_left hale _
  have hright_gt : w ^ 2 + w < (w + 1) ^ 2 - b ^ 2 := by
    have hcalc : w ^ 2 + w + b ^ 2 < (w + 1) ^ 2 := by
      nlinarith
    exact Nat.lt_sub_of_add_lt hcalc
  have hlt : w ^ 2 + a ^ 2 < (w + 1) ^ 2 - b ^ 2 :=
    lt_of_le_of_lt hleft_le hright_gt
  have hltz : ((w ^ 2 + a ^ 2 : ℕ) : ℤ) <
      (((w + 1) ^ 2 - b ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hlt
  exact (ne_of_gt hltz) heq

private lemma putnam_2016_b2_gapSet_card {w : ℕ} (hw : 1 ≤ w) :
    (putnam_2016_b2_gapSet w).card = 1 + 2 * Nat.sqrt w := by
  unfold putnam_2016_b2_gapSet
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_union_of_disjoint]
    · simp [putnam_2016_b2_gapLeft_card, putnam_2016_b2_gapRight_card, two_mul]
      omega
    · exact putnam_2016_b2_gap_disjoint_square_left w
  · rw [Finset.disjoint_union_left]
    exact ⟨putnam_2016_b2_gap_disjoint_square_right hw,
      putnam_2016_b2_gap_disjoint_left_right w⟩

private lemma putnam_2016_b2_sum_poly (q : ℕ) :
    6 * (∑ r ∈ Finset.range q, ((r : ℝ) * (2 * (r : ℝ) + 1))) =
      (q : ℝ) * ((q : ℝ) - 1) * (4 * (q : ℝ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      norm_num [Nat.cast_add]
      ring

private lemma putnam_2016_b2_left_squarish
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    {w d : ℕ} (hdle : d ^ 2 ≤ w) :
    squarish ((w ^ 2 + d ^ 2 : ℕ) : ℤ) := by
  rw [hsquarish]
  right
  refine ⟨(w : ℤ), ?_, ?_⟩
  · have habs : |(((w ^ 2 + d ^ 2 : ℕ) : ℤ) - (w : ℤ) ^ 2)| = ((d ^ 2 : ℕ) : ℤ) := by
      have hn : ((w ^ 2 + d ^ 2 : ℕ) : ℤ) = (w : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
        norm_num [Nat.cast_pow]
      rw [hn]
      ring_nf
      exact abs_of_nonneg (sq_nonneg (d : ℤ))
    rw [habs]
    exact ⟨(d : ℤ), by norm_num [Nat.cast_pow]; ring⟩
  · intro v
    have hleft : |(((w ^ 2 + d ^ 2 : ℕ) : ℤ) - (w : ℤ) ^ 2)| = ((d ^ 2 : ℕ) : ℤ) := by
      have hn : ((w ^ 2 + d ^ 2 : ℕ) : ℤ) = (w : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
        norm_num [Nat.cast_pow]
      rw [hn]
      ring_nf
      exact abs_of_nonneg (sq_nonneg (d : ℤ))
    rw [hleft]
    rw [show ((d ^ 2 : ℕ) : ℤ) = (d : ℤ) ^ 2 by norm_num [Nat.cast_pow]]
    have hn : ((w ^ 2 + d ^ 2 : ℕ) : ℤ) = (w : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
      norm_num [Nat.cast_pow]
    by_cases hv : v ≤ w
    · have hv2 : (v : ℤ) ^ 2 ≤ (w : ℤ) ^ 2 := by
        exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le v) hv 2)
      have hnonneg : (0 : ℤ) ≤ ((w ^ 2 + d ^ 2 : ℕ) : ℤ) - (v : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (d : ℤ)]
      rw [abs_of_nonneg hnonneg]
      nlinarith [sq_nonneg (d : ℤ)]
    · have hvge : w + 1 ≤ v := Nat.succ_le_of_lt (lt_of_not_ge hv)
      have hv2 : ((w + 1 : ℕ) : ℤ) ^ 2 ≤ (v : ℤ) ^ 2 := by
        exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le (w + 1)) hvge 2)
      have hnonpos : ((w ^ 2 + d ^ 2 : ℕ) : ℤ) - (v : ℤ) ^ 2 ≤ 0 := by
        have hdlez : (d : ℤ) ^ 2 ≤ (w : ℤ) := by exact_mod_cast hdle
        nlinarith
      rw [abs_of_nonpos hnonpos]
      have hdlez : (d : ℤ) ^ 2 ≤ (w : ℤ) := by exact_mod_cast hdle
      nlinarith

private lemma putnam_2016_b2_right_squarish
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    {w d : ℕ} (hdle : d ^ 2 ≤ w) :
    squarish (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) := by
  rw [hsquarish]
  right
  refine ⟨((w + 1 : ℕ) : ℤ), ?_, ?_⟩
  · have hsuble : d ^ 2 ≤ (w + 1) ^ 2 := by nlinarith
    have hn : (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) =
        ((w + 1 : ℕ) : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
      rw [Nat.cast_sub hsuble]
      norm_num [Nat.cast_pow]
    have habs : |((((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) -
        ((w + 1 : ℕ) : ℤ) ^ 2)| = ((d ^ 2 : ℕ) : ℤ) := by
      rw [hn]
      ring_nf
      rw [abs_neg, show ((d ^ 2 : ℕ) : ℤ) = (d : ℤ) ^ 2 by norm_num [Nat.cast_pow]]
      exact abs_of_nonneg (sq_nonneg (d : ℤ))
    rw [habs]
    exact ⟨(d : ℤ), by norm_num [Nat.cast_pow]; ring⟩
  · intro v
    have hsuble : d ^ 2 ≤ (w + 1) ^ 2 := by nlinarith
    have hn : (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) =
        ((w + 1 : ℕ) : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
      rw [Nat.cast_sub hsuble]
      norm_num [Nat.cast_pow]
    have hright : |((((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) -
        ((w + 1 : ℕ) : ℤ) ^ 2)| = ((d ^ 2 : ℕ) : ℤ) := by
      rw [hn]
      ring_nf
      rw [abs_neg, show ((d ^ 2 : ℕ) : ℤ) = (d : ℤ) ^ 2 by norm_num [Nat.cast_pow]]
      exact abs_of_nonneg (sq_nonneg (d : ℤ))
    rw [hright]
    rw [show ((d ^ 2 : ℕ) : ℤ) = (d : ℤ) ^ 2 by norm_num [Nat.cast_pow]]
    by_cases hv : v ≤ w
    · have hv2 : (v : ℤ) ^ 2 ≤ (w : ℤ) ^ 2 := by
        exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le v) hv 2)
      have hnonneg : (0 : ℤ) ≤ (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) - (v : ℤ) ^ 2 := by
        rw [hn]
        norm_num [Nat.cast_add] at *
        have hdlez : (d : ℤ) ^ 2 ≤ (w : ℤ) := by exact_mod_cast hdle
        nlinarith
      rw [abs_of_nonneg hnonneg]
      rw [hn]
      norm_num [Nat.cast_add] at *
      have hdlez : (d : ℤ) ^ 2 ≤ (w : ℤ) := by exact_mod_cast hdle
      nlinarith
    · have hvge : w + 1 ≤ v := Nat.succ_le_of_lt (lt_of_not_ge hv)
      have hv2 : ((w + 1 : ℕ) : ℤ) ^ 2 ≤ (v : ℤ) ^ 2 := by
        exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le (w + 1)) hvge 2)
      have hnonpos : (((w + 1) ^ 2 - d ^ 2 : ℕ) : ℤ) - (v : ℤ) ^ 2 ≤ 0 := by
        rw [hn]
        nlinarith [sq_nonneg (d : ℤ)]
      rw [abs_of_nonpos hnonpos]
      rw [hn]
      nlinarith [sq_nonneg (d : ℤ)]

private lemma putnam_2016_b2_sum_sqrt_range_sq (q : ℕ) :
    (∑ w ∈ Finset.range (q ^ 2), (Nat.sqrt w : ℝ)) =
      ∑ r ∈ Finset.range q, ((r : ℝ) * (2 * (r : ℝ) + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hle : q ^ 2 ≤ (q + 1) ^ 2 := by
        exact pow_le_pow_left₀ (Nat.zero_le q) (Nat.le_succ q) 2
      have hsplit := Finset.sum_range_add_sum_Ico (fun w : ℕ => (Nat.sqrt w : ℝ)) hle
      have htail : (∑ w ∈ Finset.Ico (q ^ 2) ((q + 1) ^ 2), (Nat.sqrt w : ℝ)) =
          (q : ℝ) * (2 * (q : ℝ) + 1) := by
        have hcard : (Finset.Ico (q ^ 2) ((q + 1) ^ 2)).card = 2 * q + 1 := by
          rw [Nat.card_Ico]
          rw [show (q + 1) ^ 2 = q ^ 2 + (2 * q + 1) by ring]
          rw [Nat.add_sub_cancel_left]
        calc
          (∑ w ∈ Finset.Ico (q ^ 2) ((q + 1) ^ 2), (Nat.sqrt w : ℝ)) =
              ∑ w ∈ Finset.Ico (q ^ 2) ((q + 1) ^ 2), (q : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro w hw
            have hw' := Finset.mem_Ico.mp hw
            have hs : q = Nat.sqrt w := by
              rw [Nat.eq_sqrt']
              exact ⟨hw'.1, hw'.2⟩
            exact_mod_cast hs.symm
          _ = ((Finset.Ico (q ^ 2) ((q + 1) ^ 2)).card : ℝ) * q := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * (q : ℝ) + 1) * q := by
            rw [hcard]
            norm_num
          _ = (q : ℝ) * (2 * (q : ℝ) + 1) := by ring
      have hmain : (∑ w ∈ Finset.range ((q + 1) ^ 2), (Nat.sqrt w : ℝ)) =
          (∑ w ∈ Finset.range (q ^ 2), (Nat.sqrt w : ℝ)) +
          ∑ w ∈ Finset.Ico (q ^ 2) ((q + 1) ^ 2), (Nat.sqrt w : ℝ) := by
        exact hsplit.symm
      rw [hmain, ih, htail, Finset.sum_range_succ]

private noncomputable def putnam_2016_b2_model (q : ℕ) : ℝ :=
  (q : ℝ) ^ 2 + 2 * ∑ w ∈ Finset.range (q ^ 2), (Nat.sqrt w : ℝ)

private def putnam_2016_b2_lowerUnion (q : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (q ^ 2 - 1)).biUnion putnam_2016_b2_gapSet

private def putnam_2016_b2_lowerSet (q : ℕ) : Finset ℤ :=
  putnam_2016_b2_lowerUnion q ∪ {((q ^ 4 : ℕ) : ℤ)}

private def putnam_2016_b2_squareSet (q : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (q ^ 2)).image fun a => ((a ^ 2 : ℕ) : ℤ)

private def putnam_2016_b2_upperPlus (q : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (q ^ 2)).biUnion fun a =>
    (Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 + d ^ 2 : ℕ) : ℤ)

private def putnam_2016_b2_upperMinus (q : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (q ^ 2)).biUnion fun a =>
    (Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 - d ^ 2 : ℕ) : ℤ)

private def putnam_2016_b2_upperSet (q : ℕ) : Finset ℤ :=
  putnam_2016_b2_squareSet q ∪ putnam_2016_b2_upperPlus q ∪ putnam_2016_b2_upperMinus q

private lemma putnam_2016_b2_gapSet_bounds {w : ℕ} (hw : 1 ≤ w) {x : ℤ}
    (hx : x ∈ putnam_2016_b2_gapSet w) :
    ((w ^ 2 : ℕ) : ℤ) ≤ x ∧ x < (((w + 1) ^ 2 : ℕ) : ℤ) := by
  unfold putnam_2016_b2_gapSet at hx
  rw [Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · simp only [Finset.mem_singleton] at hx
    subst x
    constructor
    · rfl
    · exact_mod_cast (by nlinarith : w ^ 2 < (w + 1) ^ 2)
  · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hdle : d ^ 2 ≤ w := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hd).2
    constructor
    · exact_mod_cast (Nat.le_add_right (w ^ 2) (d ^ 2))
    · exact_mod_cast (by nlinarith : w ^ 2 + d ^ 2 < (w + 1) ^ 2)
  · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdle : d ^ 2 ≤ w := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hd).2
    have hsuble : d ^ 2 ≤ (w + 1) ^ 2 := by nlinarith
    constructor
    · exact_mod_cast (by
        have hcalc : w ^ 2 + d ^ 2 < (w + 1) ^ 2 := by nlinarith
        exact Nat.le_sub_of_add_le hcalc.le)
    · exact_mod_cast (by
        exact Nat.sub_lt (by nlinarith : 0 < (w + 1) ^ 2) (pow_pos hdpos 2))

private lemma putnam_2016_b2_gapSet_squarish
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    {w : ℕ} {x : ℤ} (hx : x ∈ putnam_2016_b2_gapSet w) :
    squarish x := by
  unfold putnam_2016_b2_gapSet at hx
  rw [Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · simp only [Finset.mem_singleton] at hx
    subst x
    rw [hsquarish]
    left
    exact ⟨(w : ℤ), by norm_num [Nat.cast_pow]; ring⟩
  · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact putnam_2016_b2_left_squarish squarish hsquarish
      (Nat.le_sqrt'.mp (Finset.mem_Icc.mp hd).2)
  · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact putnam_2016_b2_right_squarish squarish hsquarish
      (Nat.le_sqrt'.mp (Finset.mem_Icc.mp hd).2)

private lemma putnam_2016_b2_gapSet_pairwise (q : ℕ) :
    ((Finset.Icc 1 (q ^ 2 - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      putnam_2016_b2_gapSet := by
  intro a ha b hb hab
  change Disjoint (putnam_2016_b2_gapSet a) (putnam_2016_b2_gapSet b)
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hba := putnam_2016_b2_gapSet_bounds ha1 hxa
  have hbb := putnam_2016_b2_gapSet_bounds hb1 hxb
  rcases lt_or_gt_of_ne hab with hablt | hblt
  · have hsucc : a + 1 ≤ b := Nat.succ_le_of_lt hablt
    have hsep : (((a + 1) ^ 2 : ℕ) : ℤ) ≤ ((b ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le (a + 1)) hsucc 2)
    exact not_lt_of_ge (le_trans hsep hbb.1) hba.2
  · have hsucc : b + 1 ≤ a := Nat.succ_le_of_lt hblt
    have hsep : (((b + 1) ^ 2 : ℕ) : ℤ) ≤ ((a ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le (b + 1)) hsucc 2)
    exact not_lt_of_ge (le_trans hsep hba.1) hbb.2

private lemma putnam_2016_b2_range_sq_eq_insert_Icc {q : ℕ} (hq : q ≠ 0) :
    Finset.range (q ^ 2) = insert 0 (Finset.Icc 1 (q ^ 2 - 1)) := by
  ext w
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  have hqpos : 0 < q ^ 2 := pow_pos (Nat.pos_of_ne_zero hq) 2
  omega

private lemma putnam_2016_b2_lowerSet_card_model {q : ℕ} (hq : q ≠ 0) :
    ((putnam_2016_b2_lowerSet q).card : ℝ) = putnam_2016_b2_model q := by
  have hq2pos : 0 < q ^ 2 := pow_pos (Nat.pos_of_ne_zero hq) 2
  have hcardUnion :
      (putnam_2016_b2_lowerUnion q).card =
        ∑ w ∈ Finset.Icc 1 (q ^ 2 - 1), (1 + 2 * Nat.sqrt w) := by
    unfold putnam_2016_b2_lowerUnion
    rw [Finset.card_biUnion (putnam_2016_b2_gapSet_pairwise q)]
    refine Finset.sum_congr rfl ?_
    intro w hw
    exact putnam_2016_b2_gapSet_card (Finset.mem_Icc.mp hw).1
  have hdisj : Disjoint (putnam_2016_b2_lowerUnion q) {((q ^ 4 : ℕ) : ℤ)} := by
    rw [Finset.disjoint_left]
    intro x hx hxlast
    simp only [Finset.mem_singleton] at hxlast
    unfold putnam_2016_b2_lowerUnion at hx
    rcases Finset.mem_biUnion.mp hx with ⟨w, hw, hxw⟩
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwle : w ≤ q ^ 2 - 1 := (Finset.mem_Icc.mp hw).2
    have hwsucc : w + 1 ≤ q ^ 2 := by omega
    have hb := putnam_2016_b2_gapSet_bounds hw1 hxw
    have hpowle : ((w + 1) ^ 2 : ℕ) ≤ (q ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le (w + 1)) hwsucc 2
    have hxlt : x < ((q ^ 4 : ℕ) : ℤ) := by
      have hpowlez : ((((w + 1) ^ 2 : ℕ) : ℤ) ≤ (((q ^ 2) ^ 2 : ℕ) : ℤ)) := by
        exact_mod_cast hpowle
      have hqpow : (((q ^ 2) ^ 2 : ℕ) : ℤ) = ((q ^ 4 : ℕ) : ℤ) := by
        norm_num [Nat.cast_pow]
        ring
      exact lt_of_lt_of_le hb.2 (hpowlez.trans_eq hqpow)
    exact (ne_of_lt hxlt) hxlast
  have hcardLower :
      (putnam_2016_b2_lowerSet q).card = (putnam_2016_b2_lowerUnion q).card + 1 := by
    unfold putnam_2016_b2_lowerSet
    rw [Finset.card_union_of_disjoint hdisj]
    simp
  have hrange := putnam_2016_b2_range_sq_eq_insert_Icc (q := q) hq
  have hsumRange :
      (∑ w ∈ Finset.range (q ^ 2), (Nat.sqrt w : ℝ)) =
        ∑ w ∈ Finset.Icc 1 (q ^ 2 - 1), (Nat.sqrt w : ℝ) := by
    rw [hrange]
    simp
  calc
    ((putnam_2016_b2_lowerSet q).card : ℝ)
        = ((putnam_2016_b2_lowerUnion q).card : ℝ) + 1 := by
          rw [hcardLower]
          norm_num
    _ = (∑ w ∈ Finset.Icc 1 (q ^ 2 - 1), ((1 + 2 * Nat.sqrt w : ℕ) : ℝ)) + 1 := by
          rw [hcardUnion, Nat.cast_sum]
    _ = (∑ w ∈ Finset.Icc 1 (q ^ 2 - 1), ((1 : ℝ) + 2 * (Nat.sqrt w : ℝ))) + 1 := by
          simp [Nat.cast_add, Nat.cast_mul]
    _ = ((Finset.Icc 1 (q ^ 2 - 1)).card : ℝ) +
          2 * (∑ w ∈ Finset.Icc 1 (q ^ 2 - 1), (Nat.sqrt w : ℝ)) + 1 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
    _ = (q : ℝ) ^ 2 + 2 * (∑ w ∈ Finset.range (q ^ 2), (Nat.sqrt w : ℝ)) := by
          rw [hsumRange]
          have hcard : (Finset.Icc 1 (q ^ 2 - 1)).card = q ^ 2 - 1 := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
          have hcast : ((q ^ 2 - 1 : ℕ) : ℝ) + 1 = (q : ℝ) ^ 2 := by
            have hsub : (q ^ 2 - 1 : ℕ) + 1 = q ^ 2 := Nat.sub_add_cancel (Nat.succ_le_of_lt hq2pos)
            exact_mod_cast hsub
          nlinarith
    _ = putnam_2016_b2_model q := by
          rfl

private lemma putnam_2016_b2_lowerSet_subset_count
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    {q : ℕ} (hq : q ≠ 0) :
    putnam_2016_b2_lowerSet q ⊆
      {i ∈ Finset.Icc (1 : ℤ) ((q ^ 4 : ℕ) : ℤ) | squarish i} := by
  intro x hx
  unfold putnam_2016_b2_lowerSet at hx
  rw [Finset.mem_union] at hx
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases hx with hx | hx
  · unfold putnam_2016_b2_lowerUnion at hx
    rcases Finset.mem_biUnion.mp hx with ⟨w, hw, hxw⟩
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwle : w ≤ q ^ 2 - 1 := (Finset.mem_Icc.mp hw).2
    have hwsucc : w + 1 ≤ q ^ 2 := by
      have hq2pos : 0 < q ^ 2 := pow_pos (Nat.pos_of_ne_zero hq) 2
      omega
    have hb := putnam_2016_b2_gapSet_bounds hw1 hxw
    have hpowle : ((w + 1) ^ 2 : ℕ) ≤ (q ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le (w + 1)) hwsucc 2
    constructor
    · constructor
      · exact le_trans (by exact_mod_cast (show (1 : ℕ) ≤ w ^ 2 by nlinarith)) hb.1
      · have hpowlez : ((((w + 1) ^ 2 : ℕ) : ℤ) ≤ (((q ^ 2) ^ 2 : ℕ) : ℤ)) := by
          exact_mod_cast hpowle
        have hqpow : (((q ^ 2) ^ 2 : ℕ) : ℤ) = ((q ^ 4 : ℕ) : ℤ) := by
          norm_num [Nat.cast_pow]
          ring
        exact le_of_lt (lt_of_lt_of_le hb.2 (hpowlez.trans_eq hqpow))
    · exact putnam_2016_b2_gapSet_squarish squarish hsquarish hxw
  · simp only [Finset.mem_singleton] at hx
    subst x
    constructor
    · constructor
      · exact_mod_cast (by
          have hqpos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq)
          exact one_le_pow₀ hqpos)
      · rfl
    · rw [hsquarish]
      left
      exact ⟨((q ^ 2 : ℕ) : ℤ), by
        norm_num [Nat.cast_pow]
        ring⟩

private lemma putnam_2016_b2_sum_sqrt_Icc_sq {q : ℕ} (hq : q ≠ 0) :
    (∑ a ∈ Finset.Icc 1 (q ^ 2), (Nat.sqrt a : ℝ)) =
      (∑ a ∈ Finset.range (q ^ 2), (Nat.sqrt a : ℝ)) + q := by
  have hq2pos : 0 < q ^ 2 := pow_pos (Nat.pos_of_ne_zero hq) 2
  have hIcc : Finset.Icc 1 (q ^ 2) = insert (q ^ 2) (Finset.Icc 1 (q ^ 2 - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hrange := putnam_2016_b2_range_sq_eq_insert_Icc (q := q) hq
  have hnot : q ^ 2 ∉ Finset.Icc 1 (q ^ 2 - 1) := by
    simp only [Finset.mem_Icc]
    omega
  calc
    (∑ a ∈ Finset.Icc 1 (q ^ 2), (Nat.sqrt a : ℝ))
        = (Nat.sqrt (q ^ 2) : ℝ) +
            ∑ a ∈ Finset.Icc 1 (q ^ 2 - 1), (Nat.sqrt a : ℝ) := by
          rw [hIcc, Finset.sum_insert hnot]
    _ = (q : ℝ) + ∑ a ∈ Finset.Icc 1 (q ^ 2 - 1), (Nat.sqrt a : ℝ) := by
          rw [Nat.sqrt_eq']
    _ = (∑ a ∈ Finset.range (q ^ 2), (Nat.sqrt a : ℝ)) + q := by
          rw [hrange]
          simp
          ring

private lemma putnam_2016_b2_upperSet_card_le {q : ℕ} (hq : q ≠ 0) :
    ((putnam_2016_b2_upperSet q).card : ℝ) ≤ putnam_2016_b2_model q + 2 * q := by
  have hsquare_card : (putnam_2016_b2_squareSet q).card ≤ q ^ 2 := by
    unfold putnam_2016_b2_squareSet
    calc
      ((Finset.Icc 1 (q ^ 2)).image fun a => ((a ^ 2 : ℕ) : ℤ)).card ≤
          (Finset.Icc 1 (q ^ 2)).card := Finset.card_image_le
      _ = q ^ 2 := by
          rw [Nat.card_Icc]
          omega
  have hplus_card : (putnam_2016_b2_upperPlus q).card ≤
      ∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a := by
    unfold putnam_2016_b2_upperPlus
    calc
      ((Finset.Icc 1 (q ^ 2)).biUnion fun a =>
        (Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 + d ^ 2 : ℕ) : ℤ)).card
          ≤ ∑ a ∈ Finset.Icc 1 (q ^ 2),
              ((Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 + d ^ 2 : ℕ) : ℤ)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 (q ^ 2), (Finset.Icc 1 (Nat.sqrt a)).card := by
          exact Finset.sum_le_sum fun a ha => Finset.card_image_le
      _ = ∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          rw [Nat.card_Icc]
          omega
  have hminus_card : (putnam_2016_b2_upperMinus q).card ≤
      ∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a := by
    unfold putnam_2016_b2_upperMinus
    calc
      ((Finset.Icc 1 (q ^ 2)).biUnion fun a =>
        (Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 - d ^ 2 : ℕ) : ℤ)).card
          ≤ ∑ a ∈ Finset.Icc 1 (q ^ 2),
              ((Finset.Icc 1 (Nat.sqrt a)).image fun d => ((a ^ 2 - d ^ 2 : ℕ) : ℤ)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 (q ^ 2), (Finset.Icc 1 (Nat.sqrt a)).card := by
          exact Finset.sum_le_sum fun a ha => Finset.card_image_le
      _ = ∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          rw [Nat.card_Icc]
          omega
  have hunion : (putnam_2016_b2_upperSet q).card ≤
      (putnam_2016_b2_squareSet q).card +
        (putnam_2016_b2_upperPlus q).card + (putnam_2016_b2_upperMinus q).card := by
    unfold putnam_2016_b2_upperSet
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hnat : (putnam_2016_b2_upperSet q).card ≤
      q ^ 2 + 2 * (∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a) := by
    nlinarith
  have hsum := putnam_2016_b2_sum_sqrt_Icc_sq (q := q) hq
  calc
    ((putnam_2016_b2_upperSet q).card : ℝ)
        ≤ ((q ^ 2 + 2 * (∑ a ∈ Finset.Icc 1 (q ^ 2), Nat.sqrt a) : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ = (q : ℝ) ^ 2 + 2 * (∑ a ∈ Finset.Icc 1 (q ^ 2), (Nat.sqrt a : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
          norm_num [Nat.cast_pow]
    _ = putnam_2016_b2_model q + 2 * q := by
          unfold putnam_2016_b2_model
          rw [hsum]
          ring

private lemma putnam_2016_b2_model_formula {q : ℕ} (hq : q ≠ 0) :
    putnam_2016_b2_model q / (q : ℝ) ^ 3 =
      (4 / 3 : ℝ) - 1 / (3 * (q : ℝ) ^ 2) := by
  have hsum := putnam_2016_b2_sum_sqrt_range_sq q
  have hpoly := putnam_2016_b2_sum_poly q
  have hqreal : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold putnam_2016_b2_model
  rw [hsum]
  have hsum_eval :
      (∑ r ∈ Finset.range q, ((r : ℝ) * (2 * (r : ℝ) + 1))) =
        ((q : ℝ) * ((q : ℝ) - 1) * (4 * (q : ℝ) + 1)) / 6 := by
    linarith
  rw [hsum_eval]
  field_simp [hqreal]
  ring

private lemma putnam_2016_b2_model_tendsto :
    Tendsto (fun q : ℕ => putnam_2016_b2_model q / (q : ℝ) ^ 3) atTop
      (𝓝 (4 / 3 : ℝ)) := by
  have hsmall : Tendsto (fun q : ℕ => (1 : ℝ) / (3 * (q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have htop : Tendsto (fun q : ℕ => 3 * (q : ℝ) ^ 2) atTop atTop := by
      have hpow : Tendsto (fun q : ℕ => (q : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hpow
    exact tendsto_const_nhds.div_atTop htop
  have htarget : Tendsto (fun q : ℕ => (4 / 3 : ℝ) - 1 / (3 * (q : ℝ) ^ 2)) atTop
      (𝓝 ((4 / 3 : ℝ) - 0)) := by
    exact tendsto_const_nhds.sub hsmall
  simpa using htarget.congr' ((Filter.eventually_gt_atTop (0 : ℕ)).mono fun q hq =>
    (putnam_2016_b2_model_formula (Nat.ne_of_gt hq)).symm)

private lemma putnam_2016_b2_nearest_distance_le_abs {x z : ℤ}
    (hxpos : (1 : ℤ) ≤ x)
    (hmin : ∀ v : ℕ, |x - z ^ 2| ≤ |x - v ^ 2|) :
    |x - z ^ 2| ≤ (z.natAbs : ℤ) := by
  let a := z.natAbs
  have hzsq : z ^ 2 = (a : ℤ) ^ 2 := by
    exact (Int.natAbs_sq z).symm
  have hapos : 0 < a := by
    by_contra! ha0
    have ha : a = 0 := Nat.eq_zero_of_le_zero ha0
    have hz0 : z ^ 2 = 0 := by simpa [a, ha] using hzsq
    have h0 : |x - z ^ 2| = x := by
      rw [hz0, sub_zero, abs_of_nonneg (le_trans (by norm_num) hxpos)]
    have h1abs : |x - (1 : ℕ) ^ 2| = x - 1 := by
      norm_num
      exact hxpos
    have h := hmin 1
    rw [h0, h1abs] at h
    omega
  by_cases hxle : x ≤ z ^ 2
  · have hprev : (a - 1 : ℕ) + 1 = a := Nat.sub_add_cancel (Nat.succ_le_of_lt hapos)
    have hprevsq : (((a - 1 : ℕ) : ℤ) ^ 2) = ((a : ℤ) - 1) ^ 2 := by
      have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      rw [hcast]
    have hleft : |x - z ^ 2| = z ^ 2 - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxle)]
      ring
    have hcomp := hmin (a - 1)
    rw [hleft, hzsq, hprevsq] at hcomp
    by_cases hprevle : ((a : ℤ) - 1) ^ 2 ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hprevle)] at hcomp
      nlinarith
    · have hxprev : x ≤ ((a : ℤ) - 1) ^ 2 := le_of_not_ge hprevle
      rw [abs_of_nonpos (sub_nonpos.mpr hxprev)] at hcomp
      nlinarith [show (0 : ℤ) < (a : ℤ) by exact_mod_cast hapos]
  · have hzx : z ^ 2 ≤ x := le_of_not_ge hxle
    have hnext := hmin (a + 1)
    have hleft : |x - z ^ 2| = x - z ^ 2 := by
      exact abs_of_nonneg (sub_nonneg.mpr hzx)
    have hnextsq : (((a + 1 : ℕ) : ℤ) ^ 2) = ((a : ℤ) + 1) ^ 2 := by norm_num
    rw [hleft, hzsq, hnextsq] at hnext
    by_cases hxnext : x ≤ ((a : ℤ) + 1) ^ 2
    · rw [abs_of_nonpos (sub_nonpos.mpr hxnext)] at hnext
      nlinarith
    · have hnextx : ((a : ℤ) + 1) ^ 2 ≤ x := le_of_not_ge hxnext
      rw [abs_of_nonneg (sub_nonneg.mpr hnextx)] at hnext
      nlinarith [show (0 : ℤ) ≤ (a : ℤ) by positivity]

private lemma putnam_2016_b2_nearest_abs_le_of_le_fourth {q : ℕ} (hq : q ≠ 0)
    {x z : ℤ} (hxhi : x ≤ ((q ^ 4 : ℕ) : ℤ))
    (hmin : ∀ v : ℕ, |x - z ^ 2| ≤ |x - v ^ 2|) :
    z.natAbs ≤ q ^ 2 := by
  let a := z.natAbs
  by_contra! hlt
  have hzsq : z ^ 2 = (a : ℤ) ^ 2 := by
    exact (Int.natAbs_sq z).symm
  have hqpow : (((q ^ 2 : ℕ) : ℤ) ^ 2) = ((q ^ 4 : ℕ) : ℤ) := by
    norm_num [Nat.cast_pow]
    ring
  have hltz : ((q ^ 2 : ℕ) : ℤ) < (a : ℤ) := by exact_mod_cast hlt
  have hsq_lt : ((q ^ 2 : ℕ) : ℤ) ^ 2 < (a : ℤ) ^ 2 := by
    exact sq_lt_sq.mpr (by
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((q ^ 2 : ℕ) : ℤ)),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a : ℤ))]
      exact hltz)
  have hzgt : ((q ^ 4 : ℕ) : ℤ) < z ^ 2 := by
    rw [hzsq, ← hqpow]
    exact hsq_lt
  have hxle_z : x ≤ z ^ 2 := le_trans hxhi (le_of_lt hzgt)
  have hleft : |x - z ^ 2| = z ^ 2 - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxle_z)]
    ring
  have hxle_q : x ≤ ((q ^ 2 : ℕ) : ℤ) ^ 2 := by
    rw [hqpow]
    exact hxhi
  have hright : |x - (q ^ 2 : ℕ) ^ 2| = ((q ^ 2 : ℕ) : ℤ) ^ 2 - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxle_q)]
    ring
  have h := hmin (q ^ 2)
  rw [hleft, hright, hzsq] at h
  nlinarith [hsq_lt]

private lemma putnam_2016_b2_mem_squareSet_of_sq {q : ℕ} {i z : ℤ}
    (hi_lo : (1 : ℤ) ≤ i) (ha_le : z.natAbs ≤ q ^ 2) (hi : i = z ^ 2) :
    i ∈ putnam_2016_b2_squareSet q := by
  let a := z.natAbs
  have hzsq : z ^ 2 = (a : ℤ) ^ 2 := by
    exact (Int.natAbs_sq z).symm
  have ha_pos : 1 ≤ a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    have hi0 : i = 0 := by
      rw [hi, hzsq]
      simp [a, ha0]
    omega
  unfold putnam_2016_b2_squareSet
  rw [Finset.mem_image]
  refine ⟨a, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩
  · rw [hi, hzsq]
    norm_num [Nat.cast_pow]

private lemma putnam_2016_b2_count_subset_upper
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    {q : ℕ} (hq : q ≠ 0) :
    {i ∈ Finset.Icc (1 : ℤ) ((q ^ 4 : ℕ) : ℤ) | squarish i} ⊆
      putnam_2016_b2_upperSet q := by
  intro i hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  rcases hi with ⟨⟨hi_lo, hi_hi⟩, hi_sq⟩
  rw [hsquarish] at hi_sq
  unfold putnam_2016_b2_upperSet
  rw [Finset.mem_union, Finset.mem_union]
  rcases hi_sq with hi_is_square | hi_near
  · rcases (isSquare_iff_exists_sq i).mp hi_is_square with ⟨z, hz⟩
    have hmin : ∀ v : ℕ, |i - z ^ 2| ≤ |i - v ^ 2| := by
      intro v
      rw [hz]
      simp
    have ha_le : z.natAbs ≤ q ^ 2 :=
      putnam_2016_b2_nearest_abs_le_of_le_fourth (q := q) hq hi_hi hmin
    exact Or.inl (Or.inl (putnam_2016_b2_mem_squareSet_of_sq hi_lo ha_le hz))
  · rcases hi_near with ⟨z, hdist_square, hmin⟩
    let a := z.natAbs
    have hzsq : z ^ 2 = (a : ℤ) ^ 2 := by
      exact (Int.natAbs_sq z).symm
    have hdist_le :
        |i - z ^ 2| ≤ (a : ℤ) :=
      putnam_2016_b2_nearest_distance_le_abs hi_lo hmin
    have ha_le : a ≤ q ^ 2 :=
      putnam_2016_b2_nearest_abs_le_of_le_fourth (q := q) hq hi_hi hmin
    have ha_pos : 0 < a := by
      by_contra! ha0
      have ha : a = 0 := Nat.eq_zero_of_le_zero ha0
      have hdist0 : |i - z ^ 2| = 0 := by
        have hle0 : |i - z ^ 2| ≤ (0 : ℤ) := by simpa [a, ha] using hdist_le
        exact le_antisymm hle0 (abs_nonneg _)
      have hsub0 : i - z ^ 2 = 0 := abs_eq_zero.mp hdist0
      have hz0 : z ^ 2 = 0 := by simpa [a, ha] using hzsq
      omega
    have ha_one : 1 ≤ a := Nat.succ_le_of_lt ha_pos
    rcases (isSquare_iff_exists_sq (|i - z ^ 2|)).mp hdist_square with ⟨k, hk⟩
    let d := k.natAbs
    have hdist_eq_dsq : |i - z ^ 2| = ((d ^ 2 : ℕ) : ℤ) := by
      rw [hk]
      norm_num [Nat.cast_pow]
      exact (Int.natAbs_sq k).symm
    have hdsq_le_a_int : ((d ^ 2 : ℕ) : ℤ) ≤ (a : ℤ) := by
      simpa [hdist_eq_dsq] using hdist_le
    have hdsq_le_a : d ^ 2 ≤ a := by exact_mod_cast hdsq_le_a_int
    by_cases hd0 : d = 0
    · have hdist0 : |i - z ^ 2| = 0 := by
        simp [hdist_eq_dsq, d, hd0]
      have hi_z : i = z ^ 2 := by
        have hsub0 : i - z ^ 2 = 0 := abs_eq_zero.mp hdist0
        omega
      exact Or.inl (Or.inl (putnam_2016_b2_mem_squareSet_of_sq hi_lo ha_le hi_z))
    · have hd_one : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
      have hd_sqrt : d ≤ Nat.sqrt a := Nat.le_sqrt'.mpr hdsq_le_a
      by_cases hzle : z ^ 2 ≤ i
      · have hdist_nonneg : 0 ≤ i - z ^ 2 := sub_nonneg.mpr hzle
        have hdiff : i - z ^ 2 = ((d ^ 2 : ℕ) : ℤ) := by
          rw [← hdist_eq_dsq, abs_of_nonneg hdist_nonneg]
        have hi_eq_int : i = (a : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
          rw [hzsq] at hdiff
          norm_num [Nat.cast_pow] at hdiff
          nlinarith
        have hi_eq_nat : i = ((a ^ 2 + d ^ 2 : ℕ) : ℤ) := by
          rw [hi_eq_int]
          norm_num [Nat.cast_pow]
        apply Or.inl
        apply Or.inr
        unfold putnam_2016_b2_upperPlus
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_Icc.mpr ⟨ha_one, ha_le⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd_one, hd_sqrt⟩, ?_⟩
        rw [hi_eq_nat]
      · have hile : i ≤ z ^ 2 := le_of_not_ge hzle
        have hdist_nonpos : i - z ^ 2 ≤ 0 := sub_nonpos.mpr hile
        have hdiff : z ^ 2 - i = ((d ^ 2 : ℕ) : ℤ) := by
          have habs : |i - z ^ 2| = z ^ 2 - i := by
            rw [abs_of_nonpos hdist_nonpos]
            ring
          rw [← hdist_eq_dsq, habs]
        have hi_eq_int : i = (a : ℤ) ^ 2 - (d : ℤ) ^ 2 := by
          rw [hzsq] at hdiff
          norm_num [Nat.cast_pow] at hdiff
          nlinarith
        have hdle_a2 : d ^ 2 ≤ a ^ 2 := by
          have ha_le_a2 : a ≤ a ^ 2 := by nlinarith
          exact le_trans hdsq_le_a ha_le_a2
        have hi_eq_nat : i = ((a ^ 2 - d ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hdle_a2]
          rw [hi_eq_int]
          norm_num [Nat.cast_pow]
        apply Or.inr
        unfold putnam_2016_b2_upperMinus
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_Icc.mpr ⟨ha_one, ha_le⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd_one, hd_sqrt⟩, ?_⟩
        rw [hi_eq_nat]

private lemma putnam_2016_b2_count_fourth_bounds
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    (S : ℤ → ℕ)
    (hS : S = fun n ↦ {i ∈ Finset.Icc 1 n | squarish i}.card)
    {q : ℕ} (hq : q ≠ 0) :
    putnam_2016_b2_model q ≤ (S ((q ^ 4 : ℕ) : ℤ) : ℝ) ∧
      (S ((q ^ 4 : ℕ) : ℤ) : ℝ) ≤ putnam_2016_b2_model q + 2 * q := by
  let countSet : Finset ℤ :=
    {i ∈ Finset.Icc (1 : ℤ) ((q ^ 4 : ℕ) : ℤ) | squarish i}
  have hcount : S ((q ^ 4 : ℕ) : ℤ) = countSet.card := by
    rw [hS]
  have hlower_subset :
      putnam_2016_b2_lowerSet q ⊆ countSet :=
    putnam_2016_b2_lowerSet_subset_count squarish hsquarish hq
  have hupper_subset :
      countSet ⊆ putnam_2016_b2_upperSet q :=
    putnam_2016_b2_count_subset_upper squarish hsquarish hq
  constructor
  · have hcard := Finset.card_le_card hlower_subset
    calc
      putnam_2016_b2_model q = ((putnam_2016_b2_lowerSet q).card : ℝ) := by
        rw [putnam_2016_b2_lowerSet_card_model hq]
      _ ≤ (countSet.card : ℝ) := by exact_mod_cast hcard
      _ = (S ((q ^ 4 : ℕ) : ℤ) : ℝ) := by rw [hcount]
  · have hcard := Finset.card_le_card hupper_subset
    calc
      (S ((q ^ 4 : ℕ) : ℤ) : ℝ) = (countSet.card : ℝ) := by rw [hcount]
      _ ≤ ((putnam_2016_b2_upperSet q).card : ℝ) := by exact_mod_cast hcard
      _ ≤ putnam_2016_b2_model q + 2 * q := putnam_2016_b2_upperSet_card_le hq

private lemma putnam_2016_b2_upper_model_tendsto :
    Tendsto
      (fun q : ℕ => (putnam_2016_b2_model q + 2 * (q : ℝ)) / (q : ℝ) ^ 3)
      atTop (𝓝 (4 / 3 : ℝ)) := by
  have hsmall : Tendsto (fun q : ℕ => (2 : ℝ) / (q : ℝ) ^ 2) atTop (𝓝 0) := by
    have htop : Tendsto (fun q : ℕ => (q : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    exact tendsto_const_nhds.div_atTop htop
  have hsum :
      Tendsto
        (fun q : ℕ => putnam_2016_b2_model q / (q : ℝ) ^ 3 +
          (2 : ℝ) / (q : ℝ) ^ 2)
        atTop (𝓝 ((4 / 3 : ℝ) + 0)) :=
    putnam_2016_b2_model_tendsto.add hsmall
  simpa using hsum.congr' ((Filter.eventually_gt_atTop (0 : ℕ)).mono fun q hq => by
    have hqreal : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    field_simp [hqreal])

private lemma putnam_2016_b2_fourth_scaled_tendsto
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    (S : ℤ → ℕ)
    (hS : S = fun n ↦ {i ∈ Finset.Icc 1 n | squarish i}.card) :
    Tendsto (fun q : ℕ => (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / (q : ℝ) ^ 3)
      atTop (𝓝 (4 / 3 : ℝ)) := by
  refine putnam_2016_b2_model_tendsto.squeeze' putnam_2016_b2_upper_model_tendsto ?_ ?_
  · refine (Filter.eventually_gt_atTop (0 : ℕ)).mono ?_
    intro q hqpos
    have hbounds := putnam_2016_b2_count_fourth_bounds squarish hsquarish S hS
      (q := q) (Nat.ne_of_gt hqpos)
    have hden : 0 ≤ (q : ℝ) ^ 3 := by positivity
    exact div_le_div_of_nonneg_right hbounds.1 hden
  · refine (Filter.eventually_gt_atTop (0 : ℕ)).mono ?_
    intro q hqpos
    have hbounds := putnam_2016_b2_count_fourth_bounds squarish hsquarish S hS
      (q := q) (Nat.ne_of_gt hqpos)
    have hden : 0 ≤ (q : ℝ) ^ 3 := by positivity
    exact div_le_div_of_nonneg_right hbounds.2 hden

private lemma putnam_2016_b2_fourth_int_tendsto :
    Tendsto (fun q : ℕ => ((q ^ 4 : ℕ) : ℤ)) atTop atTop := by
  have hpow : Tendsto (fun q : ℕ => q ^ 4) atTop atTop :=
    tendsto_id.atTop_pow (by norm_num : 0 < 4)
  exact (tendsto_natCast_atTop_atTop (R := ℤ)).comp hpow

private lemma putnam_2016_b2_nat_rpow_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : ℕ => (q : ℝ) ^ c) atTop atTop :=
  (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma putnam_2016_b2_nat_rpow_tendsto_zero {c : ℝ} (hc : c < 0) :
    Tendsto (fun q : ℕ => (q : ℝ) ^ c) atTop (𝓝 0) := by
  have hpos : 0 < -c := by linarith
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop hpos).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma putnam_2016_b2_fourth_factor_eventually (S : ℤ → ℕ) (α : ℝ) :
    (fun q : ℕ => (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / (q : ℝ) ^ 3) =ᶠ[atTop]
      (fun q : ℕ =>
        ((S ((q ^ 4 : ℕ) : ℤ) : ℝ) / ((((q ^ 4 : ℕ) : ℤ) : ℝ) ^ α)) *
          (q : ℝ) ^ (4 * α - 3)) := by
  refine (Filter.eventually_gt_atTop (0 : ℕ)).mono ?_
  intro q hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqreal : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hN : ((((q ^ 4 : ℕ) : ℤ) : ℝ) ^ α) = (q : ℝ) ^ (4 * α) := by
    have hcast : (((q ^ 4 : ℕ) : ℤ) : ℝ) = (q : ℝ) ^ 4 := by
      norm_num [Nat.cast_pow]
    rw [hcast]
    exact (Real.rpow_natCast_mul hqpos.le 4 α).symm
  have hdecomp : (q : ℝ) ^ (4 * α) =
      (q : ℝ) ^ 3 * (q : ℝ) ^ (4 * α - 3) := by
    calc
      (q : ℝ) ^ (4 * α) = (q : ℝ) ^ ((3 : ℝ) + (4 * α - 3)) := by ring_nf
      _ = (q : ℝ) ^ (3 : ℝ) * (q : ℝ) ^ (4 * α - 3) := by
        rw [Real.rpow_add hqpos]
      _ = (q : ℝ) ^ 3 * (q : ℝ) ^ (4 * α - 3) := by
        simp
  have hden3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hqreal
  have hf : (q : ℝ) ^ (4 * α - 3) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hqpos _)
  change (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / (q : ℝ) ^ 3 =
    ((S ((q ^ 4 : ℕ) : ℤ) : ℝ) / ((((q ^ 4 : ℕ) : ℤ) : ℝ) ^ α)) *
      (q : ℝ) ^ (4 * α - 3)
  rw [hN, hdecomp]
  field_simp [hden3, hf]

private lemma putnam_2016_b2_unique_of_p
    (squarish : ℤ → Prop)
    (hsquarish : ∀ n, squarish n ↔ IsSquare n ∨
      ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
    (S : ℤ → ℕ)
    (hS : S = fun n ↦ {i ∈ Finset.Icc 1 n | squarish i}.card)
    (p : ℝ → ℝ → Prop)
    (hp : ∀ α β, p α β ↔ α > 0 ∧ β > 0 ∧
      Tendsto (fun N ↦ S N / (N : ℝ) ^ α) atTop (𝓝 β))
    {α β : ℝ} (hpab : p α β) :
    α = 3 / 4 ∧ β = 4 / 3 := by
  have hpdata := (hp α β).mp hpab
  rcases hpdata with ⟨ha_pos, hb_pos, hlim⟩
  let A : ℕ → ℝ := fun q => (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / (q : ℝ) ^ 3
  let B : ℕ → ℝ := fun q =>
    (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / ((((q ^ 4 : ℕ) : ℤ) : ℝ) ^ α)
  let F : ℕ → ℝ := fun q => (q : ℝ) ^ (4 * α - 3)
  have hA : Tendsto A atTop (𝓝 (4 / 3 : ℝ)) := by
    simpa [A] using putnam_2016_b2_fourth_scaled_tendsto squarish hsquarish S hS
  have hB : Tendsto B atTop (𝓝 β) := by
    have hcomp :
        Tendsto
          (fun q : ℕ =>
            (S ((q ^ 4 : ℕ) : ℤ) : ℝ) / ((((q ^ 4 : ℕ) : ℤ) : ℝ) ^ α))
          atTop (𝓝 β) := by
      simpa [Function.comp_def] using hlim.comp putnam_2016_b2_fourth_int_tendsto
    simpa [B] using hcomp
  have hAF : A =ᶠ[atTop] fun q => B q * F q := by
    simpa [A, B, F] using putnam_2016_b2_fourth_factor_eventually S α
  have hnot_gt : ¬ (3 / 4 : ℝ) < α := by
    intro hgt
    have hc : 0 < 4 * α - 3 := by nlinarith
    have hFtop : Tendsto F atTop atTop := by
      simpa [F] using putnam_2016_b2_nat_rpow_tendsto_atTop hc
    have hprod_top : Tendsto (fun q => B q * F q) atTop atTop :=
      hB.pos_mul_atTop hb_pos hFtop
    have hA_top : Tendsto A atTop atTop := hprod_top.congr' hAF.symm
    exact (not_tendsto_nhds_of_tendsto_atTop hA_top (4 / 3 : ℝ)) hA
  have hnot_lt : ¬ α < (3 / 4 : ℝ) := by
    intro hlt
    have hc : 4 * α - 3 < 0 := by nlinarith
    have hFzero : Tendsto F atTop (𝓝 0) := by
      simpa [F] using putnam_2016_b2_nat_rpow_tendsto_zero hc
    have hprod_zero : Tendsto (fun q => B q * F q) atTop (𝓝 0) := by
      simpa using hB.mul hFzero
    have hA_zero : Tendsto A atTop (𝓝 0) := hprod_zero.congr' hAF.symm
    have hcontr : (4 / 3 : ℝ) = 0 := tendsto_nhds_unique hA hA_zero
    norm_num at hcontr
  have ha : α = 3 / 4 := by
    exact le_antisymm (le_of_not_gt hnot_gt) (le_of_not_gt hnot_lt)
  have hFone : Tendsto F atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : ℕ)).mono ?_)
    intro q hq
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
    change (1 : ℝ) = (q : ℝ) ^ (4 * α - 3)
    rw [ha]
    norm_num
  have hprod_beta : Tendsto (fun q => B q * F q) atTop (𝓝 β) := by
    simpa using hB.mul hFone
  have hA_beta : Tendsto A atTop (𝓝 β) := hprod_beta.congr' hAF.symm
  have hb : (4 / 3 : ℝ) = β := tendsto_nhds_unique hA hA_beta
  exact ⟨ha, hb.symm⟩
/--
Define a positive integer $n$ to be \emph{squarish} if either $n$ is itself a perfect square or the distance from $n$ to the nearest perfect square is a perfect square. For example, $2016$ is squarish, because the nearest perfect square to $2016$ is $45^2 = 2025$ and $2025 - 2016 = 9$ is a perfect square. (Of the positive integers between $1$ and $10$, only $6$ and $7$ are not squarish.)

For a positive integer $N$, let $S(N)$ be the number of squarish integers between $1$ and $N$,
inclusive. Find positive constants $\alpha$ and $\beta$ such that
\[
\lim_{N \to \infty} \frac{S(N)}{N^\alpha} = \beta,
\]
or show that no such constants exist.
-/
theorem putnam_2016_b2
(squarish : ℤ → Prop)
(hsquarish : ∀ n, squarish n ↔ IsSquare n ∨ ∃ w : ℤ, IsSquare |n - w ^ 2| ∧ ∀ v : ℕ, |n - w ^ 2| ≤ |n - v ^ 2|)
(S : ℤ → ℕ)
(hS : S = fun n ↦ {i ∈ Finset.Icc 1 n | squarish i}.card)
(p : ℝ → ℝ → Prop)
(hp : ∀ α β, p α β ↔ α > 0 ∧ β > 0 ∧ Tendsto (fun N ↦ S N / (N : ℝ) ^ α) atTop (𝓝 β))
: ((∀ α β : ℝ, ((α, β) = putnam_2016_b2_solution ↔ p α β)) ∨ ¬∃ α β : ℝ, p α β) :=
by
  classical
  by_cases hex : ∃ α β : ℝ, p α β
  · left
    rcases hex with ⟨α₀, β₀, hp₀⟩
    have huniq : ∀ α β : ℝ, p α β → α = 3 / 4 ∧ β = 4 / 3 := by
      intro α β hpab
      exact putnam_2016_b2_unique_of_p squarish hsquarish S hS p hp hpab
    have h₀ := huniq α₀ β₀ hp₀
    have hp_solution : p (3 / 4) (4 / 3) := by
      simpa [h₀.1, h₀.2] using hp₀
    intro α β
    constructor
    · intro hpair
      have hα : α = 3 / 4 := by
        have hfst := congrArg Prod.fst hpair
        simpa [putnam_2016_b2_solution] using hfst
      have hβ : β = 4 / 3 := by
        have hsnd := congrArg Prod.snd hpair
        simpa [putnam_2016_b2_solution] using hsnd
      simpa [hα, hβ] using hp_solution
    · intro hpab
      have h := huniq α β hpab
      ext <;> simp [h.1, h.2]
  · right
    exact hex
