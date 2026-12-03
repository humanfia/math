import Mathlib

/-!
# Finite positive transport preliminaries

Adapted from: here:o032
Written by session x0110 from the supplied paper and Mathlib.

These are finite estimates for the provisional rate bound, rectangle
comparisons, and the standardization of time labels.
The sharp positive-transport growth theorem is not asserted here.
-/


/-!
Finite time-support estimates for the positive transport theorem.
Repeated time labels are counted once, as in the conditional-time term
of the frozen statement.
-/

namespace Submission.Lib.BR3Transport

open Finset

/-- Quantizing by a mesh no larger than the separation preserves the
distinct values of nonnegative labels. -/
theorem separated_nat_floor_injOn
    (S : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, 0 ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    Set.InjOn (fun x : ℝ => ⌊x / δ⌋₊) S := by
  intro x hx y hy hxy
  by_contra hne
  have hx0 : 0 ≤ x / δ := div_nonneg (hS x hx) hδ.le
  have hy0 : 0 ≤ y / δ := div_nonneg (hS y hy) hδ.le
  have hxl := (le_div_iff₀ hδ).mp (Nat.floor_le hx0)
  have hxu := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (x / δ))
  have hyl := (le_div_iff₀ hδ).mp (Nat.floor_le hy0)
  have hyu := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (y / δ))
  change ⌊x / δ⌋₊ = ⌊y / δ⌋₊ at hxy
  rw [hxy] at hxl hxu
  have hclose : |x - y| < δ := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  exact (not_lt_of_ge (hsep x hx y hy hne)) hclose

/-- A separated subset of a bounded interval has at most one point in
each half-open interval of length `δ`. -/
theorem separated_interval_card_le
    (S : Finset ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ R / δ + 1 := by
  classical
  let f : ℝ → ℕ := fun x => ⌊x / δ⌋₊
  have hinj : Set.InjOn f S :=
    separated_nat_floor_injOn S hδ (fun x hx => (hS x hx).1) hsep
  have himage : S.image f ⊆ range (⌊R / δ⌋₊ + 1) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right
      (hS x hx).2 hδ.le))
  have hcard : S.card ≤ ⌊R / δ⌋₊ + 1 := by
    calc
      S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (⌊R / δ⌋₊ + 1)).card := card_le_card himage
      _ = ⌊R / δ⌋₊ + 1 := card_range _
  have hcast : (S.card : ℝ) ≤ (⌊R / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hf := Nat.floor_le (div_nonneg hR hδ.le)
  linarith

/-- The cardinality bound for the distinct time representatives of a
finite transport table. The number of column labels is unrestricted. -/
theorem distinct_time_card_le {m : ℕ} (c : Fin m → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → δ ≤ |c j - c k|) :
    ((univ.image c).card : ℝ) ≤ 1 / δ + 1 := by
  classical
  apply separated_interval_card_le (univ.image c) hδ zero_le_one
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hc j
  · intro x hx y hy hne
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    exact hsep j k hne

/-- The number of distinct times has normalized logarithm at most the
duration, with an explicit bounded error. This also covers an empty
column set, using `Real.log 0 = 0`. -/
theorem distinct_time_log_card_le {m : ℕ} (c : Fin m → ℝ) {e t : ℝ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 ≤ t)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) :
    Real.log ((univ.image c).card : ℝ) ≤
      t * Real.log (1 / e) + Real.log 2 := by
  classical
  have hδ : 0 < e ^ t := Real.rpow_pos_of_pos he t
  have hδ1 : e ^ t ≤ 1 := Real.rpow_le_one he.le he1.le ht
  have hell : 0 ≤ Real.log (1 / e) := by
    apply Real.log_nonneg
    exact (one_le_div₀ he).mpr he1.le
  by_cases hzero : (univ.image c).card = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (mul_nonneg ht hell) (Real.log_nonneg (by norm_num))
  have hcardpos : (0 : ℝ) < ((univ.image c).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  have hinv : 1 ≤ 1 / e ^ t := (one_le_div₀ hδ).mpr hδ1
  have hbound := distinct_time_card_le c hδ hc hsep
  have htwobound : ((univ.image c).card : ℝ) ≤ 2 / e ^ t := by
    calc
      ((univ.image c).card : ℝ) ≤ 1 / e ^ t + 1 := hbound
      _ ≤ 1 / e ^ t + 1 / e ^ t := by linarith
      _ = 2 / e ^ t := by ring
  have hlog := Real.log_le_log hcardpos htwobound
  rw [Real.log_div (by norm_num) hδ.ne', Real.log_rpow he] at hlog
  simp only [one_div, Real.log_inv]
  linarith

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

/-- Membership in a rectangle expressed in the complex frame `r`. -/
def InRectangle (v z r : ℂ) (B A : ℝ) : Prop :=
  |((v - z) * r).re| ≤ B ∧ |((v - z) * r).im| ≤ A

/-- Recovering the intercept of a trajectory loses at most a factor two
in each width when the observed time belongs to `[0,1]`. -/
theorem transport_rectangle_to_root {V A z w r : ℂ} {c B F P : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hP : P ≤ 1)
    (hv : InRectangle V z r B F)
    (hp : InRectangle (A + c • V) w r (B * P) (F * P)) :
    InRectangle A (w - c • z) r (2 * B) (2 * F) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hv.1
  have hF : 0 ≤ F := (abs_nonneg _).trans hv.2
  have heq : (A - (w - c • z)) * r =
      (A + c • V - w) * r - c • ((V - z) * r) := by
    simp only [Complex.real_smul]
    ring
  unfold InRectangle at *
  rw [heq]
  constructor
  · simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul]
    calc
      |((A + c • V - w) * r).re - c * ((V - z) * r).re|
          ≤ |((A + c • V - w) * r).re| + |c * ((V - z) * r).re| :=
        abs_sub _ _
      _ ≤ B * P + c * B := by
        rw [abs_mul, abs_of_nonneg hc.1]
        exact add_le_add hp.1 (mul_le_mul_of_nonneg_left hv.1 hc.1)
      _ ≤ 2 * B := by nlinarith [hc.2]
  · simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul]
    calc
      |((A + c • V - w) * r).im - c * ((V - z) * r).im|
          ≤ |((A + c • V - w) * r).im| + |c * ((V - z) * r).im| :=
        abs_sub _ _
      _ ≤ F * P + c * F := by
        rw [abs_mul, abs_of_nonneg hc.1]
        exact add_le_add hp.2 (mul_le_mul_of_nonneg_left hv.2 hc.1)
      _ ≤ 2 * F := by nlinarith [hc.2]

/-- The two exact intervals with centers `-B` and `B` cover the interval
of radius `2B`. -/
theorem interval_two_cover {x B : ℝ} (hx : |x| ≤ 2 * B) :
    ∃ s : Bool, |x - (if s then B else -B)| ≤ B := by
  rcases le_total 0 x with h | h
  · refine ⟨true, ?_⟩
    change |x - B| ≤ B
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  · refine ⟨false, ?_⟩
    change |x - -B| ≤ B
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩

/-- Four translates of a rectangle cover its enlargement by a factor
two, with explicit centers in the same frame. -/
theorem rectangle_four_cover {v z r : ℂ} {B A : ℝ} (hr : r ≠ 0)
    (hv : InRectangle v z r (2 * B) (2 * A)) :
    ∃ s : Bool × Bool,
      InRectangle v
        (z + (Complex.mk (if s.1 then B else -B) (if s.2 then A else -A)) / r)
        r B A := by
  obtain ⟨s, hs⟩ := interval_two_cover hv.1
  obtain ⟨t, ht⟩ := interval_two_cover hv.2
  refine ⟨(s, t), ?_⟩
  have heq :
      (v - (z + Complex.mk (if s then B else -B) (if t then A else -A) / r)) * r =
      (v - z) * r - Complex.mk (if s then B else -B) (if t then A else -A) := by
    field_simp
    ring
  unfold InRectangle
  rw [heq]
  simpa only [Complex.sub_re, Complex.sub_im] using
    And.intro hs ht

/-- A compatible transport rectangle determines one of four compatible
root rectangles of exactly the same shape. -/
theorem transport_rectangle_root_cover {e t b a c : ℝ} {V A z w r : ℂ}
    (he : 0 < e) (he1 : e ≤ 1) (ht : 0 ≤ t)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ = 1)
    (hv : InRectangle V z r (e ^ b) (e ^ a))
    (hp : InRectangle (A + c • V) w r (e ^ (b + t)) (e ^ (a + t))) :
    ∃ s : Bool × Bool,
      InRectangle A
        (w - c • z +
          Complex.mk (if s.1 then e ^ b else -(e ^ b))
            (if s.2 then e ^ a else -(e ^ a)) / r)
        r (e ^ b) (e ^ a) := by
  have hr0 : r ≠ 0 := by
    intro h
    simp [h] at hr
  apply rectangle_four_cover hr0
  apply transport_rectangle_to_root hc (Real.rpow_le_one he.le he1 ht) hv
  simpa only [Real.rpow_add he] using hp

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

open Finset

/-- Entropy of nonnegative masses, without a normalization requirement. -/
noncomputable def massEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- The homogeneous finite entropy bound. -/
theorem massEntropy_le {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    massEntropy p ≤
      (∑ i, p i) * Real.log (Fintype.card α) + Real.negMulLog (∑ i, p i) := by
  classical
  by_cases hα : IsEmpty α
  · have := hα
    simp [massEntropy]
  have : Nonempty α := not_isEmpty_iff.mp hα
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _i : α, (1 / N : ℝ) = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change N * (1 / N) = 1
    exact mul_one_div_cancel hN.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := univ) (w := fun _ : α => (1 / N : ℝ)) (p := p)
    (by intro i hi; positivity) hw (by intro i hi; exact hp i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have hj' := mul_le_mul_of_nonneg_left hj hN.le
  have hscale : N * Real.negMulLog ((1 / N) * ∑ i, p i) =
      (∑ i, p i) * Real.log N + Real.negMulLog (∑ i, p i) := by
    rw [Real.negMulLog_mul]
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp
  change massEntropy p ≤ _
  rw [← hscale]
  convert hj' using 1
  simp [massEntropy, hN.ne']

/-- The expanded form of the homogeneous entropy bound, in the logarithm
convention used in the transport statement. -/
theorem sum_mul_log_mass_le {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (Real.log (∑ j, p j) - Real.log (p i))) ≤
      (∑ i, p i) * Real.log (Fintype.card α) := by
  have hb := massEntropy_le p hp
  simp only [massEntropy, Real.negMulLog, neg_mul, sum_neg_distrib] at hb
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith

/-- Adjoining a label with at most `card β` values adds at most the
corresponding unnormalized conditional entropy. -/
theorem entropy_refinement_le {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    massEntropy (Function.uncurry p) ≤
      massEntropy (fun i => ∑ j, p i j) +
        (∑ i, ∑ j, p i j) * Real.log (Fintype.card β) := by
  have hb := sum_le_sum (s := univ) (fun i _ => massEntropy_le (p i) (hp i))
  simp only [massEntropy, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    sum_add_distrib, ← sum_mul] at *
  linarith

/-- Mutual information in entropy form for a finite table. -/
noncomputable def tableInformation {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) : ℝ :=
  massEntropy (fun i => ∑ j, p i j) + massEntropy (fun j => ∑ i, p i j) -
    massEntropy (Function.uncurry p)

/-- A nonnegative table's information agrees exactly with the expanded
logarithmic sum, including its zero entries. -/
theorem tableInformation_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    tableInformation p =
      ∑ i, ∑ j, p i j * Real.log (p i j / ((∑ k, p i k) * ∑ l, p l j)) := by
  have hlog (i : α) (j : β) :
      p i j * Real.log (p i j / ((∑ k, p i k) * ∑ l, p l j)) =
      p i j * Real.log (p i j) - p i j * Real.log (∑ k, p i k) -
        p i j * Real.log (∑ l, p l j) := by
    by_cases hij : p i j = 0
    · simp [hij]
    have hijpos : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hij)
    have hrow : 0 < ∑ k, p i k := hijpos.trans_le
      (single_le_sum (fun k _ => hp i k) (mem_univ j))
    have hcol : 0 < ∑ l, p l j := hijpos.trans_le
      (single_le_sum (fun l _ => hp l j) (mem_univ i))
    rw [Real.log_div hij (mul_ne_zero hrow.ne' hcol.ne'),
      Real.log_mul hrow.ne' hcol.ne']
    ring
  simp_rw [hlog]
  simp only [sum_sub_distrib]
  have hrow : (∑ i, ∑ j, p i j * Real.log (∑ k, p i k)) =
      ∑ i, (∑ j, p i j) * Real.log (∑ k, p i k) := by
    simp_rw [← sum_mul]
  have hcol : (∑ i, ∑ j, p i j * Real.log (∑ l, p l j)) =
      ∑ j, (∑ i, p i j) * Real.log (∑ l, p l j) := by
    rw [sum_comm]
    simp_rw [← sum_mul]
  rw [hrow, hcol]
  simp only [tableInformation, massEntropy, Real.negMulLog, neg_mul,
    sum_neg_distrib, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  ring

/-- Refine a column by a tag chosen deterministically from the row and
the original column. -/
noncomputable def refineTable {α β κ : Type*} [DecidableEq κ]
    (p : α → β → ℝ) (d : α → β → κ) : α → β × κ → ℝ :=
  fun i jk => if d i jk.1 = jk.2 then p i jk.1 else 0

theorem refineTable_nonneg {α β κ : Type*} [DecidableEq κ]
    (p : α → β → ℝ) (d : α → β → κ) (hp : ∀ i j, 0 ≤ p i j) :
    ∀ i jk, 0 ≤ refineTable p d i jk := by
  intro i jk
  unfold refineTable
  split_ifs
  · exact hp i jk.1
  · exact le_rfl

theorem sum_refineTable_row {α β κ : Type*} [Fintype β] [Fintype κ]
    [DecidableEq κ] (p : α → β → ℝ) (d : α → β → κ) (i : α) :
    ∑ jk, refineTable p d i jk = ∑ j, p i j := by
  simp [refineTable, Fintype.sum_prod_type]

/-- The joint entropy is preserved by a deterministic column refinement. -/
theorem massEntropy_refineTable {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]
    (p : α → β → ℝ) (d : α → β → κ) :
    massEntropy (Function.uncurry (refineTable p d)) =
      massEntropy (Function.uncurry p) := by
  simp [massEntropy, refineTable, Fintype.sum_prod_type, apply_ite]

/-- Recording a deterministic tag costs at most its log-cardinality in
particle information. The bound is independent of both table sizes. -/
theorem tableInformation_refineTable_le {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]
    (p : α → β → ℝ) (d : α → β → κ) (hp : ∀ i j, 0 ≤ p i j) :
    tableInformation (refineTable p d) ≤ tableInformation p +
      (∑ i, ∑ j, p i j) * Real.log (Fintype.card κ) := by
  have hr (i : α) := sum_refineTable_row p d i
  have hcol (j : β) :
      (∑ k, ∑ i, refineTable p d i (j, k)) = ∑ i, p i j := by
    rw [sum_comm]
    simp [refineTable]
  have he := entropy_refinement_le
    (fun j k => ∑ i, refineTable p d i (j, k))
    (fun j k => sum_nonneg (fun i _ => refineTable_nonneg p d hp i (j, k)))
  simp_rw [hcol] at he
  rw [sum_comm] at he
  unfold tableInformation
  simp_rw [hr]
  rw [massEntropy_refineTable]
  change massEntropy (fun jk : β × κ => ∑ i, refineTable p d i jk) ≤ _ at he
  linarith

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

open Finset

/-- The aperture weight, in the exact normalization of the frozen type. -/
def apertureWeight (γ b a : ℝ) : ℝ := (1 + γ) * b + (1 - γ) * a

/-- The universal root-test hypothesis of the transport theorem. -/
def RootBound {n : ℕ} (e γ L : ℝ) (μ : Fin n → ℝ) (V A : Fin n → ℂ)
    (h : ℝ) : Prop :=
  ∀ (k : ℕ) (q : Fin n → Fin k → ℝ) (b a : Fin k → ℝ)
    (r z w : Fin k → ℂ),
    (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) →
    (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1) →
    (∀ i j, 0 < q i j →
      InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
      InRectangle (A i) (w j) (r j) (e ^ b j) (e ^ a j)) →
    (∑ i, ∑ j, q i j * (apertureWeight γ (b j) (a j) -
      Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h

/-- Root tests may use any finite label type. -/
theorem RootBound.test {n : ℕ} {e γ L h : ℝ} {μ : Fin n → ℝ}
    {V A : Fin n → ℂ} (hb : RootBound e γ L μ V A h)
    {β : Type*} [Fintype β] (q : Fin n → β → ℝ) (b a : β → ℝ)
    (r z w : β → ℂ) (hq : ∀ i j, 0 ≤ q i j)
    (hrow : ∀ i, ∑ j, q i j = μ i)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1)
    (hcompat : ∀ i j, 0 < q i j →
      InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
      InRectangle (A i) (w j) (r j) (e ^ b j) (e ^ a j)) :
    (∑ i, ∑ j, q i j * apertureWeight γ (b j) (a j)) -
      tableInformation q / Real.log (1 / e) ≤ h := by
  classical
  let E := (Fintype.equivFin β).symm
  have ht := hb (Fintype.card β) (fun i j => q i (E j))
    (b ∘ E) (a ∘ E) (r ∘ E) (z ∘ E) (w ∘ E)
    (fun i j => hq i (E j))
    (fun i => by simpa only [E.sum_comp] using hrow i)
    (fun j => hshape (E j))
    (fun i j hij => hcompat i (E j) hij)
  simp only [Function.comp_apply] at ht
  have hsum (i : Fin n) :
      (∑ j : Fin (Fintype.card β), q i (E j) *
        (apertureWeight γ (b (E j)) (a (E j)) -
          Real.log (q i (E j) / (μ i * ∑ l, q l (E j))) / Real.log (1 / e))) =
      ∑ j : β, q i j * (apertureWeight γ (b j) (a j) -
        Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e)) :=
    E.sum_comp (fun j : β => q i j * (apertureWeight γ (b j) (a j) -
      Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e)))
  simp_rw [hsum] at ht
  rw [tableInformation_eq_sum q hq]
  simp_rw [hrow]
  simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_div] at ht
  exact ht

/-- Every finite transport test has a compatible root test of the same
shape, losing at most `log 4 / log (1/e)` in its score. This is the
geometric part of the provisional universal-rate bound. -/
theorem transport_score_le_root {n m : ℕ} {e γ t L h : ℝ}
    {p : Fin n → Fin m → ℝ} {μ : Fin n → ℝ} {V A : Fin n → ℂ}
    {b a c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 ≤ t)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
      InRectangle (A i + c j • V i) (w j) (r j)
        (e ^ (b j + t)) (e ^ (a j + t)))
    (hroot : RootBound e γ L μ V A h) :
    (∑ i, ∑ j, p i j * apertureWeight γ (b j) (a j)) -
      tableInformation p / Real.log (1 / e) ≤
      h + Real.log 4 / Real.log (1 / e) := by
  classical
  let center (j : Fin m) (s : Bool × Bool) : ℂ := w j - c j • z j +
    Complex.mk (if s.1 then e ^ b j else -(e ^ b j))
      (if s.2 then e ^ a j else -(e ^ a j)) / r j
  have hcover (i : Fin n) (j : Fin m) : ∃ s : Bool × Bool,
      0 < p i j → InRectangle (A i) (center j s) (r j) (e ^ b j) (e ^ a j) := by
    by_cases hij : 0 < p i j
    · obtain ⟨s, hs⟩ := transport_rectangle_root_cover he he1.le ht
        (hshape j).2.2.2.1 (hshape j).2.2.2.2 (hcompat i j hij).1 (hcompat i j hij).2
      exact ⟨s, fun _ => hs⟩
    · exact ⟨(false, false), fun h => False.elim (hij h)⟩
  choose d hd using hcover
  let q := refineTable p d
  have hq : ∀ i jk, 0 ≤ q i jk := refineTable_nonneg p d hp
  have hqrow (i : Fin n) : ∑ jk, q i jk = μ i := by
    rw [sum_refineTable_row]
    exact (hrow i).symm
  have hqshape (jk : Fin m × (Bool × Bool)) :
      0 ≤ b jk.1 ∧ b jk.1 ≤ a jk.1 ∧ a jk.1 ≤ L ∧ ‖r jk.1‖ = 1 := by
    exact ⟨(hshape jk.1).1, (hshape jk.1).2.1,
      by linarith [(hshape jk.1).2.2.1], (hshape jk.1).2.2.2.2⟩
  have hqcompat (i : Fin n) (jk : Fin m × (Bool × Bool)) (hij : 0 < q i jk) :
      InRectangle (V i) (z jk.1) (r jk.1) (e ^ b jk.1) (e ^ a jk.1) ∧
      InRectangle (A i) (center jk.1 jk.2) (r jk.1) (e ^ b jk.1) (e ^ a jk.1) := by
    have hdij : d i jk.1 = jk.2 := by
      by_contra hdij
      simp [q, refineTable, hdij] at hij
    have hpij : 0 < p i jk.1 := by simpa [q, refineTable, hdij] using hij
    exact ⟨(hcompat i jk.1 hpij).1, hdij ▸ hd i jk.1 hpij⟩
  have htest := hroot.test q (fun jk => b jk.1) (fun jk => a jk.1)
    (fun jk => r jk.1) (fun jk => z jk.1) (fun jk => center jk.1 jk.2)
    hq hqrow hqshape hqcompat
  have hweight :
      (∑ i, ∑ jk, q i jk * apertureWeight γ (b jk.1) (a jk.1)) =
        ∑ i, ∑ j, p i j * apertureWeight γ (b j) (a j) := by
    simp [q, refineTable, Fintype.sum_prod_type, ite_mul]
  rw [hweight] at htest
  have hinfo := tableInformation_refineTable_le p d hp
  rw [hprob] at hinfo
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, one_mul] at hinfo
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hinfo
  change tableInformation q ≤ tableInformation p + Real.log 4 at hinfo
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hdinfo := div_le_div_of_nonneg_right hinfo hell.le
  change tableInformation q / Real.log (1 / e) ≤ _ at hdinfo
  rw [add_div] at hdinfo
  linarith

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

open Finset

theorem sum_mul_log_mass_le_finset {α : Type*} (S : Finset α) (p : α → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S, p i * (Real.log (∑ j ∈ S, p j) - Real.log (p i))) ≤
      (∑ i ∈ S, p i) * Real.log S.card := by
  classical
  have hb := sum_mul_log_mass_le (fun i : S => p i) (fun i => hp i i.property)
  simp only [Fintype.card_coe, sum_coe_sort] at hb
  convert hb using 1
  exact (sum_coe_sort S (fun i => p i *
    (Real.log (∑ j ∈ S, p j) - Real.log (p i)))).symm

/-- Mass of one value of a finite label, aggregating all repeated labels. -/
noncomputable def fiberMass {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) (x : X) : ℝ :=
  ∑ j, if c j = x then p j else 0

theorem sum_fiberMass {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) :
    ∑ x ∈ univ.image c, fiberMass p c x = ∑ j, p j := by
  classical
  simpa only [fiberMass, sum_filter] using
    sum_fiberwise_of_maps_to (fun j _ => mem_image_of_mem c (mem_univ j)) p

theorem sum_fiberMass_mul {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) (f : X → ℝ) :
    ∑ x ∈ univ.image c, fiberMass p c x * f x = ∑ j, p j * f (c j) := by
  classical
  simp only [fiberMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp [ite_mul, mem_image_of_mem c (mem_univ j)]

theorem fiberMass_nonneg {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) (hp : ∀ j, 0 ≤ p j) (x : X) :
    0 ≤ fiberMass p c x := by
  apply sum_nonneg
  intro j hj
  split_ifs
  · exact hp j
  · exact le_rfl

theorem le_fiberMass {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) (hp : ∀ j, 0 ≤ p j) (j : β) :
    p j ≤ fiberMass p c (c j) := by
  calc
    p j = if c j = c j then p j else 0 := by simp
    _ ≤ fiberMass p c (c j) := by
      unfold fiberMass
      apply single_le_sum (f := fun k => if c k = c j then p k else 0)
      · intro k hk
        split_ifs
        · exact hp k
        · exact le_rfl
      · exact mem_univ j

/-- Conditional label entropy is controlled by the number of distinct
values, irrespective of the original label multiplicities. -/
theorem conditional_label_entropy_le {β X : Type*} [Fintype β] [DecidableEq X]
    (p : β → ℝ) (c : β → X) (hp : ∀ j, 0 ≤ p j) :
    -(∑ j, p j * Real.log (fiberMass p c (c j) / ∑ k, p k)) ≤
      (∑ j, p j) * Real.log ((univ.image c).card : ℝ) := by
  classical
  have hterm (j : β) :
      -(p j * Real.log (fiberMass p c (c j) / ∑ k, p k)) =
      p j * (Real.log (∑ k, p k) - Real.log (fiberMass p c (c j))) := by
    by_cases hj : p j = 0
    · simp [hj]
    have hjpos : 0 < p j := lt_of_le_of_ne (hp j) (Ne.symm hj)
    have hmass : 0 < ∑ k, p k := hjpos.trans_le
      (single_le_sum (fun k _ => hp k) (mem_univ j))
    have hfiber : 0 < fiberMass p c (c j) := hjpos.trans_le (le_fiberMass p c hp j)
    rw [Real.log_div hfiber.ne' hmass.ne']
    ring
  rw [← sum_neg_distrib]
  simp_rw [hterm]
  rw [← sum_fiberMass_mul p c (fun x =>
    Real.log (∑ k, p k) - Real.log (fiberMass p c x))]
  have hb := sum_mul_log_mass_le_finset (univ.image c) (fiberMass p c)
    (fun x _ => fiberMass_nonneg p c hp x)
  simpa only [sum_fiberMass] using hb

/-- The conditional-time term of a probability table is bounded by the
logarithm of its distinct time support. -/
theorem table_conditional_time_le {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) :
    -(∑ i, ∑ j, p i j * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i)) ≤
      Real.log ((univ.image c).card : ℝ) := by
  classical
  simp_rw [hrow]
  have hb := sum_le_sum (s := univ) (fun i _ => conditional_label_entropy_le (p i) c (hp i))
  simpa only [sum_neg_distrib, ← sum_mul, hprob, one_mul, fiberMass] using hb

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

open Finset

/-- The provisional positive-transport bound, uniform over all finite
tables. This is the finite version of the upper bound `β ≤ 2` used
before the sharp projection argument. -/
theorem provisional_transport_bound {n m : ℕ} {e γ t L h : ℝ}
    {p : Fin n → Fin m → ℝ} {μ : Fin n → ℝ} {ν : Fin m → ℝ}
    {V A : Fin n → ℂ} {b a c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 ≤ t)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
      InRectangle (A i + c j • V i) (w j) (r j)
        (e ^ (b j + t)) (e ^ (a j + t)))
    (hroot : RootBound e γ L μ V A h) :
    (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) -
      (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) /
          Real.log (1 / e) ≤
      h + 2 * t + (Real.log 4 + 2 * Real.log 2) / Real.log (1 / e) := by
  classical
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hbase := transport_score_le_root he he1 ht hp hprob hrow hshape hcompat hroot
  have htime := table_conditional_time_le p μ c hp hprob hrow
  have hcount := distinct_time_log_card_le c he he1 ht
    (fun j => (hshape j).2.2.2.1) hsep
  have htime' := htime.trans hcount
  have htimediv := div_le_div_of_nonneg_right htime' hell.le
  rw [add_div, mul_div_cancel_right₀ _ hell.ne'] at htimediv
  have hweight : (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) =
      ∑ i, ∑ j, p i j * apertureWeight γ (b j) (a j) := by
    simp_rw [hcol]
    rw [sum_comm]
    simp only [apertureWeight, sum_mul]
  have hinfo : tableInformation p =
      ∑ i, ∑ j, p i j * Real.log (p i j / (μ i * ν j)) := by
    rw [tableInformation_eq_sum p hp]
    simp_rw [hrow, hcol]
  have hsum :
      (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) =
      tableInformation p + 2 *
        (∑ i, ∑ j, p i j * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i)) := by
    rw [hinfo]
    simp only [mul_add, sum_add_distrib, mul_left_comm, mul_sum]
  rw [hweight, hsum, add_div, mul_div_assoc, add_div]
  simp only [neg_div, mul_div_assoc] at htimediv ⊢
  linarith

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

/-- Any fixed covering-information error is uniformly absorbed by a
positive loss once the precision is sufficiently small. -/
theorem exists_precision_threshold {C κ : ℝ} (hκ : 0 < κ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      C / Real.log (1 / e) < κ := by
  refine ⟨Real.exp (-((C + 1) / κ)), Real.exp_pos _, ?_⟩
  intro e he he0
  have he1 : e < 1 := lt_of_lt_of_le he0 (min_le_right _ _)
  have hlog := Real.log_lt_log he (lt_of_lt_of_le he0 (min_le_left _ _))
  rw [Real.log_exp] at hlog
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hbound : (C + 1) / κ < Real.log (1 / e) := by
    simpa only [one_div, Real.log_inv, neg_neg] using neg_lt_neg hlog
  have hmul := (div_lt_iff₀ hκ).mp hbound
  apply (div_lt_iff₀ hell).mpr
  nlinarith

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

/-- Differences of points in one rectangle lie in its doubled rectangle. -/
theorem rectangle_difference {u v z r : ℂ} {B A : ℝ}
    (hu : InRectangle u z r B A) (hv : InRectangle v z r B A) :
    InRectangle u v r (2 * B) (2 * A) := by
  have heq : (u - v) * r = (u - z) * r - (v - z) * r := by ring
  unfold InRectangle at *
  rw [heq]
  constructor
  · simp only [Complex.sub_re]
    exact (abs_sub _ _).trans (by linarith [hu.1, hv.1])
  · simp only [Complex.sub_im]
    exact (abs_sub _ _).trans (by linarith [hu.2, hv.2])

/-- Two normal constraints control the tangent coordinate when their
normal directions are separated. -/
theorem two_normals_control_tangent {x s : ℂ} {N : ℝ}
    (hsre : |s.re| ≤ 1) (hsim : 0 < |s.im|)
    (hx : |x.im| ≤ N) (hxs : |(x * s).im| ≤ N) :
    |x.re| ≤ 2 * N / |s.im| := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hx
  have heq : x.re * s.im = (x * s).im - x.im * s.re := by
    simp only [Complex.mul_im]
    ring
  apply (le_div_iff₀ hsim).mpr
  rw [← abs_mul, heq]
  calc
    |(x * s).im - x.im * s.re| ≤ |(x * s).im| + |x.im * s.re| := abs_sub _ _
    _ = |(x * s).im| + |x.im| * |s.re| := by rw [abs_mul]
    _ ≤ N + N * 1 := add_le_add hxs (mul_le_mul hx hsre (abs_nonneg _) hN)
    _ = 2 * N := by ring

/-- The intersection of two equal-width rectangles is contained in a
rectangle whose tangent width is inversely proportional to their angular
separation. The representative `v` may be any point of the intersection. -/
theorem rectangle_intersection_cover {u v z₁ z₂ r₁ r₂ : ℂ} {B A : ℝ}
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : 0 < |(r₂ / r₁).im|)
    (hu₁ : InRectangle u z₁ r₁ B A) (hv₁ : InRectangle v z₁ r₁ B A)
    (hu₂ : InRectangle u z₂ r₂ B A) (hv₂ : InRectangle v z₂ r₂ B A) :
    InRectangle u v r₁ (4 * A / |(r₂ / r₁).im|) (2 * A) := by
  have h₁ := rectangle_difference hu₁ hv₁
  have h₂ := rectangle_difference hu₂ hv₂
  have hr₁0 : r₁ ≠ 0 := by intro hr; simp [hr] at hr₁
  have hnorm : ‖r₂ / r₁‖ = 1 := by rw [norm_div, hr₁, hr₂, div_one]
  have heq : ((u - v) * r₁) * (r₂ / r₁) = (u - v) * r₂ := by
    field_simp
  have htan := two_normals_control_tangent
    ((Complex.abs_re_le_norm _).trans_eq hnorm) hangle h₁.2
    (by simpa only [heq] using h₂.2)
  refine ⟨?_, h₁.2⟩
  convert htan using 1
  ring

/-- A rotation's normal error is the sum of the old normal error and
the old tangent error multiplied by its sine. -/
theorem rotated_rectangle_bounds {x s : ℂ} {B A T : ℝ}
    (hsre : |s.re| ≤ 1) (hsim : |s.im| ≤ 1) (hsin : |s.im| ≤ T)
    (hxre : |x.re| ≤ B) (hxim : |x.im| ≤ A) :
    |(x * s).re| ≤ B + A ∧ |(x * s).im| ≤ B * T + A := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hxre
  have hA : 0 ≤ A := (abs_nonneg _).trans hxim
  constructor
  · simp only [Complex.mul_re]
    calc
      |x.re * s.re - x.im * s.im| ≤ |x.re * s.re| + |x.im * s.im| := abs_sub _ _
      _ = |x.re| * |s.re| + |x.im| * |s.im| := by simp only [abs_mul]
      _ ≤ B * 1 + A * 1 := add_le_add
        (mul_le_mul hxre hsre (abs_nonneg _) hB)
        (mul_le_mul hxim hsim (abs_nonneg _) hA)
      _ = B + A := by ring
  · simp only [Complex.mul_im]
    calc
      |x.re * s.im + x.im * s.re| ≤ |x.re * s.im| + |x.im * s.re| := abs_add_le _ _
      _ = |x.re| * |s.im| + |x.im| * |s.re| := by simp only [abs_mul]
      _ ≤ B * T + A * 1 := add_le_add
        (mul_le_mul hxre hsin (abs_nonneg _) hB)
        (mul_le_mul hxim hsre (abs_nonneg _) hA)
      _ = B * T + A := by ring

/-- Intersecting equal rectangles have a common coarsening at the
angular scale, with a fixed enlargement factor. -/
theorem rectangle_common_cover {u v z₁ z₂ r₁ r₂ : ℂ} {B A T : ℝ}
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : |(r₁ / r₂).im| ≤ T)
    (hAB : A ≤ B) (hAT : A ≤ B * T)
    (hv₁ : InRectangle v z₁ r₁ B A) (hv₂ : InRectangle v z₂ r₂ B A)
    (hu : InRectangle u z₁ r₁ B A ∨ InRectangle u z₂ r₂ B A) :
    InRectangle u v r₁ (4 * B) (4 * (B * T)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hv₁.1
  have hA : 0 ≤ A := (abs_nonneg _).trans hv₁.2
  rcases hu with hu | hu
  · have hd := rectangle_difference hu hv₁
    exact ⟨hd.1.trans (by linarith), hd.2.trans (by nlinarith)⟩
  · have hd := rectangle_difference hu hv₂
    have hr₂0 : r₂ ≠ 0 := by intro hr; simp [hr] at hr₂
    have hnorm : ‖r₁ / r₂‖ = 1 := by rw [norm_div, hr₁, hr₂, div_one]
    have hrot := rotated_rectangle_bounds
      ((Complex.abs_re_le_norm _).trans_eq hnorm)
      ((Complex.abs_im_le_norm _).trans_eq hnorm) hangle hd.1 hd.2
    have heq : ((u - v) * r₂) * (r₁ / r₂) = (u - v) * r₁ := by field_simp
    rw [heq] at hrot
    exact ⟨hrot.1.trans (by linarith), hrot.2.trans (by nlinarith)⟩

/-- The aperture weights of the common and intersection rectangles
gain exactly `2γ(e-v)` over the original pair. -/
theorem rectangle_weight_gain (γ b e v : ℝ) :
    apertureWeight γ (b + e - v) (b + e) + apertureWeight γ b (b + v) -
      2 * apertureWeight γ b (b + e) = 2 * γ * (e - v) := by
  unfold apertureWeight
  ring

/-- The intersection shape in depth coordinates. -/
theorem rectangle_intersection_depths {u v z₁ z₂ r₁ r₂ : ℂ} {ε b e d : ℝ}
    (hε : 0 < ε) (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : ε ^ d ≤ |(r₂ / r₁).im|)
    (hu₁ : InRectangle u z₁ r₁ (ε ^ b) (ε ^ (b + e)))
    (hv₁ : InRectangle v z₁ r₁ (ε ^ b) (ε ^ (b + e)))
    (hu₂ : InRectangle u z₂ r₂ (ε ^ b) (ε ^ (b + e)))
    (hv₂ : InRectangle v z₂ r₂ (ε ^ b) (ε ^ (b + e))) :
    InRectangle u v r₁ (4 * ε ^ (b + e - d)) (2 * ε ^ (b + e)) := by
  have hsin : 0 < |(r₂ / r₁).im| := (Real.rpow_pos_of_pos hε d).trans_le hangle
  have hc := rectangle_intersection_cover hr₁ hr₂ hsin hu₁ hv₁ hu₂ hv₂
  refine ⟨hc.1.trans ?_, hc.2⟩
  calc
    4 * ε ^ (b + e) / |(r₂ / r₁).im| ≤ 4 * ε ^ (b + e) / ε ^ d :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hε d) hangle
    _ = 4 * ε ^ (b + e - d) := by rw [Real.rpow_sub hε]; ring

/-- The common coarsening shape in depth coordinates. -/
theorem rectangle_common_depths {u v z₁ z₂ r₁ r₂ : ℂ} {ε b e d : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : |(r₁ / r₂).im| ≤ ε ^ d)
    (hv₁ : InRectangle v z₁ r₁ (ε ^ b) (ε ^ (b + e)))
    (hv₂ : InRectangle v z₂ r₂ (ε ^ b) (ε ^ (b + e)))
    (hu : InRectangle u z₁ r₁ (ε ^ b) (ε ^ (b + e)) ∨
      InRectangle u z₂ r₂ (ε ^ b) (ε ^ (b + e))) :
    InRectangle u v r₁ (4 * ε ^ b) (4 * ε ^ (b + d)) := by
  have hAB : ε ^ (b + e) ≤ ε ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hAT : ε ^ (b + e) ≤ ε ^ b * ε ^ d := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hc := rectangle_common_cover hr₁ hr₂ hangle hAB hAT hv₁ hv₂ hu
  simpa only [← Real.rpow_add hε] using hc

end Submission.Lib.BR3Transport

/-!
The time-anchor identity also implements the informal interface observation
posted on o032 by x0075 at 2026-10-20T12:34Z. The Lean proofs are written here
from that identity and Mathlib.
-/

namespace Submission.Lib.BR3Transport

/-- Moving the time anchor by at most `P` moves its position center by
the same time displacement times the velocity center. The uncertainty
is at most doubled, even for anisotropic rectangles. -/
theorem rectangle_shift_time {V A z w r : ℂ} {c c' B F P : ℝ}
    (hshift : |c' - c| ≤ P)
    (hv : InRectangle V z r B F)
    (hp : InRectangle (A + c • V) w r (B * P) (F * P)) :
    InRectangle (A + c' • V) (w + (c' - c) • z) r (2 * (B * P)) (2 * (F * P)) := by
  have heq : (A + c' • V - (w + (c' - c) • z)) * r =
      (A + c • V - w) * r + (c' - c) • ((V - z) * r) := by
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring
  unfold InRectangle at *
  rw [heq]
  constructor
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    calc
      |((A + c • V - w) * r).re + (c' - c) * ((V - z) * r).re|
          ≤ |((A + c • V - w) * r).re| + |(c' - c) * ((V - z) * r).re| :=
        abs_add_le _ _
      _ ≤ B * P + P * B := by
        rw [abs_mul]
        exact add_le_add hp.1 (mul_le_mul hshift hv.1 (abs_nonneg _) (le_trans (abs_nonneg _) hshift))
      _ = 2 * (B * P) := by ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    calc
      |((A + c • V - w) * r).im + (c' - c) * ((V - z) * r).im|
          ≤ |((A + c • V - w) * r).im| + |(c' - c) * ((V - z) * r).im| :=
        abs_add_le _ _
      _ ≤ F * P + P * F := by
        rw [abs_mul]
        exact add_le_add hp.2 (mul_le_mul hshift hv.2 (abs_nonneg _) (le_trans (abs_nonneg _) hshift))
      _ = 2 * (F * P) := by ring

/-- The rounded time index has exactly the same equality classes as the
original separated time labels. -/
theorem rounded_time_eq_iff {m : ℕ} (c : Fin m → ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hc : ∀ j, 0 ≤ c j)
    (hsep : ∀ j k, c j ≠ c k → Δ ≤ |c j - c k|) (j k : Fin m) :
    ⌊c j / δ⌋₊ = ⌊c k / δ⌋₊ ↔ c j = c k := by
  classical
  constructor
  · have hinj := separated_nat_floor_injOn (Finset.univ.image c) hδ
      (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hc i)
      (by
        intro x hx y hy hxy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hy
        exact hδΔ.trans (hsep i l hxy))
    exact hinj (Finset.mem_image_of_mem c (Finset.mem_univ j))
      (Finset.mem_image_of_mem c (Finset.mem_univ k))
  · intro hjk
    rw [hjk]

/-- Rounding separated times preserves the conditional-time logarithm
term exactly, including repeated column labels. -/
theorem rounded_time_log_sum_eq {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (c : Fin m → ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hc : ∀ j, 0 ≤ c j)
    (hsep : ∀ j k, c j ≠ c k → Δ ≤ |c j - c k|) :
    (∑ i, ∑ j, p i j * Real.log
      ((∑ k, if ⌊c k / δ⌋₊ = ⌊c j / δ⌋₊ then p i k else 0) / μ i)) =
    ∑ i, ∑ j, p i j * Real.log
      ((∑ k, if c k = c j then p i k else 0) / μ i) := by
  simp only [rounded_time_eq_iff c hδ hδΔ hc hsep]

end Submission.Lib.BR3Transport

namespace Submission.Lib.BR3Transport

open Finset

/-- Refining an aperture label leaves all aggregated time masses unchanged. -/
theorem fiberMass_refineTable {α β κ X : Type*} [Fintype β] [Fintype κ]
    [DecidableEq κ] [DecidableEq X] (p : α → β → ℝ) (d : α → β → κ)
    (c : β → X) (i : α) (x : X) :
    fiberMass (refineTable p d i) (fun jk => c jk.1) x = fiberMass (p i) c x := by
  simp [fiberMass, refineTable, Fintype.sum_prod_type, sum_ite_irrel]

/-- In particular, the conditional-time contribution is unchanged by a
deterministic finite tag, even when the tag depends on the particle. -/
theorem conditional_time_refineTable_eq {α β κ X : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] [DecidableEq X]
    (p : α → β → ℝ) (d : α → β → κ) (μ : α → ℝ) (c : β → X) :
    (∑ i, ∑ jk, refineTable p d i jk * Real.log
      (fiberMass (refineTable p d i) (fun jk => c jk.1) (c jk.1) / μ i)) =
      ∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / μ i) := by
  simp_rw [fiberMass_refineTable]
  simp [refineTable, Fintype.sum_prod_type, ite_mul]

/-- The finite score in entropy form. The time map may have repeated
values, and the particle labels may contain arbitrary extra information. -/
noncomputable def transportScore {α β X : Type*} [Fintype α] [Fintype β]
    [DecidableEq X] (e : ℝ) (w : β → ℝ) (p : α → β → ℝ) (μ : α → ℝ)
    (c : β → X) : ℝ :=
  (∑ i, ∑ j, p i j * w j) - tableInformation p / Real.log (1 / e) -
    2 * (∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / μ i)) /
      Real.log (1 / e)

/-- Adding a finite deterministic tag can reduce the transport score by
at most its normalized log-cardinality. This justifies fixed finite
rectangle coverings in every column. -/
theorem transportScore_refineTable_le {α β κ X : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] [DecidableEq X]
    (p : α → β → ℝ) (d : α → β → κ) (μ : α → ℝ) (c : β → X)
    (w : β → ℝ) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (hp : ∀ i j, 0 ≤ p i j) :
    transportScore e w p μ c ≤
      transportScore e (fun jk => w jk.1) (refineTable p d) μ (fun jk => c jk.1) +
        (∑ i, ∑ j, p i j) * Real.log (Fintype.card κ) / Real.log (1 / e) := by
  have hinfo := tableInformation_refineTable_le p d hp
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hdinfo := div_le_div_of_nonneg_right hinfo hell.le
  rw [add_div] at hdinfo
  unfold transportScore
  rw [conditional_time_refineTable_eq]
  have hw : (∑ i, ∑ jk, refineTable p d i jk * w jk.1) = ∑ i, ∑ j, p i j * w j := by
    simp [refineTable, Fintype.sum_prod_type, ite_mul]
  rw [hw]
  linarith

end Submission.Lib.BR3Transport
