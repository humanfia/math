/-
Weighted prefix conditioning and actual information errors for row-population classes.

Adapted from: here:o151
Own proofs by x0819 in WeightedPrefixLaw.lean and WeightedPrefixInformation.lean,
branch x0819 commit ca2bc25da35c. Motivation from x0827's o209 weighted-window
normalization finding at 2026-10-20 23:17Z; no formal code taken from that work.
Imports Mathlib and the accepted BR3PacketFinite.Information table identity.
No obligation module or open input is imported. Original point references,
row probabilities and tag marginals are explicit throughout.
-/
import Mathlib
import Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3WeightedPrefixLaw

noncomputable section

open scoped BigOperators

/- Own finite-law proofs by x0819, prompted by x0827's o209 finding at
2026-10-20 23:17Z: anisotropic charts must use the actual weighted window
law, not substitute an original unweighted point support. -/

/-- Actual users of one tag; `a x` is its probability in the row at `x`. -/
def users {X : Type*} (P : Finset X) (a : X → ℝ) : Finset X := by
  classical
  exact P.filter (fun x => 0 < a x)

/-- Original point-reference mass of the actual tag users. -/
def userMass {X : Type*} (P : Finset X) (w a : X → ℝ) : ℝ :=
  ∑ x ∈ users P a, w x

/-- Tag marginal under the original point law and original row laws. -/
def tagMass {X : Type*} (P : Finset X) (w a : X → ℝ) : ℝ :=
  ∑ x ∈ P, w x * a x

theorem userMass_const {X : Type*} (P : Finset X) (a : X → ℝ) (c : ℝ) :
    userMass P (fun _ => c) a = c * (users P a).card := by
  simp only [userMass, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem tagMass_const {X : Type*} (P : Finset X) (a : X → ℝ) (c : ℝ) :
    tagMass P (fun _ => c) a = c * ∑ x ∈ P, a x := by
  simp only [tagMass, Finset.mul_sum]

theorem tagMass_eq_sum_users {X : Type*} (P : Finset X) (w a : X → ℝ)
    (ha : ∀ x ∈ P, 0 ≤ a x) :
    tagMass P w a = ∑ x ∈ users P a, w x * a x := by
  classical
  unfold tagMass
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hnot
  have hapos : ¬ 0 < a x := by simpa only [users, Finset.mem_filter, hx, true_and] using hnot
  have hazero : a x = 0 := le_antisymm (le_of_not_gt hapos) (ha x hx)
  simp only [hazero, mul_zero]

/-- Pigeonholing row tag probabilities in `[r,K*r]` compares the actual
tag marginal to original user mass, with precisely that class factor. -/
theorem tagMass_bounds {X : Type*} (P : Finset X) (w a : X → ℝ) (r K : ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r) :
    r * userMass P w a ≤ tagMass P w a ∧
      tagMass P w a ≤ K * r * userMass P w a := by
  classical
  rw [tagMass_eq_sum_users P w a ha]
  have hweight : ∀ x ∈ users P a, 0 ≤ w x :=
    fun x hx => hw x (Finset.mem_filter.mp hx).1
  constructor
  · calc
      r * userMass P w a = ∑ x ∈ users P a, w x * r := by
        simp only [userMass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ _ := Finset.sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_left (hrow x hx).1 (hweight x hx))
  · calc
      _ ≤ ∑ x ∈ users P a, w x * (K * r) := Finset.sum_le_sum
        (fun x hx => mul_le_mul_of_nonneg_left (hrow x hx).2 (hweight x hx))
      _ = K * r * userMass P w a := by
        simp only [userMass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring

/-- Exact constant row tag mass gives exact original-reference conditioning,
including nonuniform point reference laws and arbitrary mixtures in a row. -/
theorem tagMass_eq_of_constant {X : Type*} (P : Finset X) (w a : X → ℝ) (r : ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, a x = r) :
    tagMass P w a = r * userMass P w a := by
  have h := tagMass_bounds P w a r 1 hw ha (by
    intro x hx
    rw [hrow x hx]
    constructor <;> simp)
  simp only [one_mul] at h
  exact le_antisymm h.2 h.1

theorem conditioning_density_of_constant {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r : ℝ} (hr : 0 < r) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, a x = r) {x : X} (hx : x ∈ users P a) :
    a x / tagMass P w a = (userMass P w a)⁻¹ := by
  rw [hrow x hx, tagMass_eq_of_constant P w a r hw ha hrow]
  field_simp

theorem information_density_of_constant {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r : ℝ} (hr : 0 < r) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, a x = r) {x : X} (hx : x ∈ users P a) :
    Real.log (a x / tagMass P w a) = -Real.log (userMass P w a) := by
  rw [conditioning_density_of_constant P w a hr husers hw ha hrow hx, Real.log_inv]

/-- For a population class the original conditioning density is within a
factor `K` of conditioning the original reference law on its actual users. -/
theorem conditioning_density_bounds {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r)
    {x : X} (hx : x ∈ users P a) :
    1 / (K * userMass P w a) ≤ a x / tagMass P w a ∧
      a x / tagMass P w a ≤ K / userMass P w a := by
  have hmass := tagMass_bounds P w a r K hw ha hrow
  have htag : 0 < tagMass P w a := (mul_pos hr husers).trans_le hmass.1
  have hKU : 0 < K * userMass P w a := mul_pos hK husers
  constructor
  · apply (div_le_div_iff₀ hKU htag).mpr
    have hmul := mul_le_mul_of_nonneg_right (hrow x hx).1 hKU.le
    nlinarith only [hmass.2, hmul]
  · apply (div_le_div_iff₀ htag husers).mpr
    have hmul₁ := mul_le_mul_of_nonneg_right (hrow x hx).2 husers.le
    have hmul₂ := mul_le_mul_of_nonneg_left hmass.1 hK.le
    nlinarith only [hmul₁, hmul₂]

/-- Actual likelihood information differs from the poverty of the original
reference user mass by at most `log K`. There is no graph-law substitution. -/
theorem information_density_bounds {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r)
    {x : X} (hx : x ∈ users P a) :
    -Real.log (userMass P w a) - Real.log K ≤ Real.log (a x / tagMass P w a) ∧
      Real.log (a x / tagMass P w a) ≤ -Real.log (userMass P w a) + Real.log K := by
  have hdensity := conditioning_density_bounds P w a hr hK husers hw ha hrow hx
  have hmass := tagMass_bounds P w a r K hw ha hrow
  have htag : 0 < tagMass P w a := (mul_pos hr husers).trans_le hmass.1
  have hapos : 0 < a x := hr.trans_le (hrow x hx).1
  have hlower := Real.log_le_log (by positivity : 0 < 1 / (K * userMass P w a)) hdensity.1
  have hupper := Real.log_le_log (div_pos hapos htag) hdensity.2
  rw [Real.log_div hK.ne' husers.ne'] at hupper
  rw [one_div, Real.log_inv, Real.log_mul hK.ne' husers.ne'] at hlower
  constructor <;> linarith

/-- A ball or prefix event is controlled by its actual original-reference
mass on the tag users. This applies unchanged to arbitrary weighted row
mixtures and charges only the row population-class factor `K`. -/
theorem conditioned_event_bound {X : Type*} (P E : Finset X) (w a : X → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r) (hEP : E ⊆ P) :
    tagMass E w a / tagMass P w a ≤ K * userMass E w a / userMass P w a := by
  classical
  have hmass := tagMass_bounds P w a r K hw ha hrow
  have htag : 0 < tagMass P w a := (mul_pos hr husers).trans_le hmass.1
  have hEusers : users E a ⊆ users P a := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hEP hx'.1, hx'.2⟩
  have hmassE := tagMass_bounds E w a r K
    (fun x hx => hw x (hEP hx)) (fun x hx => ha x (hEP hx))
    (fun x hx => hrow x (hEusers hx))
  have hEnonneg : 0 ≤ userMass E w a := Finset.sum_nonneg
    (fun x hx => hw x (hEP (Finset.mem_filter.mp hx).1))
  apply (div_le_div_iff₀ htag husers).mpr
  have hmul₁ := mul_le_mul_of_nonneg_right hmassE.2 husers.le
  have hmul₂ := mul_le_mul_of_nonneg_left hmass.1 (mul_nonneg hK.le hEnonneg)
  nlinarith only [hmul₁, hmul₂]

/-- For a uniform window-point law, the weighted conditional event bound
has the actual USER-CELL counts in numerator and denominator. Underlying
fine-point counts are never substituted for these window-cell counts. -/
theorem conditioned_event_bound_uniform {X : Type*} (P E : Finset X) (a : X → ℝ)
    (hP : P.Nonempty) (hU : (users P a).Nonempty)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r) (hEP : E ⊆ P) :
    tagMass E (fun _ => 1 / (P.card : ℝ)) a /
        tagMass P (fun _ => 1 / (P.card : ℝ)) a ≤
      K * (users E a).card / (users P a).card := by
  have hPc : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hUc : 0 < ((users P a).card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have husers : 0 < userMass P (fun _ => 1 / (P.card : ℝ)) a := by
    rw [userMass_const]
    positivity
  have hbound := conditioned_event_bound P E (fun _ => 1 / (P.card : ℝ)) a
    hr hK husers (fun _ _ => by positivity) ha hrow hEP
  rw [userMass_const, userMass_const] at hbound
  convert hbound using 1
  field_simp

/-- A tag's logarithmic-table contribution relative to the original point reference. -/
def columnInformation {X : Type*} (P : Finset X) (w a : X → ℝ) : ℝ :=
  ∑ x ∈ P, w x * a x * Real.log (a x / tagMass P w a)

theorem columnInformation_eq_sum_users {X : Type*} (P : Finset X) (w a : X → ℝ)
    (ha : ∀ x ∈ P, 0 ≤ a x) :
    columnInformation P w a =
      ∑ x ∈ users P a, w x * a x * Real.log (a x / tagMass P w a) := by
  classical
  have h := tagMass_eq_sum_users P
    (fun x => w x * Real.log (a x / tagMass P w a)) a ha
  change (∑ x ∈ P, (w x * Real.log (a x / tagMass P w a)) * a x) =
    ∑ x ∈ users P a, (w x * Real.log (a x / tagMass P w a)) * a x at h
  calc
    _ = ∑ x ∈ P, (w x * Real.log (a x / tagMass P w a)) * a x := by
      unfold columnInformation
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- A dyadic population class can be used directly in the original
information sum. Exact equality of all occupied row probabilities is not
needed: the entire tag costs at most its original marginal times `log K`. -/
theorem columnInformation_bounds {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (husers : 0 < userMass P w a)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r) :
    tagMass P w a * (-Real.log (userMass P w a) - Real.log K) ≤
        columnInformation P w a ∧
      columnInformation P w a ≤
        tagMass P w a * (-Real.log (userMass P w a) + Real.log K) := by
  classical
  rw [columnInformation_eq_sum_users P w a ha, tagMass_eq_sum_users P w a ha]
  constructor
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    have hlog := information_density_bounds P w a hr hK husers hw ha hrow hx
    simp only [tagMass_eq_sum_users P w a ha] at hlog
    have hxP := (Finset.mem_filter.mp hx).1
    exact mul_le_mul_of_nonneg_left hlog.1 (mul_nonneg (hw x hxP) (ha x hxP))
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x hx
    have hlog := information_density_bounds P w a hr hK husers hw ha hrow hx
    simp only [tagMass_eq_sum_users P w a ha] at hlog
    have hxP := (Finset.mem_filter.mp hx).1
    exact mul_le_mul_of_nonneg_left hlog.2 (mul_nonneg (hw x hxP) (ha x hxP))

/-- Empty tag columns contribute zero and need no positive-mass assumption. -/
theorem columnInformation_bounds_allow_zero {X : Type*} (P : Finset X) (w a : X → ℝ)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, 0 ≤ a x)
    (hrow : ∀ x ∈ users P a, r ≤ a x ∧ a x ≤ K * r) :
    tagMass P w a * (-Real.log (userMass P w a) - Real.log K) ≤
        columnInformation P w a ∧
      columnInformation P w a ≤
        tagMass P w a * (-Real.log (userMass P w a) + Real.log K) := by
  classical
  have hnonneg : 0 ≤ userMass P w a :=
    Finset.sum_nonneg (fun x hx => hw x (Finset.mem_filter.mp hx).1)
  by_cases hzero : userMass P w a = 0
  · have hmass := tagMass_bounds P w a r K hw ha hrow
    simp only [hzero, mul_zero] at hmass
    have htag : tagMass P w a = 0 := le_antisymm hmass.2 hmass.1
    have hinfo : columnInformation P w a = 0 := by
      simp only [columnInformation, htag, div_zero, Real.log_zero, mul_zero,
        Finset.sum_const_zero]
    simp only [htag, hinfo, zero_mul, le_refl, and_self]
  · have hpos : 0 < userMass P w a := by
      by_contra h
      exact hzero (le_antisymm (le_of_not_gt h) hnonneg)
    exact columnInformation_bounds P w a hr hK hpos hw ha hrow

/-- The normalized information-sum bound includes unused tag labels. -/
theorem sum_columnInformation_error_allow_zero {X B : Type*} (P : Finset X) (T : Finset B)
    (w : X → ℝ) (a : X → B → ℝ) (r : B → ℝ) {K : ℝ} (hK : 0 < K)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, ∀ b ∈ T, 0 ≤ a x b)
    (hr : ∀ b ∈ T, 0 < r b)
    (hrow : ∀ b ∈ T, ∀ x ∈ users P (fun x => a x b),
      r b ≤ a x b ∧ a x b ≤ K * r b)
    (htotal : ∑ b ∈ T, tagMass P w (fun x => a x b) = 1) :
    |(∑ b ∈ T, columnInformation P w (fun x => a x b)) -
        ∑ b ∈ T, tagMass P w (fun x => a x b) *
          (-Real.log (userMass P w (fun x => a x b)))| ≤ Real.log K := by
  classical
  have hlower := Finset.sum_le_sum (s := T) (fun b hb =>
    (columnInformation_bounds_allow_zero P w (fun x => a x b) (hr b hb) hK
      hw (fun x hx => ha x hx b hb) (hrow b hb)).1)
  have hupper := Finset.sum_le_sum (s := T) (fun b hb =>
    (columnInformation_bounds_allow_zero P w (fun x => a x b) (hr b hb) hK
      hw (fun x hx => ha x hx b hb) (hrow b hb)).2)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul] at hlower
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htotal, one_mul] at hupper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- When the tag marginals sum to one, population-class errors cost
only `log K` in total. Both sums retain the original tag marginal weights. -/
theorem sum_columnInformation_error {X B : Type*} (P : Finset X) (T : Finset B)
    (w : X → ℝ) (a : X → B → ℝ) (r : B → ℝ) {K : ℝ} (hK : 0 < K)
    (hw : ∀ x ∈ P, 0 ≤ w x) (ha : ∀ x ∈ P, ∀ b ∈ T, 0 ≤ a x b)
    (hr : ∀ b ∈ T, 0 < r b)
    (_husers : ∀ b ∈ T, 0 < userMass P w (fun x => a x b))
    (hrow : ∀ b ∈ T, ∀ x ∈ users P (fun x => a x b),
      r b ≤ a x b ∧ a x b ≤ K * r b)
    (htotal : ∑ b ∈ T, tagMass P w (fun x => a x b) = 1) :
    |(∑ b ∈ T, columnInformation P w (fun x => a x b)) -
        ∑ b ∈ T, tagMass P w (fun x => a x b) *
          (-Real.log (userMass P w (fun x => a x b)))| ≤ Real.log K := by
  exact sum_columnInformation_error_allow_zero P T w a r hK hw ha hr hrow htotal

end

end Submission.Lib.BR3WeightedPrefixLaw


namespace Submission.Lib.BR3WeightedPrefixLaw

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

/-- The original normalized point/row law has exactly the logarithmic
column sum used by the weighted-prefix normalization. Zero reference
weights and zero row entries are included without changing the law. -/
theorem mutualInformation_eq_columns
    {X B : Type*} [Fintype X] [Fintype B]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (w : X → ℝ) (a : X → B → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwtotal : ∑ x, w x = 1)
    (ha : ∀ x b, 0 ≤ a x b) (hrows : ∀ x, ∑ b, a x b = 1) :
    mutualInformation (tableMeasure (fun q : X × B => w q.1 * a q.1 q.2))
        Prod.fst Prod.snd =
      ∑ b, columnInformation Finset.univ w (fun x => a x b) := by
  classical
  have hrow (x : X) : (∑ b, w x * a x b) = w x := by
    rw [← Finset.mul_sum, hrows x, mul_one]
  have htotal : (∑ x, ∑ b, w x * a x b) = 1 := by
    simp only [hrow]
    exact hwtotal
  rw [mutual_product_table_eq (fun x b => w x * a x b)
    (fun x b => mul_nonneg (hw x) (ha x b)) htotal]
  simp only [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold columnInformation
  apply Finset.sum_congr rfl
  intro x _
  change w x * a x b * Real.log ((w x * a x b) /
      (w x * tagMass Finset.univ w (fun x => a x b))) =
    w x * a x b * Real.log (a x b / tagMass Finset.univ w (fun x => a x b))
  by_cases hzero : w x = 0
  · simp only [hzero, zero_mul]
  · have hratio : (w x * a x b) / (w x * tagMass Finset.univ w (fun x => a x b)) =
        a x b / tagMass Finset.univ w (fun x => a x b) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        _ = (w x * (w x)⁻¹) *
            (a x b * (tagMass Finset.univ w (fun x => a x b))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hzero, one_mul]
    rw [hratio]

/-- For the actual original point/row probability measure, the total
information error of a population class is at most `log K`, including
unused tag labels. All row normalizations are hypotheses; no alternative
point marginal is substituted. -/
theorem mutualInformation_error_of_row_classes
    {X B : Type*} [Fintype X] [Fintype B]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (w : X → ℝ) (a : X → B → ℝ) (r : B → ℝ) {K : ℝ} (hK : 0 < K)
    (hw : ∀ x, 0 ≤ w x) (hwtotal : ∑ x, w x = 1)
    (ha : ∀ x b, 0 ≤ a x b) (hrows : ∀ x, ∑ b, a x b = 1)
    (hr : ∀ b, 0 < r b)
    (hclass : ∀ b, ∀ x ∈ users Finset.univ (fun x => a x b),
      r b ≤ a x b ∧ a x b ≤ K * r b) :
    |mutualInformation (tableMeasure (fun q : X × B => w q.1 * a q.1 q.2))
        Prod.fst Prod.snd -
      ∑ b, tagMass Finset.univ w (fun x => a x b) *
        (-Real.log (userMass Finset.univ w (fun x => a x b)))| ≤ Real.log K := by
  classical
  rw [mutualInformation_eq_columns w a hw hwtotal ha hrows]
  have htotal : (∑ b, tagMass Finset.univ w (fun x => a x b)) = 1 := by
    unfold tagMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrows, mul_one]
    exact hwtotal
  exact sum_columnInformation_error_allow_zero Finset.univ Finset.univ w a r hK
    (fun x _ => hw x) (fun x _ b _ => ha x b) (fun b _ => hr b)
    (fun b _ => hclass b) htotal

end Submission.Lib.BR3WeightedPrefixLaw
