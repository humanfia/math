module

public import Poincare.Geometrization.Chapter04.PairedCorrection

@[expose] public section

/-!
# GC blueprint, Chapter 4: largest-residual correction

This file formalizes AC22.  It defines the paired distance map and its
finite-dimensional `ℓ¹` residual, selects a coordinate of largest residual,
and applies AC21 in the sign that cannot overshoot the target.  The resulting
point satisfies both the uniform contraction and displacement-budget bounds.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

def pairedDistanceMap
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (z : X) (i : Fin m) : ℝ :=
  dist z (P.anchor i false)

def pairedResidual
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (w : Fin m → ℝ)
    (z : X) (i : Fin m) : ℝ :=
  |pairedDistanceMap P z i - w i|

def pairedResidualError
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (w : Fin m → ℝ)
    (z : X) : ℝ :=
  ∑ i, pairedResidual P w z i

noncomputable def largestPairedResidual
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (P : PairedPacket X m δ a A)
    (w : Fin m → ℝ) (z : X) : ℝ :=
  let values := Finset.univ.image (pairedResidual P w z)
  values.max' (by
    obtain ⟨i⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact ⟨pairedResidual P w z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

theorem exists_eq_largestPairedResidual
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (P : PairedPacket X m δ a A)
    (w : Fin m → ℝ) (z : X) :
    ∃ i : Fin m,
      pairedResidual P w z i = largestPairedResidual hm P w z ∧
      ∀ j : Fin m, pairedResidual P w z j ≤ largestPairedResidual hm P w z := by
  let values := Finset.univ.image (pairedResidual P w z)
  have hvalues : values.Nonempty := by
    obtain ⟨i⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact ⟨pairedResidual P w z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hmem := Finset.max'_mem values hvalues
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  refine ⟨i, ?_, ?_⟩
  · simpa [largestPairedResidual, values, hvalues] using hi
  · intro j
    have hj : pairedResidual P w z j ∈ values :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have := Finset.le_max' values _ hj
    simpa [largestPairedResidual, values, hvalues] using this

noncomputable def pairedCorrectionMu (m : ℕ) (δ : ℝ) : ℝ :=
  1 - 3 * δ ^ 2 - 6 * ((m : ℝ) - 1) * δ

noncomputable def pairedCorrectionLambda (m : ℕ) (δ : ℝ) : ℝ :=
  1 - pairedCorrectionMu m δ / m

theorem pairedCorrectionMu_bounds
    {m : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m)) :
    9 / 10 ≤ pairedCorrectionMu m δ ∧ pairedCorrectionMu m δ < 1 := by
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmReal
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hden : (100 : ℝ) ≤ 100 * m := by nlinarith
  have hfrac : (1 : ℝ) / (100 * m) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hδsmall : δ ≤ 1 / 100 := hδm.trans hfrac
  have hδsq : δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hmone : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hmReal
  have hmul := mul_le_mul_of_nonneg_left hδm hmone
  have hratio : ((m : ℝ) - 1) / m ≤ 1 :=
    (div_le_one hmpos).mpr (by linarith)
  have hcross : ((m : ℝ) - 1) * δ ≤ 1 / 100 := by
    calc
      ((m : ℝ) - 1) * δ ≤
          ((m : ℝ) - 1) * (1 / (100 * m)) := hmul
      _ = (1 / 100) * (((m : ℝ) - 1) / m) := by
        field_simp
      _ ≤ 1 / 100 := by
        nlinarith
  constructor
  · unfold pairedCorrectionMu
    nlinarith
  · unfold pairedCorrectionMu
    nlinarith [sq_pos_of_pos hδ, mul_nonneg hmone hδ.le]

theorem pairedCorrectionLambda_bounds
    {m : ℕ} {δ : ℝ} (hm : 1 ≤ m)
    (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m)) :
    0 ≤ pairedCorrectionLambda m δ ∧ pairedCorrectionLambda m δ < 1 := by
  obtain ⟨hmuLower, hmuUpper⟩ := pairedCorrectionMu_bounds hm hδ hδm
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmReal
  have hmuPos : 0 < pairedCorrectionMu m δ := by linarith
  have hdivPos : 0 < pairedCorrectionMu m δ / m := div_pos hmuPos hmpos
  have hdivLe : pairedCorrectionMu m δ / m ≤ 1 :=
    (div_le_one hmpos).mpr (hmuUpper.le.trans hmReal)
  unfold pairedCorrectionLambda
  constructor <;> linarith

theorem pairedResidual_sum_decrease
    {m : ℕ} {i : Fin m} {δ h : ℝ} {r₀ r₁ : Fin m → ℝ}
    (hi : r₀ i = h)
    (hselected : r₁ i ≤ r₀ i - (1 - 3 * δ ^ 2) * h)
    (hother : ∀ j : Fin m, j ≠ i → r₁ j ≤ r₀ j + 6 * δ * h) :
    ∑ j, r₁ j ≤ ∑ j, r₀ j - pairedCorrectionMu m δ * h := by
  have hrest : (∑ j ∈ Finset.univ.erase i, r₁ j) ≤
      (∑ j ∈ Finset.univ.erase i, (r₀ j + 6 * δ * h)) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hother j (Finset.mem_erase.mp hj).1
  rw [Finset.sum_add_distrib] at hrest
  have hcard : (Finset.univ.erase i).card = m - 1 := by simp
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hrest
  have hsum₁ := Finset.sum_erase_add Finset.univ r₁ (Finset.mem_univ i)
  have hsum₀ := Finset.sum_erase_add Finset.univ r₀ (Finset.mem_univ i)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro hm0
    subst m
    exact Fin.elim0 i)
  rw [Nat.cast_sub hm] at hrest
  have hone : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hone] at hrest
  calc
    ∑ j, r₁ j = (∑ j ∈ Finset.univ.erase i, r₁ j) + r₁ i := hsum₁.symm
    _ ≤ ((∑ j ∈ Finset.univ.erase i, r₀ j) +
          ((m : ℝ) - 1) * (6 * δ * h)) +
        (r₀ i - (1 - 3 * δ ^ 2) * h) :=
      add_le_add hrest hselected
    _ = ∑ j, r₀ j - pairedCorrectionMu m δ * h := by
      rw [← hsum₀, hi]
      unfold pairedCorrectionMu
      ring

theorem pairedResidualError_le_card_mul_largest
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (P : PairedPacket X m δ a A)
    (w : Fin m → ℝ) (z : X) :
    pairedResidualError P w z ≤
      m * largestPairedResidual hm P w z := by
  obtain ⟨i, hi, hmax⟩ := exists_eq_largestPairedResidual hm P w z
  unfold pairedResidualError
  calc
    ∑ j, pairedResidual P w z j ≤
        ∑ _j : Fin m, largestPairedResidual hm P w z := by
      exact Finset.sum_le_sum fun j _ ↦ hmax j
    _ = m * largestPairedResidual hm P w z := by simp

structure LargestResidualCorrection
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (P : PairedPacket X m δ a A)
    (w : Fin m → ℝ) (x : X) where
  point : X
  point_mem_domain : point ∈ P.domain
  distance_eq : dist x point = largestPairedResidual hm P w x
  error_contracts :
    pairedResidualError P w point ≤
      pairedCorrectionLambda m δ * pairedResidualError P w x
  displacement_budget :
    pairedCorrectionMu m δ * dist x point ≤
      pairedResidualError P w x - pairedResidualError P w point

set_option maxHeartbeats 800000 in
/-- **AC22, largest-residual correction with a displacement budget.** -/
theorem exists_largestResidualCorrection
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {m : ℕ} {a A δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A) (w : Fin m → ℝ)
    {x : X} (hx : x ∈ P.domain)
    (herrorPos : 0 < pairedResidualError P w x)
    (hscale : largestPairedResidual hm P w x ≤ pairedCorrectionScale δ a A)
    (hball : Metric.closedBall x (largestPairedResidual hm P w x) ⊆ P.domain) :
    Nonempty (LargestResidualCorrection hm P w x) := by
  let h : ℝ := largestPairedResidual hm P w x
  obtain ⟨i, hi, hmax⟩ := exists_eq_largestPairedResidual hm P w x
  have herrLe : pairedResidualError P w x ≤ m * h := by
    simpa [h] using pairedResidualError_le_card_mul_largest hm P w x
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hmReal
  have hhpos : 0 < h := by
    by_contra hh
    have hhle : h ≤ 0 := le_of_not_gt hh
    have : pairedResidualError P w x ≤ 0 := by
      have hmnonneg : (0 : ℝ) ≤ m := hmpos.le
      exact herrLe.trans (mul_nonpos_of_nonneg_of_nonpos hmnonneg hhle)
    linarith
  let side : Bool := if pairedDistanceMap P x i > w i then false else true
  obtain ⟨move⟩ := exists_pairedCorrectionMove hX hm hδ hδm ha haA
    P hx i side hhpos (by simpa [h] using hscale) (by simpa [h] using hball)
  let y : X := move.point
  have hxy : dist x y = h := by simpa [y, h] using move.distance_eq
  have hselected :
      pairedResidual P w y i ≤
        pairedResidual P w x i - (1 - 3 * δ ^ 2) * h := by
    have hresX : pairedResidual P w x i = h := by simpa [h] using hi
    by_cases hdir : pairedDistanceMap P x i > w i
    · have hdropLower : (1 - δ ^ 2) * h ≤
          dist x (P.anchor i false) - dist move.point (P.anchor i false) := by
        simpa [PairedPacket.toward, side, hdir] using move.toward_drop_lower
      have hdropUpper :
          dist x (P.anchor i false) - dist move.point (P.anchor i false) ≤ h := by
        simpa [PairedPacket.toward, side, hdir] using move.toward_drop_upper
      have hfx : pairedDistanceMap P x i - w i = h := by
        unfold pairedResidual at hresX
        rw [abs_of_pos (sub_pos.mpr hdir)] at hresX
        exact hresX
      unfold pairedDistanceMap at hfx
      have hnoOvershoot : w i ≤ pairedDistanceMap P y i := by
        unfold pairedDistanceMap
        dsimp only [y]
        linarith
      unfold pairedResidual
      rw [abs_of_nonneg (sub_nonneg.mpr hnoOvershoot),
        abs_of_pos (sub_pos.mpr hdir)]
      unfold pairedDistanceMap
      dsimp only [y]
      nlinarith [mul_nonneg (sq_nonneg δ) hhpos.le]
    · have hxle : pairedDistanceMap P x i ≤ w i := le_of_not_gt hdir
      have hgainLower : (1 - 3 * δ ^ 2) * h ≤
          dist move.point (P.anchor i false) - dist x (P.anchor i false) := by
        simpa [PairedPacket.away, side, hdir] using move.away_gain_lower
      have hgainUpper :
          dist move.point (P.anchor i false) - dist x (P.anchor i false) ≤ h := by
        simpa [PairedPacket.away, side, hdir] using move.away_gain_upper
      have hfx : w i - pairedDistanceMap P x i = h := by
        unfold pairedResidual at hresX
        rw [abs_of_nonpos (sub_nonpos.mpr hxle)] at hresX
        linarith
      unfold pairedDistanceMap at hfx
      have hnoOvershoot : pairedDistanceMap P y i ≤ w i := by
        unfold pairedDistanceMap
        dsimp only [y]
        linarith
      unfold pairedResidual
      rw [abs_of_nonpos (sub_nonpos.mpr hnoOvershoot),
        abs_of_nonpos (sub_nonpos.mpr hxle)]
      unfold pairedDistanceMap
      dsimp only [y]
      linarith
  have hother : ∀ j : Fin m, j ≠ i →
      pairedResidual P w y j ≤ pairedResidual P w x j + 6 * δ * h := by
    intro j hji
    have hchange := move.cross_change j hji
    have htri :
        |(pairedDistanceMap P y j - pairedDistanceMap P x j) +
            (pairedDistanceMap P x j - w j)| ≤
          |pairedDistanceMap P y j - pairedDistanceMap P x j| +
            |pairedDistanceMap P x j - w j| := abs_add_le _ _
    unfold pairedResidual
    rw [show pairedDistanceMap P y j - w j =
        (pairedDistanceMap P y j - pairedDistanceMap P x j) +
          (pairedDistanceMap P x j - w j) by ring]
    unfold pairedDistanceMap at hchange ⊢
    calc
      |(dist y (P.anchor j false) - dist x (P.anchor j false)) +
          (dist x (P.anchor j false) - w j)| ≤
          |dist y (P.anchor j false) - dist x (P.anchor j false)| +
            |dist x (P.anchor j false) - w j| := htri
      _ ≤ 6 * δ * h + |dist x (P.anchor j false) - w j| :=
        by simpa [y, add_comm] using
          add_le_add_right hchange |dist x (P.anchor j false) - w j|
      _ = |dist x (P.anchor j false) - w j| + 6 * δ * h := by ring
  have hsum : pairedResidualError P w y ≤
      pairedResidualError P w x - pairedCorrectionMu m δ * h := by
    unfold pairedResidualError
    apply pairedResidual_sum_decrease hi hselected hother
  obtain ⟨hmuLower, hmuUpper⟩ := pairedCorrectionMu_bounds hm hδ hδm
  have hmuPos : 0 < pairedCorrectionMu m δ := by linarith
  have hge : pairedResidualError P w x / m ≤ h := by
    apply (div_le_iff₀ hmpos).mpr
    simpa [mul_comm] using herrLe
  have hmul := mul_le_mul_of_nonneg_left hge hmuPos.le
  have hcontract : pairedResidualError P w y ≤
      pairedCorrectionLambda m δ * pairedResidualError P w x := by
    calc
      pairedResidualError P w y ≤
          pairedResidualError P w x - pairedCorrectionMu m δ * h := hsum
      _ ≤ pairedResidualError P w x -
          pairedCorrectionMu m δ * (pairedResidualError P w x / m) := by
        linarith
      _ = pairedCorrectionLambda m δ * pairedResidualError P w x := by
        unfold pairedCorrectionLambda
        field_simp
  have hbudget : pairedCorrectionMu m δ * dist x y ≤
      pairedResidualError P w x - pairedResidualError P w y := by
    rw [hxy]
    linarith
  exact ⟨⟨y, move.point_mem_domain, by simpa [h] using hxy,
    hcontract, hbudget⟩⟩

end

end Poincare.Geometrization.Chapter04
