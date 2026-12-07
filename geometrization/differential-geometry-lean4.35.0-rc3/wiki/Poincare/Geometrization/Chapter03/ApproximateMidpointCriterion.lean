module

public import Poincare.Geometrization.Chapter03.MidpointTransfer
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.EvenOddRec

@[expose] public section

/-!
# GC blueprint, Chapter 3: the complete approximate-midpoint criterion

This file formalizes MC22.  Approximate midpoints are selected on successively
finer dyadic grids.  The errors are summable after rescaling, so the compatible
grid map is uniformly Lipschitz.  Completeness then extends it from the dense
dyadic subset of `[0,1]` to a Lipschitz joining curve.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- Every pair admits a midpoint up to every positive additive error. -/
def HasApproximateMidpoints (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ a b : Y, ∀ h : ℝ, 0 < h →
    ∃ z : Y, dist a z ≤ dist a b / 2 + h ∧ dist b z ≤ dist a b / 2 + h

/-- A selected approximate midpoint. -/
def selectedApproximateMidpoint
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (h : ℝ) (hh : 0 < h) : Y :=
  Classical.choose (hY a b h hh)

theorem dist_selectedApproximateMidpoint_left
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (h : ℝ) (hh : 0 < h) :
    dist a (selectedApproximateMidpoint hY a b h hh) ≤ dist a b / 2 + h :=
  (Classical.choose_spec (hY a b h hh)).1

theorem dist_selectedApproximateMidpoint_right
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (h : ℝ) (hh : 0 < h) :
    dist b (selectedApproximateMidpoint hY a b h hh) ≤ dist a b / 2 + h :=
  (Classical.choose_spec (hY a b h hh)).2

/-- Error used when passing from dyadic level `n` to level `n+1`. -/
def midpointGridError (τ : ℝ) (n : ℕ) : ℝ :=
  τ / (2 : ℝ) ^ (2 * n + 3)

theorem midpointGridError_pos {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    0 < midpointGridError τ n := by
  unfold midpointGridError
  positivity

/-- The permitted length of one edge at dyadic level `n`.  Its numerator is
the partial geometric sum appearing in the printed proof of MC22. -/
def midpointGridEdgeBound (D τ : ℝ) (n : ℕ) : ℝ :=
  (D + τ / 2 - τ / (2 : ℝ) ^ (n + 1)) / (2 : ℝ) ^ n

@[simp] theorem midpointGridEdgeBound_zero (D τ : ℝ) :
    midpointGridEdgeBound D τ 0 = D := by
  simp [midpointGridEdgeBound]

theorem midpointGridEdgeBound_succ (D τ : ℝ) (n : ℕ) :
    midpointGridEdgeBound D τ (n + 1) =
      midpointGridEdgeBound D τ n / 2 + midpointGridError τ n := by
  unfold midpointGridEdgeBound midpointGridError
  field_simp
  ring

/-- Compatible dyadic grids obtained by repeatedly inserting selected
approximate midpoints.  Values outside the relevant finite grid are harmless;
the construction only uses indices at most `2^n`. -/
def approximateMidpointGrid
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) : ℕ → ℕ → Y
  | 0, k => if k = 0 then a else b
  | n + 1, k =>
      if _hk : k % 2 = 0 then
        approximateMidpointGrid hY a b τ hτ n (k / 2)
      else
        selectedApproximateMidpoint hY
          (approximateMidpointGrid hY a b τ hτ n (k / 2))
          (approximateMidpointGrid hY a b τ hτ n (k / 2 + 1))
          (midpointGridError τ n) (midpointGridError_pos hτ n)

@[simp] theorem approximateMidpointGrid_zero_zero
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    approximateMidpointGrid hY a b τ hτ 0 0 = a := by
  simp [approximateMidpointGrid]

@[simp] theorem approximateMidpointGrid_zero_one
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    approximateMidpointGrid hY a b τ hτ 0 1 = b := by
  simp [approximateMidpointGrid]

@[simp] theorem approximateMidpointGrid_succ_even
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k : ℕ) :
    approximateMidpointGrid hY a b τ hτ (n + 1) (2 * k) =
      approximateMidpointGrid hY a b τ hτ n k := by
  simp [approximateMidpointGrid]

@[simp] theorem approximateMidpointGrid_succ_odd
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k : ℕ) :
    approximateMidpointGrid hY a b τ hτ (n + 1) (2 * k + 1) =
      selectedApproximateMidpoint hY
        (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n (k + 1))
        (midpointGridError τ n) (midpointGridError_pos hτ n) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [approximateMidpointGrid, hdiv]

theorem approximateMidpointGrid_start
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    approximateMidpointGrid hY a b τ hτ n 0 = a := by
  induction n with
  | zero => simp
  | succ n ih =>
      simpa [Nat.succ_eq_add_one] using
        (approximateMidpointGrid_succ_even hY a b τ hτ n 0).trans ih

theorem approximateMidpointGrid_finish
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    approximateMidpointGrid hY a b τ hτ n (2 ^ n) = b := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      simpa [Nat.succ_eq_add_one, mul_comm] using
        (approximateMidpointGrid_succ_even hY a b τ hτ n (2 ^ n)).trans ih

theorem approximateMidpointGrid_refine
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n r k : ℕ) :
    approximateMidpointGrid hY a b τ hτ (n + r) (2 ^ r * k) =
      approximateMidpointGrid hY a b τ hτ n k := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.add_succ, pow_succ]
      rw [show 2 ^ r * 2 * k = 2 * (2 ^ r * k) by ring]
      rw [approximateMidpointGrid_succ_even]
      exact ih

/-- The rescaled partial budget is bounded by the final Lipschitz budget. -/
theorem midpointGridEdgeBound_le (D τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    midpointGridEdgeBound D τ n ≤ (D + τ / 2) / (2 : ℝ) ^ n := by
  unfold midpointGridEdgeBound
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (div_nonneg hτ (by positivity))) (by positivity)

/-- Every adjacent edge in the `n`-th grid has the budget prescribed by the
partial geometric sum. -/
theorem approximateMidpointGrid_adjacent
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k : ℕ) (hk : k < 2 ^ n) :
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n (k + 1)) ≤
      midpointGridEdgeBound (dist a b) τ n := by
  induction n generalizing k with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [pow_succ] at hk
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have hj : j < 2 ^ n := by omega
        rw [show 2 * j + 1 = 2 * j + 1 by rfl]
        rw [approximateMidpointGrid_succ_even,
          approximateMidpointGrid_succ_odd]
        calc
          dist (approximateMidpointGrid hY a b τ hτ n j)
              (selectedApproximateMidpoint hY
                (approximateMidpointGrid hY a b τ hτ n j)
                (approximateMidpointGrid hY a b τ hτ n (j + 1))
                (midpointGridError τ n) (midpointGridError_pos hτ n)) ≤
              dist (approximateMidpointGrid hY a b τ hτ n j)
                  (approximateMidpointGrid hY a b τ hτ n (j + 1)) / 2 +
                midpointGridError τ n :=
            dist_selectedApproximateMidpoint_left hY _ _ _ _
          _ ≤ midpointGridEdgeBound (dist a b) τ n / 2 +
                midpointGridError τ n := by
            gcongr
            exact ih j hj
          _ = midpointGridEdgeBound (dist a b) τ (n + 1) := by
            rw [midpointGridEdgeBound_succ]
      · have hj : j < 2 ^ n := by omega
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
        rw [approximateMidpointGrid_succ_odd,
          approximateMidpointGrid_succ_even]
        calc
          dist (selectedApproximateMidpoint hY
                (approximateMidpointGrid hY a b τ hτ n j)
                (approximateMidpointGrid hY a b τ hτ n (j + 1))
                (midpointGridError τ n) (midpointGridError_pos hτ n))
              (approximateMidpointGrid hY a b τ hτ n (j + 1)) =
              dist (approximateMidpointGrid hY a b τ hτ n (j + 1))
                (selectedApproximateMidpoint hY
                  (approximateMidpointGrid hY a b τ hτ n j)
                  (approximateMidpointGrid hY a b τ hτ n (j + 1))
                  (midpointGridError τ n) (midpointGridError_pos hτ n)) :=
            dist_comm _ _
          _ ≤ dist (approximateMidpointGrid hY a b τ hτ n j)
                  (approximateMidpointGrid hY a b τ hτ n (j + 1)) / 2 +
                midpointGridError τ n :=
            dist_selectedApproximateMidpoint_right hY _ _ _ _
          _ ≤ midpointGridEdgeBound (dist a b) τ n / 2 +
                midpointGridError τ n := by
            gcongr
            exact ih j hj
          _ = midpointGridEdgeBound (dist a b) τ (n + 1) := by
            rw [midpointGridEdgeBound_succ]

/-- Summing adjacent-edge bounds along one dyadic grid. -/
theorem approximateMidpointGrid_dist_add_le
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k m : ℕ)
    (hkm : k + m ≤ 2 ^ n) :
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n (k + m)) ≤
      (m : ℝ) * midpointGridEdgeBound (dist a b) τ n := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hprev : k + m ≤ 2 ^ n := by omega
      have hedge : k + m < 2 ^ n := by omega
      calc
        dist (approximateMidpointGrid hY a b τ hτ n k)
            (approximateMidpointGrid hY a b τ hτ n (k + (m + 1))) ≤
            dist (approximateMidpointGrid hY a b τ hτ n k)
                (approximateMidpointGrid hY a b τ hτ n (k + m)) +
              dist (approximateMidpointGrid hY a b τ hτ n (k + m))
                (approximateMidpointGrid hY a b τ hτ n (k + m + 1)) := by
          exact dist_triangle _ _ _
        _ ≤ (m : ℝ) * midpointGridEdgeBound (dist a b) τ n +
              midpointGridEdgeBound (dist a b) τ n := by
          gcongr
          · exact ih hprev
          · exact approximateMidpointGrid_adjacent hY a b τ hτ n (k + m) hedge
        _ = ((m + 1 : ℕ) : ℝ) * midpointGridEdgeBound (dist a b) τ n := by
          push_cast
          ring

/-- Ordered indices in a fixed grid satisfy the final Lipschitz bound. -/
theorem approximateMidpointGrid_dist_le_same_level_of_le
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k l : ℕ)
    (hl : l ≤ 2 ^ n) (hkl : k ≤ l) :
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n l) ≤
      (dist a b + τ / 2) *
        |(k : ℝ) / (2 : ℝ) ^ n - (l : ℝ) / (2 : ℝ) ^ n| := by
  have hadd : k + (l - k) = l := Nat.add_sub_of_le hkl
  have hchain := approximateMidpointGrid_dist_add_le hY a b τ hτ n k (l - k)
    (by simpa [hadd] using hl)
  rw [hadd] at hchain
  have hbound := midpointGridEdgeBound_le (dist a b) τ hτ.le n
  have hmul :
      ((l - k : ℕ) : ℝ) * midpointGridEdgeBound (dist a b) τ n ≤
        ((l - k : ℕ) : ℝ) * ((dist a b + τ / 2) / (2 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  have habs :
      |(k : ℝ) / (2 : ℝ) ^ n - (l : ℝ) / (2 : ℝ) ^ n| =
        ((l - k : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [abs_of_nonpos]
    · rw [Nat.cast_sub hkl]
      ring
    · exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) (by positivity))
  rw [habs]
  calc
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n l) ≤
        ((l - k : ℕ) : ℝ) * midpointGridEdgeBound (dist a b) τ n := hchain
    _ ≤ ((l - k : ℕ) : ℝ) * ((dist a b + τ / 2) / (2 : ℝ) ^ n) := hmul
    _ = (dist a b + τ / 2) *
        (((l - k : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring

/-- At a fixed level the grid map has the final Lipschitz constant
`d(a,b)+τ/2`. -/
theorem approximateMidpointGrid_dist_le_same_level
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (n k l : ℕ)
    (hk : k ≤ 2 ^ n) (hl : l ≤ 2 ^ n) :
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ n l) ≤
      (dist a b + τ / 2) *
        |(k : ℝ) / (2 : ℝ) ^ n - (l : ℝ) / (2 : ℝ) ^ n| := by
  rcases le_total k l with hkl | hlk
  · exact approximateMidpointGrid_dist_le_same_level_of_le hY a b τ hτ n k l hl hkl
  · rw [dist_comm]
    have h := approximateMidpointGrid_dist_le_same_level_of_le hY a b τ hτ n l k hk hlk
    simpa only [abs_sub_comm] using h

/-- The Lipschitz bound is independent of the dyadic level used to represent
a parameter. -/
theorem approximateMidpointGrid_dist_le
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ)
    (n k m l : ℕ) (hk : k ≤ 2 ^ n) (hl : l ≤ 2 ^ m) :
    dist (approximateMidpointGrid hY a b τ hτ n k)
        (approximateMidpointGrid hY a b τ hτ m l) ≤
      (dist a b + τ / 2) *
        |(k : ℝ) / (2 : ℝ) ^ n - (l : ℝ) / (2 : ℝ) ^ m| := by
  let N := n + m
  let kN := 2 ^ m * k
  let lN := 2 ^ n * l
  have hkN : kN ≤ 2 ^ N := by
    dsimp only [kN, N]
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (2 ^ m) hk]
  have hlN : lN ≤ 2 ^ N := by
    dsimp only [lN, N]
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (2 ^ n) hl]
  have hrefine_k :
      approximateMidpointGrid hY a b τ hτ N kN =
        approximateMidpointGrid hY a b τ hτ n k := by
    exact approximateMidpointGrid_refine hY a b τ hτ n m k
  have hrefine_l :
      approximateMidpointGrid hY a b τ hτ N lN =
        approximateMidpointGrid hY a b τ hτ m l := by
    simpa only [N, lN, Nat.add_comm] using
      approximateMidpointGrid_refine hY a b τ hτ m n l
  have hsame := approximateMidpointGrid_dist_le_same_level
    hY a b τ hτ N kN lN hkN hlN
  rw [hrefine_k, hrefine_l] at hsame
  have hparam_k :
      (kN : ℝ) / (2 : ℝ) ^ N = (k : ℝ) / (2 : ℝ) ^ n := by
    dsimp only [kN, N]
    rw [pow_add]
    push_cast
    field_simp
  have hparam_l :
      (lN : ℝ) / (2 : ℝ) ^ N = (l : ℝ) / (2 : ℝ) ^ m := by
    dsimp only [lN, N]
    rw [pow_add]
    push_cast
    field_simp
  simpa only [hparam_k, hparam_l] using hsame

/-- An index for a point on one of the finite dyadic grids. -/
abbrev MidpointDyadicIndex := Σ n : ℕ, Fin (2 ^ n + 1)

/-- The real parameter represented by a dyadic-grid index. -/
def midpointDyadicParameter (i : MidpointDyadicIndex) : Set.Icc (0 : ℝ) 1 := by
  refine ⟨(i.2.val : ℝ) / (2 : ℝ) ^ i.1, ?_, ?_⟩
  · positivity
  · rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.lt_succ_iff.mp i.2.isLt)

/-- The union of all finite dyadic grids in the unit interval. -/
def midpointDyadicSet : Set (Set.Icc (0 : ℝ) 1) :=
  Set.range midpointDyadicParameter

/-- Dyadic parameters are dense in the unit interval. -/
theorem dense_midpointDyadicSet : Dense midpointDyadicSet := by
  rw [Metric.dense_iff]
  intro t r hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < r :=
    exists_pow_lt_of_lt_one hr (by norm_num)
  let P : ℝ := (2 : ℝ) ^ n
  let k : ℕ := ⌊(t : ℝ) * P⌋₊
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have htP_nonneg : 0 ≤ (t : ℝ) * P := mul_nonneg t.2.1 hP.le
  have hk_floor : (k : ℝ) ≤ (t : ℝ) * P := by
    exact Nat.floor_le htP_nonneg
  have hk_pow : k ≤ 2 ^ n := by
    apply Nat.floor_le_of_le
    dsimp only [P]
    norm_cast
    exact mul_le_of_le_one_left (by positivity) t.2.2
  let i : MidpointDyadicIndex := ⟨n, ⟨k, by omega⟩⟩
  have hleft : (k : ℝ) / P ≤ (t : ℝ) := by
    exact (div_le_iff₀ hP).2 hk_floor
  have hfloor_upper : (t : ℝ) * P < (k : ℝ) + 1 := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((t : ℝ) * P))
  have hright : (t : ℝ) < (k : ℝ) / P + 1 / P := by
    rw [← add_div]
    exact (lt_div_iff₀ hP).2 hfloor_upper
  have hstep : 1 / P = (1 / 2 : ℝ) ^ n := by
    dsimp only [P]
    simp
  refine ⟨midpointDyadicParameter i, ?_, ⟨i, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm]
  change dist (t : ℝ) ((i.2.val : ℝ) / (2 : ℝ) ^ i.1) < r
  dsimp only [i]
  change dist (t : ℝ) ((k : ℝ) / P) < r
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleft)]
  calc
    (t : ℝ) - (k : ℝ) / P < 1 / P := by linarith
    _ = (1 / 2 : ℝ) ^ n := hstep
    _ < r := hn

/-- A chosen grid representation of a dyadic parameter. -/
def midpointDyadicIndex (t : midpointDyadicSet) : MidpointDyadicIndex :=
  Classical.choose t.2

theorem midpointDyadicParameter_index (t : midpointDyadicSet) :
    midpointDyadicParameter (midpointDyadicIndex t) = (t : Set.Icc (0 : ℝ) 1) :=
  Classical.choose_spec t.2

/-- The compatible value of the approximate-midpoint grid at a dyadic
parameter. -/
def midpointDyadicValue
    {Y : Type*} [PseudoMetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (t : midpointDyadicSet) : Y :=
  approximateMidpointGrid hY a b τ hτ
    (midpointDyadicIndex t).1 (midpointDyadicIndex t).2.val

/-- Compatibility of successive grids makes the dyadic value independent of
the chosen representation. -/
theorem midpointDyadicValue_eq_grid
    {Y : Type*} [MetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) (t : midpointDyadicSet)
    (i : MidpointDyadicIndex) (hi : midpointDyadicParameter i = (t : Set.Icc (0 : ℝ) 1)) :
    midpointDyadicValue hY a b τ hτ t =
      approximateMidpointGrid hY a b τ hτ i.1 i.2.val := by
  let j := midpointDyadicIndex t
  have hj_bound : j.2.val ≤ 2 ^ j.1 := Nat.lt_succ_iff.mp j.2.isLt
  have hi_bound : i.2.val ≤ 2 ^ i.1 := Nat.lt_succ_iff.mp i.2.isLt
  have hdist := approximateMidpointGrid_dist_le hY a b τ hτ
    j.1 j.2.val i.1 i.2.val hj_bound hi_bound
  have hj_real :
      (j.2.val : ℝ) / (2 : ℝ) ^ j.1 = (t : ℝ) := by
    exact congrArg Subtype.val (midpointDyadicParameter_index t)
  have hi_real :
      (i.2.val : ℝ) / (2 : ℝ) ^ i.1 = (t : ℝ) := by
    exact congrArg Subtype.val hi
  rw [hj_real, hi_real, sub_self, abs_zero, mul_zero] at hdist
  apply dist_eq_zero.mp
  exact le_antisymm hdist dist_nonneg

/-- The final Lipschitz constant in MC22 as a nonnegative real. -/
def approximateMidpointCurveConstant
    {Y : Type*} [PseudoMetricSpace Y] (a b : Y) (τ : ℝ) (hτ : 0 < τ) : ℝ≥0 :=
  ⟨dist a b + τ / 2, add_nonneg dist_nonneg (div_nonneg hτ.le (by norm_num))⟩

theorem midpointDyadicValue_lipschitz
    {Y : Type*} [MetricSpace Y] (hY : HasApproximateMidpoints Y)
    (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    LipschitzWith (approximateMidpointCurveConstant a b τ hτ)
      (midpointDyadicValue hY a b τ hτ) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  let i := midpointDyadicIndex s
  let j := midpointDyadicIndex t
  have hi_bound : i.2.val ≤ 2 ^ i.1 := Nat.lt_succ_iff.mp i.2.isLt
  have hj_bound : j.2.val ≤ 2 ^ j.1 := Nat.lt_succ_iff.mp j.2.isLt
  have hdist := approximateMidpointGrid_dist_le hY a b τ hτ
    i.1 i.2.val j.1 j.2.val hi_bound hj_bound
  have hi_real : (i.2.val : ℝ) / (2 : ℝ) ^ i.1 = (s : ℝ) := by
    exact congrArg Subtype.val (midpointDyadicParameter_index s)
  have hj_real : (j.2.val : ℝ) / (2 : ℝ) ^ j.1 = (t : ℝ) := by
    exact congrArg Subtype.val (midpointDyadicParameter_index t)
  rw [hi_real, hj_real] at hdist
  change dist (midpointDyadicValue hY a b τ hτ s)
      (midpointDyadicValue hY a b τ hτ t) ≤
    (dist a b + τ / 2) * dist (s : Set.Icc (0 : ℝ) 1) t
  simpa only [midpointDyadicValue, i, j, Subtype.dist_eq, Real.dist_eq] using hdist

/-- Extension of the compatible dyadic grid to the whole unit interval. -/
def approximateMidpointCurve
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    Curve 0 1 Y :=
  dense_midpointDyadicSet.extend (midpointDyadicValue hY a b τ hτ)

theorem approximateMidpointCurve_lipschitz
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    LipschitzWith (approximateMidpointCurveConstant a b τ hτ)
      (approximateMidpointCurve hY a b τ hτ) := by
  exact dense_midpointDyadicSet.lipschitzWith_extend
    (midpointDyadicValue_lipschitz hY a b τ hτ)

theorem approximateMidpointCurve_apply_dyadic
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) (τ : ℝ) (hτ : 0 < τ)
    (i : MidpointDyadicIndex) :
    approximateMidpointCurve hY a b τ hτ (midpointDyadicParameter i) =
      approximateMidpointGrid hY a b τ hτ i.1 i.2.val := by
  let t : midpointDyadicSet :=
    ⟨midpointDyadicParameter i, ⟨i, rfl⟩⟩
  calc
    approximateMidpointCurve hY a b τ hτ (midpointDyadicParameter i) =
        midpointDyadicValue hY a b τ hτ t := by
      exact dense_midpointDyadicSet.extend_eq
        (midpointDyadicValue_lipschitz hY a b τ hτ).continuous t
    _ = approximateMidpointGrid hY a b τ hτ i.1 i.2.val := by
      exact midpointDyadicValue_eq_grid hY a b τ hτ t i rfl

theorem approximateMidpointCurve_joins
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) (τ : ℝ) (hτ : 0 < τ) :
    (approximateMidpointCurve hY a b τ hτ).Joins a b := by
  let i0 : MidpointDyadicIndex := ⟨0, ⟨0, by norm_num⟩⟩
  let i1 : MidpointDyadicIndex := ⟨0, ⟨1, by norm_num⟩⟩
  constructor
  · simpa [i0, midpointDyadicParameter] using
      approximateMidpointCurve_apply_dyadic hY a b τ hτ i0
  · simpa [i1, midpointDyadicParameter] using
      approximateMidpointCurve_apply_dyadic hY a b τ hτ i1

/-- The identity curve on the unit interval has extended length one. -/
def unitIntervalIdentity : Curve 0 1 (Set.Icc (0 : ℝ) 1) := fun t ↦ t

@[simp] theorem curveLength_unitIntervalIdentity :
    curveLength unitIntervalIdentity = 1 := by
  apply le_antisymm
  · unfold curveLength eVariationOn
    apply iSup_le
    rintro ⟨n, u, hu, -⟩
    calc
      (∑ i ∈ Finset.range n,
          edist (unitIntervalIdentity (u (i + 1)))
            (unitIntervalIdentity (u i))) =
          ∑ i ∈ Finset.range n,
            ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        change edist (u (i + 1)) (u i) =
          ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ))
        rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg]
        exact sub_nonneg.mpr (hu (Nat.le_succ i))
      _ = ENNReal.ofReal
          (∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i hi
        exact sub_nonneg.mpr (show (u i : ℝ) ≤ (u (i + 1) : ℝ) from
          hu (Nat.le_succ i))
      _ = ENNReal.ofReal ((u n : ℝ) - (u 0 : ℝ)) := by
        rw [Finset.sum_range_sub (fun i ↦ (u i : ℝ))]
      _ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_mono
        linarith [u n |>.2.2, u 0 |>.2.1]
  · let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have h := eVariationOn.edist_le unitIntervalIdentity
      (s := Set.univ) (x := t0) (y := t1) (Set.mem_univ _) (Set.mem_univ _)
    simpa [curveLength, unitIntervalIdentity, t0, t1, edist_dist,
      Subtype.dist_eq, Real.dist_eq] using h

/-- A Lipschitz unit-interval curve has length at most its Lipschitz
constant. -/
theorem curveLength_le_of_lipschitz
    {Y : Type*} [PseudoMetricSpace Y] {γ : Curve 0 1 Y} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) : curveLength γ ≤ (K : ℝ≥0∞) := by
  have h := curveLength_comp_le_of_lipschitz γ hγ unitIntervalIdentity
  simpa [unitIntervalIdentity] using h

/-- **MC22, complete approximate-midpoint criterion.**

The constructed curve has the printed Lipschitz bound and a strictly smaller
length than `d(a,b)+τ`.  Local compactness is not used. -/
theorem complete_approximate_midpoint_criterion
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) {τ : ℝ} (hτ : 0 < τ) :
    ∃ γ : Curve 0 1 Y,
      Continuous γ ∧ γ.Joins a b ∧
        LipschitzWith (approximateMidpointCurveConstant a b τ hτ) γ ∧
        curveLength γ < ENNReal.ofReal (dist a b + τ) := by
  let γ := approximateMidpointCurve hY a b τ hτ
  have hγlip := approximateMidpointCurve_lipschitz hY a b τ hτ
  have hγlen := curveLength_le_of_lipschitz hγlip
  have hconst :
      ((approximateMidpointCurveConstant a b τ hτ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (dist a b + τ / 2) := by
    rw [ENNReal.ofReal_eq_coe_nnreal]
    rfl
  refine ⟨γ, hγlip.continuous, approximateMidpointCurve_joins hY a b τ hτ,
    hγlip, hγlen.trans_lt ?_⟩
  rw [hconst]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (add_nonneg dist_nonneg (div_nonneg hτ.le (by norm_num)))).2 (by linarith)

/-- The final assertion of MC22: completeness plus approximate midpoints
identifies the metric with its induced length metric. -/
theorem isMetricLengthSpace_of_complete_of_approximate_midpoints
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y]
    (hY : HasApproximateMidpoints Y) : IsMetricLengthSpace Y := by
  intro a b
  let lengths : Set ℝ≥0∞ := {ℓ : ℝ≥0∞ |
    ∃ γ : Curve 0 1 Y,
      Continuous γ ∧ γ.Joins a b ∧ curveLength γ = ℓ}
  change ENNReal.ofReal (dist a b) = sInf lengths
  apply le_antisymm
  · apply le_sInf
    intro ℓ hℓ
    rcases hℓ with ⟨γ, hγc, hγab, rfl⟩
    have h := ofReal_dist_endpoints_le_curveLength γ
    rw [hγab.1, hγab.2] at h
    exact h
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hfinite
    have hεreal : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨γ, hγc, hγab, -, hγlen⟩ :=
      complete_approximate_midpoint_criterion Y hY a b hεreal
    have hsInf : sInf lengths ≤ curveLength γ :=
      sInf_le ⟨γ, hγc, hγab, rfl⟩
    calc
      sInf lengths ≤ curveLength γ := hsInf
      _ ≤ ENNReal.ofReal (dist a b + (ε : ℝ)) := hγlen.le
      _ = ENNReal.ofReal (dist a b) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add dist_nonneg hεreal.le]
        simp

end

end Poincare.Geometrization.Chapter03
