import Mathlib

/-!
# Windows of large oscillation lie near level hits

Let `f` be continuous on an interval `D`. If, inside the window `[x - w, x + w]`, `f` moves
by more than `a` away from `f x`, then a level `j · (a/2)` within `a` of `f x` is attained
inside the window (intermediate values). Hence the points of `D` with an oscillating window
lie within `w` of the level hits, and their Lebesgue measure is at most `2w` times the number
of hits. With boundedly many hits per level along a line (for the native signal on a hidden
sheet, `SheetElimination`), the oscillating set is small; this is the regularity input of the
support count of projected groups (paper Section 8.2).

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/BadWindows.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open Set MeasureTheory

noncomputable section

/-- A move by more than `a` inside an interval forces a hit of a nearby level. -/
theorem exists_level_hit {D : Set ℝ} (hD : D.OrdConnected) {f : ℝ → ℝ} (hf : ContinuousOn f D)
    {a : ℝ} (ha : 0 < a) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hmove : a < |f y - f x|) :
    ∃ j : ℤ, |(j : ℝ) * (a / 2) - f x| ≤ a ∧ ∃ z ∈ uIcc x y, z ∈ D ∧ f z = j * (a / 2) := by
  have ha2 : 0 < a / 2 := by linarith
  -- the segment between x and y lies in D
  have hseg : uIcc x y ⊆ D := hD.uIcc_subset hx hy
  have hcont : ContinuousOn f (uIcc x y) := hf.mono hseg
  have hpre : IsPreconnected (f '' uIcc x y) := isPreconnected_uIcc.image f hcont
  rcases lt_or_gt_of_ne (show f y - f x ≠ 0 by
      intro h; rw [h, abs_zero] at hmove; linarith) with hneg | hpos
  · -- f y < f x - a: take j = ⌈(f x - a)/(a/2)⌉, its level lies in [f y, f x]
    have hlt : f y < f x - a := by
      rw [abs_of_neg hneg] at hmove; linarith
    set j : ℤ := ⌈(f x - a) / (a / 2)⌉ with hj
    have h1 : (f x - a) / (a / 2) ≤ j := Int.le_ceil _
    have h2 : (j : ℝ) < (f x - a) / (a / 2) + 1 := Int.ceil_lt_add_one _
    have hlev1 : f x - a ≤ (j : ℝ) * (a / 2) := (div_le_iff₀ ha2).mp h1
    have hlev2 : (j : ℝ) * (a / 2) < f x - a + a / 2 := by
      have h3 : ((j : ℝ) - 1) * (a / 2) < f x - a := (lt_div_iff₀ ha2).mp (by linarith)
      have h4 : ((j : ℝ) - 1) * (a / 2) = (j : ℝ) * (a / 2) - a / 2 := by ring
      linarith
    refine ⟨j, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · have hmem : (j : ℝ) * (a / 2) ∈ f '' uIcc x y := by
        apply hpre.Icc_subset (mem_image_of_mem f right_mem_uIcc)
          (mem_image_of_mem f left_mem_uIcc)
        constructor <;> linarith
      obtain ⟨z, hz, hfz⟩ := hmem
      exact ⟨z, hz, hseg hz, hfz⟩
  · have hgt : f x + a < f y := by
      rw [abs_of_pos hpos] at hmove; linarith
    set j : ℤ := ⌊(f x + a) / (a / 2)⌋ with hj
    have h1 : (j : ℝ) ≤ (f x + a) / (a / 2) := Int.floor_le _
    have h2 : (f x + a) / (a / 2) < j + 1 := Int.lt_floor_add_one _
    have hlev1 : (j : ℝ) * (a / 2) ≤ f x + a := (le_div_iff₀ ha2).mp h1
    have hlev2 : f x + a - a / 2 < (j : ℝ) * (a / 2) := by
      have h3 := (div_lt_iff₀ ha2).mp h2
      have h4 : ((j : ℝ) + 1) * (a / 2) = (j : ℝ) * (a / 2) + a / 2 := by ring
      linarith
    refine ⟨j, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · have hmem : (j : ℝ) * (a / 2) ∈ f '' uIcc x y := by
        apply hpre.Icc_subset (mem_image_of_mem f left_mem_uIcc)
          (mem_image_of_mem f right_mem_uIcc)
        constructor <;> linarith
      obtain ⟨z, hz, hfz⟩ := hmem
      exact ⟨z, hz, hseg hz, hfz⟩

/-- Points whose window has a move by more than `a` lie within `w` of a hit of a level
`j · (a/2)` with `|j a/2| ≤ K + a`, when `|f x| ≤ K` at the point. -/
theorem oscillating_subset_hits {D : Set ℝ} (hD : D.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) {a K w : ℝ} (ha : 0 < a) :
    {x | x ∈ D ∧ |f x| ≤ K ∧ ∃ y ∈ D, |y - x| ≤ w ∧ a < |f y - f x|} ⊆
      ⋃ (j : ℤ) (_ : |(j : ℝ) * (a / 2)| ≤ K + a),
        ⋃ z ∈ {z | z ∈ D ∧ f z = j * (a / 2)}, Icc (z - w) (z + w) := by
  rintro x ⟨hx, hfx, y, hy, hyx, hmove⟩
  obtain ⟨j, hj, z, hz, hzD, hfz⟩ := exists_level_hit hD hf ha hx hy hmove
  simp only [mem_iUnion, mem_Icc]
  refine ⟨j, ?_, z, ⟨hzD, hfz⟩, ?_⟩
  · have := abs_sub_abs_le_abs_sub ((j : ℝ) * (a / 2)) (f x)
    linarith [abs_nonneg (f x)]
  · have hzx : |z - x| ≤ |y - x| := by
      rcases le_total x y with hxy | hxy
      · rw [uIcc_of_le hxy] at hz
        rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith)]
        linarith [hz.2]
      · rw [uIcc_of_ge hxy] at hz
        rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith)]
        linarith [hz.1]
    have := abs_le.mp (hzx.trans hyx)
    constructor <;> linarith [this.1, this.2]

/-- The oscillating set has small Lebesgue measure: at most `2w` per level hit, when each of
the relevant levels is hit at most `m` times. -/
theorem volume_oscillating_le {D : Set ℝ} (hD : D.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) {a K w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (hK : 0 ≤ K) {m : ℕ}
    (hm : ∀ j : ℤ, {z | z ∈ D ∧ f z = j * (a / 2)}.Finite ∧
      {z | z ∈ D ∧ f z = j * (a / 2)}.ncard ≤ m) :
    volume {x | x ∈ D ∧ |f x| ≤ K ∧ ∃ y ∈ D, |y - x| ≤ w ∧ a < |f y - f x|} ≤
      ENNReal.ofReal ((4 * (K + a) / a + 1 + 2) * m * (2 * w)) := by
  classical
  -- the relevant levels form a finite set of integers
  set L : Finset ℤ := Finset.Icc (-⌈2 * (K + a) / a⌉) ⌈2 * (K + a) / a⌉ with hL
  have hLmem : ∀ j : ℤ, |(j : ℝ) * (a / 2)| ≤ K + a → j ∈ L := by
    intro j hj
    have ha2 : 0 < a / 2 := by linarith
    have hj' : |(j : ℝ)| ≤ 2 * (K + a) / a := by
      rw [abs_mul, abs_of_pos ha2] at hj
      rw [le_div_iff₀ ha]; linarith
    have hc := Int.le_ceil (2 * (K + a) / a)
    rw [Finset.mem_Icc]
    constructor
    · have : (-(⌈2 * (K + a) / a⌉ : ℤ) : ℝ) ≤ j := by
        push_cast; linarith [neg_abs_le (j : ℝ)]
      exact_mod_cast this
    · have : (j : ℝ) ≤ (⌈2 * (K + a) / a⌉ : ℤ) := by
        linarith [le_abs_self (j : ℝ)]
      exact_mod_cast this
  have hLcard : (L.card : ℝ) ≤ 4 * (K + a) / a + 1 + 2 := by
    rw [hL, Int.card_Icc]
    have hc := Int.ceil_lt_add_one (2 * (K + a) / a)
    have hpos : 0 ≤ 2 * (K + a) / a := by positivity
    have h0 : (0 : ℤ) ≤ ⌈2 * (K + a) / a⌉ := Int.ceil_nonneg hpos
    have hnn : (0 : ℤ) ≤ ⌈2 * (K + a) / a⌉ + 1 - -⌈2 * (K + a) / a⌉ := by omega
    have : ((⌈2 * (K + a) / a⌉ + 1 - -⌈2 * (K + a) / a⌉).toNat : ℝ) =
        2 * (⌈2 * (K + a) / a⌉ : ℝ) + 1 := by
      rw [show ((⌈2 * (K + a) / a⌉ + 1 - -⌈2 * (K + a) / a⌉).toNat : ℝ) =
          (((⌈2 * (K + a) / a⌉ + 1 - -⌈2 * (K + a) / a⌉).toNat : ℤ) : ℝ) from
          (Int.cast_natCast _).symm, Int.toNat_of_nonneg hnn]
      push_cast; ring
    rw [this]
    have : (4 * (K + a) / a) = 2 * (2 * (K + a) / a) := by ring
    linarith
  -- cover by the windows around the hits
  have hsub := oscillating_subset_hits (K := K) (w := w) hD hf ha
  have hsub' : {x | x ∈ D ∧ |f x| ≤ K ∧ ∃ y ∈ D, |y - x| ≤ w ∧ a < |f y - f x|} ⊆
      ⋃ j ∈ L, ⋃ z ∈ (hm j).1.toFinset, Icc (z - w) (z + w) := by
    intro x hx
    have := hsub hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨j, hj, z, hz, hzx⟩ := this
    exact ⟨j, hLmem j hj, z, (hm j).1.mem_toFinset.mpr hz, hzx⟩
  calc volume {x | x ∈ D ∧ |f x| ≤ K ∧ ∃ y ∈ D, |y - x| ≤ w ∧ a < |f y - f x|}
      ≤ volume (⋃ j ∈ L, ⋃ z ∈ (hm j).1.toFinset, Icc (z - w) (z + w)) := measure_mono hsub'
    _ ≤ ∑ j ∈ L, volume (⋃ z ∈ (hm j).1.toFinset, Icc (z - w) (z + w)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ L, ∑ z ∈ (hm j).1.toFinset, volume (Icc (z - w) (z + w)) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ = ∑ j ∈ L, ∑ _z ∈ (hm j).1.toFinset, ENNReal.ofReal (2 * w) := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro z _
        rw [Real.volume_Icc]; congr 1; ring
    _ = ∑ j ∈ L, ((hm j).1.toFinset.card : ENNReal) * ENNReal.ofReal (2 * w) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _j ∈ L, (m : ENNReal) * ENNReal.ofReal (2 * w) := by
        apply Finset.sum_le_sum; intro j _
        gcongr
        have h1 := (hm j).2
        rw [Set.ncard_eq_toFinset_card _ (hm j).1] at h1
        exact_mod_cast h1
    _ = (L.card : ENNReal) * ((m : ENNReal) * ENNReal.ofReal (2 * w)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((4 * (K + a) / a + 1 + 2) * m * (2 * w)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_right hLcard (by positivity)

end

end Submission.Lib.K4ProjectedGroups
