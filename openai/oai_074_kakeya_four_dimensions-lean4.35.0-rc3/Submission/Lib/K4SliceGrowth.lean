import Mathlib

/-!
# Slice growth (x1047)

Adapted from: here:o289 (x1047, `Submission/Obl/k4_profile_adapted_potential_completion/SliceGrowth.lean`).

The clean geometric lemma of x1056's kinetic-rigidity route (o290 thread, 05:04Z): a set that is
sparse along a direction at scale `L` grows by a factor `1 / (2 φ)` under the Minkowski sum with
a segment of length `L` in that direction. Stated with a measurable superset `B` (in the use, the
support of the later-time event law), so no measurability of Minkowski sums is needed.

* `volume_le_of_sparse_window` (1-D): if `vol (A ∩ [x, x + L]) ≤ φ L` for all `x` and
  `A + [0, L] ⊆ B`, then `vol A ≤ 2 φ vol B`.
* `volume_le_of_sparse_slices` (2-D, direction of the first coordinate, by Fubini).
-/

namespace Submission.Lib.K4SliceGrowth

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The cells `[k L, (k+1) L)`. -/
def cell (L : ℝ) (k : ℤ) : Set ℝ := Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L)

lemma mem_cell_floor {L : ℝ} (hL : 0 < L) (x : ℝ) : x ∈ cell L ⌊x / L⌋ := by
  unfold cell
  have h1 := Int.floor_le (x / L)
  have h2 := Int.lt_floor_add_one (x / L)
  constructor
  · rw [← le_div_iff₀ hL]; exact h1
  · rw [← div_lt_iff₀ hL]; exact h2

lemma iUnion_cell {L : ℝ} (hL : 0 < L) : (⋃ k : ℤ, cell L k) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, mem_cell_floor hL x⟩

/-- Two points in cells of indices differing by at least two are more than `L` apart. -/
lemma lt_of_cell_cell {L : ℝ} (hL : 0 < L) {k k' : ℤ} (hk : k + 2 ≤ k') {a a' : ℝ}
    (ha : a ∈ cell L k) (ha' : a' ∈ cell L k') : a + L < a' := by
  unfold cell at ha ha'
  have : ((k : ℝ) + 2) * L ≤ (k' : ℝ) * L := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    exact_mod_cast hk
  nlinarith [ha.2, ha'.1]

/-- **One-dimensional slice growth.** If every window of length `L` contains at most `φ L` of
`A`, then any measurable `B` containing `A + [0, L]` has `volume A ≤ 2 φ volume B`. -/
theorem volume_le_of_sparse_window (A B : Set ℝ) {L φ : ℝ} (hL : 0 < L) (hφ : 0 ≤ φ)
    (hsparse : ∀ x, volume (A ∩ Icc x (x + L)) ≤ ENNReal.ofReal (φ * L))
    (hAB : ∀ a ∈ A, ∀ s ∈ Icc (0 : ℝ) L, a + s ∈ B) :
    volume A ≤ 2 * ENNReal.ofReal φ * volume B := by
  classical
  set K : Set ℤ := {k | (A ∩ cell L k).Nonempty} with hK
  let a : ℤ → ℝ := fun k => if h : (A ∩ cell L k).Nonempty then h.some else 0
  have ha : ∀ k ∈ K, a k ∈ A ∩ cell L k := by
    intro k hk
    simp only [a, dif_pos (show (A ∩ cell L k).Nonempty from hk)]
    exact Set.Nonempty.some_mem hk
  -- step 1: cover `A` by the cells
  have h1 : volume A ≤ ∑' k : ℤ, K.indicator (fun _ => ENNReal.ofReal (φ * L)) k := by
    calc volume A = volume (⋃ k : ℤ, A ∩ cell L k) := by
          rw [← Set.inter_iUnion, iUnion_cell hL, Set.inter_univ]
      _ ≤ ∑' k : ℤ, volume (A ∩ cell L k) := measure_iUnion_le _
      _ ≤ _ := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          by_cases hk : k ∈ K
          · rw [Set.indicator_of_mem hk]
            refine le_trans (measure_mono ?_) (hsparse ((k : ℝ) * L))
            intro x hx
            refine ⟨hx.1, hx.2.1, ?_⟩
            have := hx.2.2
            nlinarith
          · rw [Set.indicator_of_notMem hk]
            have : A ∩ cell L k = ∅ := Set.not_nonempty_iff_eq_empty.1 hk
            rw [this, measure_empty]
  -- step 2: each parity class of nonempty cells gives disjoint intervals inside `B`
  have h2 : ∀ p : ℤ, ENNReal.ofReal L *
      ∑' k : ℤ, ({k | k ∈ K ∧ k % 2 = p} : Set ℤ).indicator (fun _ => (1 : ℝ≥0∞)) k
        ≤ volume B := by
    intro p
    rw [ENNReal.tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun F => ?_
    set G := F.filter (fun k => k ∈ K ∧ k % 2 = p) with hG
    have hsum : ∑ k ∈ F, ({k | k ∈ K ∧ k % 2 = p} : Set ℤ).indicator (fun _ => (1 : ℝ≥0∞)) k
        = ∑ k ∈ G, (1 : ℝ≥0∞) := by
      rw [hG, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ K ∧ k % 2 = p
      · rw [Set.indicator_of_mem (show k ∈ {k | k ∈ K ∧ k % 2 = p} from h), if_pos h]
      · rw [Set.indicator_of_notMem (show k ∉ {k | k ∈ K ∧ k % 2 = p} from h), if_neg h]
    rw [hsum, Finset.mul_sum]
    have hdisj : (G : Set ℤ).PairwiseDisjoint (fun k => Icc (a k) (a k + L)) := by
      intro k hk k' hk' hne
      simp only [hG, Finset.coe_filter, Set.mem_ofPred_eq] at hk hk'
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rcases (show k + 2 ≤ k' ∨ k' + 2 ≤ k by omega) with h | h
      · have := lt_of_cell_cell hL h (ha k hk.2.1).2 (ha k' hk'.2.1).2
        linarith [hx.2, hx'.1]
      · have := lt_of_cell_cell hL h (ha k' hk'.2.1).2 (ha k hk.2.1).2
        linarith [hx.1, hx'.2]
    calc ∑ k ∈ G, ENNReal.ofReal L * 1 = ∑ k ∈ G, volume (Icc (a k) (a k + L)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.volume_Icc, mul_one]; congr 1; ring
      _ = volume (⋃ k ∈ G, Icc (a k) (a k + L)) :=
          (measure_biUnion_finset hdisj fun k _ => measurableSet_Icc).symm
      _ ≤ volume B := by
          apply measure_mono
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨k, hkG, hx⟩ := hx
          simp only [hG, Finset.mem_filter] at hkG
          have hak := (ha k hkG.2.1).1
          have hs : x - a k ∈ Icc (0 : ℝ) L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := hAB (a k) hak (x - a k) hs
          simpa using this
  -- combine
  have hsplit : ∑' k : ℤ, K.indicator (fun _ => ENNReal.ofReal (φ * L)) k
      = ENNReal.ofReal φ * (ENNReal.ofReal L *
          ∑' k : ℤ, ({k | k ∈ K ∧ k % 2 = 0} : Set ℤ).indicator (fun _ => (1 : ℝ≥0∞)) k)
        + ENNReal.ofReal φ * (ENNReal.ofReal L *
          ∑' k : ℤ, ({k | k ∈ K ∧ k % 2 = 1} : Set ℤ).indicator (fun _ => (1 : ℝ≥0∞)) k) := by
    rw [← mul_add, ← mul_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    by_cases hk : k ∈ K
    · rw [Set.indicator_of_mem hk]
      rcases hpar with h | h
      · rw [Set.indicator_of_mem (show k ∈ {k | k ∈ K ∧ k % 2 = 0} from ⟨hk, h⟩),
          Set.indicator_of_notMem (show k ∉ {k | k ∈ K ∧ k % 2 = 1} from fun h' => by
            have h'' : k % 2 = 1 := h'.2; omega)]
        rw [add_zero, mul_one, ENNReal.ofReal_mul hφ]
      · rw [Set.indicator_of_notMem (show k ∉ {k | k ∈ K ∧ k % 2 = 0} from fun h' => by
            have h'' : k % 2 = 0 := h'.2; omega),
          Set.indicator_of_mem (show k ∈ {k | k ∈ K ∧ k % 2 = 1} from ⟨hk, h⟩)]
        rw [zero_add, mul_one, ENNReal.ofReal_mul hφ]
    · rw [Set.indicator_of_notMem hk,
        Set.indicator_of_notMem (show k ∉ {k | k ∈ K ∧ k % 2 = 0} from fun h' => hk h'.1),
        Set.indicator_of_notMem (show k ∉ {k | k ∈ K ∧ k % 2 = 1} from fun h' => hk h'.1)]
      simp
  calc volume A ≤ _ := h1
    _ = _ := hsplit
    _ ≤ ENNReal.ofReal φ * volume B + ENNReal.ofReal φ * volume B := by
        gcongr
        · exact h2 0
        · exact h2 1
    _ = 2 * ENNReal.ofReal φ * volume B := by ring

/-- **Two-dimensional slice growth** (direction of the first coordinate). If every horizontal
slice of `A` is `φ`-sparse at scale `L`, then any measurable `B` containing `A + [0, L] e₁` has
`volume A ≤ 2 φ volume B`. Rotate coordinates for another direction. -/
theorem volume_le_of_sparse_slices (A B : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) {L φ : ℝ} (hL : 0 < L) (hφ : 0 ≤ φ)
    (hsparse : ∀ y x : ℝ, volume ((fun t : ℝ => (t, y)) ⁻¹' A ∩ Icc x (x + L)) ≤
      ENNReal.ofReal (φ * L))
    (hAB : ∀ p ∈ A, ∀ s ∈ Icc (0 : ℝ) L, (p.1 + s, p.2) ∈ B) :
    volume A ≤ 2 * ENNReal.ofReal φ * volume B := by
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply_symm hA, Measure.prod_apply_symm hB, ← lintegral_const_mul _
      (measurable_measure_prodMk_right hB)]
  refine lintegral_mono fun y => ?_
  refine volume_le_of_sparse_window _ _ hL hφ (hsparse y) ?_
  intro a ha s hs
  exact hAB (a, y) ha s hs

end

end Submission.Lib.K4SliceGrowth
