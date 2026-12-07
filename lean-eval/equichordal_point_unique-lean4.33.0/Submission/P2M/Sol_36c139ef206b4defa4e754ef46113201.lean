import Submission.P2M.Context_681ae3a70cd649f4a2c9cfd25744e7c8
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_half_integer_transverse_factor_bound
import Mathlib.Tactic
                                                                             
                                                                             
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let ν := ((1 - 2 * b) / (1 + 2 * b)) * ((3 - 2 * b) / (3 + 2 * b))
    0 < ν ∧ ν < 1 ∧ fanWordCharacteristic b [true, true] = ν ∧
      ∀ w : List Bool, fanWordCharacteristic b w ≠ 1 → fanWordCharacteristic b w ≤ ν := by
  let ν := ((1 - 2 * b) / (1 + 2 * b)) * ((3 - 2 * b) / (3 + 2 * b))
  change 0 < ν ∧ ν < 1 ∧ _
  have hfactor := (half_integer_transverse_factor_bound b hb hb').2.2
  have hf0 : fanAxialMultiplier b 0 = 1 := (hfactor 0).2.2.1.mpr rfl
  have hf2 : fanAxialMultiplier b 2 = ν := by
    have hratio : ((-1 / 2 + (2 : ℤ) - b) / (-1 / 2 + (2 : ℤ) + b) : ℝ) =
        (3 - 2 * b) / (3 + 2 * b) := by
      push_cast
      apply (div_eq_div_iff (by linarith) (by linarith)).2
      ring
    change ((1 - 2 * b) / (1 + 2 * b)) * _ = ν
    rw [hratio]
  have hno2 : ∀ w : List Bool, 2 ∉ fanWordTrace w →
      fanWordActiveTrace w = [] ∧ (fanWordIndex 0 w = 0 ∨ fanWordIndex 0 w = 2) := by
    intro w
    induction w with
    | nil => simp [fanWordTrace, fanWordActiveTrace, fanWordIndex]
    | cons s w ih =>
      intro hnot
      obtain ⟨hactive, hidx⟩ := ih (fun h => hnot (List.mem_cons_of_mem _ h))
      have hk0 : fanWordIndex 0 w = 0 := hidx.elim id (fun hk =>
        False.elim (hnot (by simp [fanWordTrace, hk])))
      constructor
      · simpa [fanWordActiveTrace, fanWordTrace, hk0] using hactive
      · cases s <;> simp [fanWordIndex, fanNextIndex, hk0]
  have hprod : ∀ l : List ℤ,
      0 < (l.map (fanAxialMultiplier b)).prod ∧ (l.map (fanAxialMultiplier b)).prod ≤ 1 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      refine ⟨mul_pos (hfactor k).1 ih.1, ?_⟩
      simpa [fanAxialMultiplier] using
        mul_le_mul (hfactor k).2.1 ih.2 ih.1.le (by norm_num : (0 : ℝ) ≤ 1)
  have hmember : ∀ l : List ℤ, 2 ∈ l → (l.map (fanAxialMultiplier b)).prod ≤ fanAxialMultiplier b 2 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro hmem
      simp only [List.mem_cons] at hmem
      simp only [List.map_cons, List.prod_cons]
      rcases hmem with h | h
      · subst k
        simpa [fanAxialMultiplier] using
          mul_le_mul_of_nonneg_left (hprod l).2 (hfactor 2).1.le
      · calc
          fanAxialMultiplier b k * (l.map (fanAxialMultiplier b)).prod ≤
              (l.map (fanAxialMultiplier b)).prod :=
            mul_le_of_le_one_left (hprod l).1.le (hfactor k).2.1
          _ ≤ fanAxialMultiplier b 2 := ih h
  have hν0 : 0 < ν := hf2 ▸ (hfactor 2).1
  have hν1 : ν < 1 := by
    rw [← hf2]
    exact lt_of_le_of_ne (hfactor 2).2.1 (fun h => by
      have := (hfactor 2).2.2.1.mp h
      norm_num at this)
  refine ⟨hν0, hν1, ?_, ?_⟩
  · simp [fanWordCharacteristic, fanWordTrace, fanWordIndex, fanNextIndex, hf0, hf2, ν]
  · intro w hne
    have htwo : 2 ∈ fanWordTrace w := by
      by_contra h
      exact hne ((fanWordCharacteristic_product_bounds b hb hb').2.2 w |>.2.2.2.mpr (hno2 w h).1)
    exact (hmember (fanWordTrace w) htwo).trans hf2.le

