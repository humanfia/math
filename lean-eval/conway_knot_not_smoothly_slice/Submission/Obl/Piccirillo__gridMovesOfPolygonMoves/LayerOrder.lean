import Submission.Lib.GridMoveCalculus

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus

open Submission.Lib.RectangularDiagrams

/-- Rank first by slice and then by one transverse coordinate. The sign switches
between the two neighboring slices of any given slice. -/
noncomputable def sliceScore (i : ℤ) (x : ℝ) : ℝ :=
  i + Real.sigmoid (if i % 4 < 2 then x else -x)

theorem continuous_sliceScore (i : ℤ) : Continuous (sliceScore i) := by
  delta sliceScore
  split <;> fun_prop

theorem sliceScore_lt_of_level_lt {i j : ℤ} {x y : ℝ} (h : i < j) :
    sliceScore i x < sliceScore j y := by
  have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  unfold sliceScore
  linarith [Real.sigmoid_lt_one (if i % 4 < 2 then x else -x),
    Real.sigmoid_pos (if j % 4 < 2 then y else -y)]

theorem sliceScore_lt_iff (i : ℤ) (x y : ℝ) :
    sliceScore i x < sliceScore i y ↔ if i % 4 < 2 then x < y else y < x := by
  unfold sliceScore
  split <;> simp [Real.sigmoid_lt_iff]

theorem sliceScore_eq_iff (i j : ℤ) (x y : ℝ) :
    sliceScore i x = sliceScore j y ↔ i = j ∧ x = y := by
  constructor
  · intro e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (sliceScore_lt_of_level_lt lt).ne e |>.elim
    · refine ⟨rfl, ?_⟩
      unfold sliceScore at e
      split at e <;> simpa using e
    · exact (sliceScore_lt_of_level_lt gt).ne e.symm |>.elim
  · rintro ⟨rfl,rfl⟩; rfl

namespace Incidence

open Submission.Lib.GridMoveCalculus.Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

/-- Compare the transverse coordinates of the ends of the two columns whenever
both ends are on the same neighboring slice. -/
def endsBefore (level : R → ℤ) (x : R → ℝ) (a b : C) : Prop :=
  ∀ i j, level (D.markRow i a) = level (D.markRow j b) →
    x (D.markRow i a) < x (D.markRow j b)

private theorem compatible_symm (r : R ≃ Fin n.val) {a b : C} (h : D.compatible r a b) :
    D.compatible r b a := by unfold compatible noninterleaved at *; tauto

private theorem outside_pair {a b c d : ℕ}
    (ha : (a < c ∧ a < d) ∨ (c < a ∧ d < a))
    (hb : (b < c ∧ b < d) ∨ (c < b ∧ d < b)) : noninterleaved a b c d := by
  unfold noninterleaved
  omega

/-- Ends on the lower slice of `a` precede both ends of `b`; ends on its
upper slice follow both ends of `b`. -/
private theorem compatible_of_outer (r : R ≃ Fin n.val) (a b : C) (k : ℤ)
    (level : R → ℤ) (L : ∀ i, level (D.markRow i a) = k-1 ∨ level (D.markRow i a) = k+1)
    (lo : ∀ i j, level (D.markRow i a) = k-1 → r (D.markRow i a) < r (D.markRow j b))
    (hi : ∀ i j, level (D.markRow i a) = k+1 → r (D.markRow j b) < r (D.markRow i a)) :
    D.compatible r a b := by
  have outer (i : Bool) :
      ((r (D.markRow i a)).val < (r (D.x b)).val ∧ (r (D.markRow i a)).val < (r (D.o b)).val) ∨
      ((r (D.x b)).val < (r (D.markRow i a)).val ∧ (r (D.o b)).val < (r (D.markRow i a)).val) := by
    rcases L i with e | e
    · exact .inl ⟨lo i true e,lo i false e⟩
    · exact .inr ⟨hi i true e,hi i false e⟩
  exact outside_pair (outer true) (outer false)

theorem compatible_of_endsBefore (level : R → ℤ) (x : R → ℝ) (r : R ≃ Fin n.val)
    (rank : Refines (fun v => sliceScore (level v) (x v)) r) (k : ℤ) (a b : C)
    (la : ∀ i, level (D.markRow i a) = k-1 ∨ level (D.markRow i a) = k+1)
    (lb : ∀ j, level (D.markRow j b) = k-1 ∨ level (D.markRow j b) = k+1)
    (h : endsBefore D level x a b) : D.compatible r a b := by
  have compare (i j : Bool) :
      let A := D.markRow i a
      let B := D.markRow j b
      (level A < level B → r A < r B) ∧ (level B < level A → r B < r A) ∧
      (level A = level B → if (level A) % 4 < 2 then r A < r B else r B < r A) := by
    refine ⟨fun lt => rank _ _ (sliceScore_lt_of_level_lt lt),
      fun lt => rank _ _ (sliceScore_lt_of_level_lt lt), ?_⟩
    intro e
    have hcoord := h i j e
    split <;> rename_i dir
    · apply rank
      simp only [← e, sliceScore_lt_iff, ite_eq_left dir]
      exact hcoord
    · apply rank
      simp only [← e, sliceScore_lt_iff, ite_eq_right dir]
      exact hcoord
  by_cases orient : (k-1) % 4 < 2
  · have flip : ¬ (k+1) % 4 < 2 := by omega
    apply compatible_of_outer D r a b k level la
    · intro i j e
      rcases lb j with low | high
      · simpa only [e, ite_eq_left orient] using (compare i j).2.2 (e.trans low.symm)
      · exact (compare i j).1 (by omega)
    · intro i j e
      rcases lb j with low | high
      · exact (compare i j).2.1 (by omega)
      · simpa only [e, ite_eq_right flip] using (compare i j).2.2 (e.trans high.symm)
  · have flip : (k+1) % 4 < 2 := by omega
    apply compatible_symm D
    apply compatible_of_outer D r b a k level lb
    · intro j i e
      rcases la i with low | high
      · simpa only [low, ite_eq_right orient] using (compare i j).2.2 (low.trans e.symm)
      · exact (compare i j).2.1 (by omega)
    · intro j i e
      rcases la i with low | high
      · exact (compare i j).1 (by omega)
      · simpa only [high, ite_eq_left flip] using (compare i j).2.2 (high.trans e.symm)

/-- With adjacent-slice incidence, physical separation on the opposite
coordinate on each neighboring slice suffices for all ties to be legal. -/
theorem legalTies_of_slices (col : C → ℤ) (row : R → ℤ) (x : C → ℝ) (y : R → ℝ)
    (adj : ∀ c i, row (D.markRow i c) = col c-1 ∨ row (D.markRow i c) = col c+1)
    (clear : ∀ a b, a ≠ b → col a = col b → x a = x b →
      (∃ s, D.markRow s a = D.markRow (!s) b) ∨ endsBefore D row y a b ∨ endsBefore D row y b a) :
    D.legalTies (n := n) (fun c => sliceScore (col c) (x c)) (fun r => sliceScore (row r) (y r)) := by
  intro a b ne eq r rank
  obtain ⟨lev,coord⟩ := (sliceScore_eq_iff ..).mp eq
  rcases clear a b ne lev coord with sh | hab | hba
  · exact .inr sh
  · exact .inl (compatible_of_endsBefore D row y r rank (col a) a b (adj a) (lev ▸ adj b) hab)
  · exact .inl (compatible_symm D r
      (compatible_of_endsBefore D row y r rank (col b) b a (adj b) (lev ▸ adj a) hba))

end Incidence

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
