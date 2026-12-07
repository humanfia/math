import Submission.LowerBounds
import Submission.SchlafliAffineExclusion
import Submission.SchlafliEnumeration
import Submission.SchlafliSimilarity

namespace Submission.ClassificationUpper

open LeanEval.Geometry.PlatonicClassification
open Submission.Helpers
open Submission.LowerBounds
open Submission.SchlafliAffineExclusion
open Submission.SchlafliEnumeration
open Submission.SchlafliInvariant
open Submission.SchlafliSimilarity

/-- The five admissible Schläfli strings in dimension three. -/
def threeSymbolPattern (i : Fin 5) (q : Fin 2) : ℕ :=
  if i = 0 then ![3, 3] q
  else if i = 1 then ![4, 3] q
  else if i = 2 then ![3, 4] q
  else if i = 3 then ![5, 3] q
  else ![3, 5] q

theorem exists_threeSymbolPattern
    (P : regularPolytopes 3) :
    ∃ i : Fin 5, ∀ q,
      schlafliSymbol P.1 P.2 q =
        threeSymbolPattern i q := by
  rcases schlafliSymbol_three_classification P.1 P.2 with
    h | h | h | h | h
  · refine ⟨0, ?_⟩
    intro q
    fin_cases q <;> simp_all [threeSymbolPattern]
  · refine ⟨1, ?_⟩
    intro q
    fin_cases q <;> simp_all [threeSymbolPattern]
  · refine ⟨2, ?_⟩
    intro q
    fin_cases q <;> simp_all [threeSymbolPattern]
  · refine ⟨3, ?_⟩
    intro q
    fin_cases q <;> simp_all [threeSymbolPattern]
  · refine ⟨4, ?_⟩
    intro q
    fin_cases q <;> simp_all [threeSymbolPattern]

/-- The numerical Schläfli code of a regular three-polytope. -/
noncomputable def threeSymbolCode
    (P : regularPolytopes 3) : Fin 5 :=
  Classical.choose (exists_threeSymbolPattern P)

theorem threeSymbolCode_spec
    (P : regularPolytopes 3) (q : Fin 2) :
    schlafliSymbol P.1 P.2 q =
      threeSymbolPattern (threeSymbolCode P) q :=
  Classical.choose_spec (exists_threeSymbolPattern P) q

theorem threeSymbolCode_complete
    (P Q : regularPolytopes 3)
    (hcode : threeSymbolCode P = threeSymbolCode Q) :
    regularSimilar 3 P Q := by
  apply similar_of_schlafliSymbol_eq P.1 Q.1 P.2 Q.2 (by norm_num)
  funext q
  rw [threeSymbolCode_spec, threeSymbolCode_spec, hcode]

theorem platonicCount_three_le_five :
    platonicCount 3 ≤ 5 :=
  platonicCount_le_of_complete_invariant
    threeSymbolCode threeSymbolCode_complete

/-- The six admissible Schläfli strings in dimension four. -/
def fourSymbolPattern (i : Fin 6) (q : Fin 3) : ℕ :=
  if i = 0 then ![3, 3, 3] q
  else if i = 1 then ![4, 3, 3] q
  else if i = 2 then ![3, 3, 4] q
  else if i = 3 then ![3, 4, 3] q
  else if i = 4 then ![5, 3, 3] q
  else ![3, 3, 5] q

theorem exists_fourSymbolPattern
    (P : regularPolytopes 4) :
    ∃ i : Fin 6, ∀ q,
      schlafliSymbol P.1 P.2 q =
        fourSymbolPattern i q := by
  rcases schlafliSymbol_four_classification P.1 P.2 with
    h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]
  · refine ⟨1, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]
  · refine ⟨2, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]
  · refine ⟨3, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]
  · refine ⟨4, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]
  · refine ⟨5, ?_⟩
    intro q
    fin_cases q <;> simp_all [fourSymbolPattern]

/-- The numerical Schläfli code of a regular four-polytope. -/
noncomputable def fourSymbolCode
    (P : regularPolytopes 4) : Fin 6 :=
  Classical.choose (exists_fourSymbolPattern P)

theorem fourSymbolCode_spec
    (P : regularPolytopes 4) (q : Fin 3) :
    schlafliSymbol P.1 P.2 q =
      fourSymbolPattern (fourSymbolCode P) q :=
  Classical.choose_spec (exists_fourSymbolPattern P) q

theorem fourSymbolCode_complete
    (P Q : regularPolytopes 4)
    (hcode : fourSymbolCode P = fourSymbolCode Q) :
    regularSimilar 4 P Q := by
  apply similar_of_schlafliSymbol_eq P.1 Q.1 P.2 Q.2 (by norm_num)
  funext q
  rw [fourSymbolCode_spec, fourSymbolCode_spec, hcode]

theorem platonicCount_four_le_six :
    platonicCount 4 ≤ 6 :=
  platonicCount_le_of_complete_invariant
    fourSymbolCode fourSymbolCode_complete

/-- The three admissible high-dimensional strings: all threes, a four
at the left endpoint, or a four at the right endpoint. -/
def highSymbolPattern (d : ℕ) (i : Fin 3)
    (q : Fin (d - 1)) : ℕ :=
  if i = 0 then 3
  else if i = 1 then
    if q.val = 0 then 4 else 3
  else if q.val + 2 = d then 4 else 3

theorem exists_highSymbolPattern {d : ℕ}
    (hd : 5 ≤ d) (P : regularPolytopes d) :
    ∃ i : Fin 3, ∀ q,
      schlafliSymbol P.1 P.2 q =
        highSymbolPattern d i q := by
  rcases schlafliSymbol_high_classification
      P.1 P.2 hd with hall | hleft | hright
  · refine ⟨0, ?_⟩
    intro q
    simpa [highSymbolPattern] using hall q
  · rcases hleft with ⟨hzero, hrest⟩
    refine ⟨1, ?_⟩
    intro q
    by_cases hq : q.val = 0
    · have hqzero :
          q = (⟨0, by omega⟩ : Fin (d - 1)) := by
        apply Fin.ext
        exact hq
      rw [show highSymbolPattern d (1 : Fin 3) q = 4 by
        simp [highSymbolPattern, hq]]
      simpa only [hqzero] using hzero
    · simpa [highSymbolPattern, hq] using hrest q hq
  · rcases hright with ⟨hlast, hrest⟩
    refine ⟨2, ?_⟩
    intro q
    by_cases hq : q.val + 2 = d
    · have hqlast :
          q = (⟨d - 2, by omega⟩ : Fin (d - 1)) := by
        apply Fin.ext
        change q.val = d - 2
        omega
      rw [show highSymbolPattern d (2 : Fin 3) q = 4 by
        simp [highSymbolPattern, hq]]
      simpa only [hqlast] using hlast
    · simpa [highSymbolPattern, hq] using hrest q hq

/-- The numerical Schläfli code of a high-dimensional regular
polytope. -/
noncomputable def highSymbolCode (d : ℕ) (hd : 5 ≤ d)
    (P : regularPolytopes d) : Fin 3 :=
  Classical.choose (exists_highSymbolPattern hd P)

theorem highSymbolCode_spec (d : ℕ) (hd : 5 ≤ d)
    (P : regularPolytopes d) (q : Fin (d - 1)) :
    schlafliSymbol P.1 P.2 q =
      highSymbolPattern d (highSymbolCode d hd P) q :=
  Classical.choose_spec (exists_highSymbolPattern hd P) q

theorem highSymbolCode_complete (d : ℕ) (hd : 5 ≤ d)
    (P Q : regularPolytopes d)
    (hcode :
      highSymbolCode d hd P = highSymbolCode d hd Q) :
    regularSimilar d P Q := by
  apply similar_of_schlafliSymbol_eq
    P.1 Q.1 P.2 Q.2 (by omega)
  funext q
  rw [highSymbolCode_spec d hd P q,
    highSymbolCode_spec d hd Q q, hcode]

/-- Exact high-dimensional classification, combining the three
verified standard models with the complete Schläfli code. -/
theorem platonicCount_high_eq_three
    (d : ℕ) (hd : 5 ≤ d) :
    platonicCount d = 3 := by
  apply le_antisymm
  · exact platonicCount_le_of_complete_invariant
      (highSymbolCode d hd)
      (highSymbolCode_complete d hd)
  · exact platonic_lower_bounds.2 d (by omega)

/-- After the exceptional models supply the two low-dimensional lower
bounds, the numerical classification and rigidity results assemble the
benchmark statement directly. -/
theorem classification_of_exceptional_lower_bounds
    (hthree : 5 ≤ platonicCount 3)
    (hfour : 6 ≤ platonicCount 4) :
    platonicCount 2 = ⊤ ∧
      platonicCount 3 = 5 ∧
        platonicCount 4 = 6 ∧
          ∀ d, 5 ≤ d → platonicCount d = 3 := by
  refine
    ⟨platonic_lower_bounds.1,
      le_antisymm platonicCount_three_le_five hthree,
      le_antisymm platonicCount_four_le_six hfour, ?_⟩
  exact platonicCount_high_eq_three

end Submission.ClassificationUpper
