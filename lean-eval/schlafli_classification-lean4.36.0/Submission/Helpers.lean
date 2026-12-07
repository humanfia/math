import ChallengeDeps
import Submission.Geometry
import Submission.Similarity

noncomputable section

namespace Submission.Helpers

open LeanEval.Geometry.SchlafliClassification
open Submission.Similarity

/-- The similarity classes whose extended cardinality defines `platonicCount`. -/
def similarityClasses (d : ℕ) : Set (Set (regularPolytopes d)) :=
  {S | ∃ P, S = {Q : regularPolytopes d | regularSimilar d P Q}}

/-- The similarity class represented by a regular polytope. -/
def similarityClass (d : ℕ) (P : regularPolytopes d) :
    Set (regularPolytopes d) :=
  {Q | regularSimilar d P Q}

theorem similarityClass_eq_iff (d : ℕ) (P Q : regularPolytopes d) :
    similarityClass d P = similarityClass d Q ↔
      regularSimilar d P Q := by
  constructor
  · intro h
    apply regularSimilar_symm d
    have hPP : P ∈ similarityClass d P :=
      regularSimilar_refl d P
    rw [h] at hPP
    exact hPP
  · intro h
    ext R
    constructor
    · intro hPR
      exact regularSimilar_trans d (regularSimilar_symm d h) hPR
    · intro hQR
      exact regularSimilar_trans d h hQR

/-- Send a quotient class to its concrete set of representatives. -/
noncomputable def quotientClassMap (d : ℕ) :
    Quotient (regularSimilarSetoid d) → similarityClasses d :=
  Quotient.lift
    (fun P =>
      ⟨similarityClass d P, ⟨P, rfl⟩⟩)
    (fun P Q h =>
      Subtype.ext ((similarityClass_eq_iff d P Q).2 h))

/-- The concrete class sets counted by `platonicCount` are canonically
equivalent to the quotient by `regularSimilar`. -/
noncomputable def quotientEquivSimilarityClasses (d : ℕ) :
    Quotient (regularSimilarSetoid d) ≃ similarityClasses d := by
  apply Equiv.ofBijective (quotientClassMap d)
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro P Q h
    apply Quotient.sound
    apply (similarityClass_eq_iff d P Q).1
    exact congr_arg Subtype.val h
  · intro S
    rcases S.property with ⟨P, hP⟩
    refine ⟨Quotient.mk _ P, ?_⟩
    apply Subtype.ext
    exact hP.symm

theorem platonicCount_eq_encard_similarityClasses (d : ℕ) :
    platonicCount d = (similarityClasses d).encard :=
  rfl

/-- Express `platonicCount` as the extended cardinality of the genuine
similarity quotient. -/
theorem platonicCount_eq_card_quotient (d : ℕ) :
    platonicCount d = ENat.card (Quotient (regularSimilarSetoid d)) := by
  rw [platonicCount_eq_encard_similarityClasses, Set.encard]
  exact ENat.card_congr (quotientEquivSimilarityClasses d).symm

/-- Regular representatives with pairwise distinct vertex counts give a lower
bound on the number of similarity classes. -/
theorem coe_le_platonicCount_of_injective_vertexCard {d n : ℕ}
    (representative : Fin n → regularPolytopes d)
    (hcard :
      Function.Injective
        (fun i => (representative i).val.vertices.card)) :
    (n : ℕ∞) ≤ platonicCount d := by
  let classOf : Fin n → Quotient (regularSimilarSetoid d) :=
    fun i => Quotient.mk _ (representative i)
  have hinjective : Function.Injective classOf := by
    intro i j hij
    apply hcard
    simpa [classOf] using congr_arg (quotientVertexCard d) hij
  rw [platonicCount_eq_card_quotient]
  simpa using ENat.card_le_card_of_injective hinjective

/-- A complete list of pairwise non-similar representatives identifies the
similarity quotient with its finite index type. -/
noncomputable def quotientEquivFinOfRepresentatives {d n : ℕ}
    (representative : Fin n → regularPolytopes d)
    (pairwise :
      ∀ {i j}, regularSimilar d (representative i) (representative j) →
        i = j)
    (complete :
      ∀ P : regularPolytopes d,
        ∃ i, regularSimilar d (representative i) P) :
    Quotient (regularSimilarSetoid d) ≃ Fin n := by
  let classOf : Fin n → Quotient (regularSimilarSetoid d) :=
    fun i => Quotient.mk _ (representative i)
  have hinjective : Function.Injective classOf := by
    intro i j hij
    exact pairwise (Quotient.exact hij)
  have hsurjective : Function.Surjective classOf := by
    intro q
    refine Quotient.inductionOn q ?_
    intro P
    rcases complete P with ⟨i, hi⟩
    exact ⟨i, Quotient.sound hi⟩
  exact (Equiv.ofBijective classOf ⟨hinjective, hsurjective⟩).symm

/-- Compute `platonicCount` from a complete list of pairwise non-similar
regular representatives. -/
theorem platonicCount_eq_of_representatives {d n : ℕ}
    (representative : Fin n → regularPolytopes d)
    (pairwise :
      ∀ {i j}, regularSimilar d (representative i) (representative j) →
        i = j)
    (complete :
      ∀ P : regularPolytopes d,
        ∃ i, regularSimilar d (representative i) P) :
    platonicCount d = n := by
  rw [platonicCount_eq_card_quotient]
  calc
    ENat.card (Quotient (regularSimilarSetoid d)) =
        ENat.card (Fin n) :=
      ENat.card_congr
        (quotientEquivFinOfRepresentatives representative pairwise complete)
    _ = n := by simp

/-- Distinct vertex counts discharge the pairwise-distinctness requirement for
a complete list of regular representatives. -/
theorem platonicCount_eq_of_vertexCard_representatives {d n : ℕ}
    (representative : Fin n → regularPolytopes d)
    (hcard :
      Function.Injective
        (fun i => (representative i).val.vertices.card))
    (complete :
      ∀ P : regularPolytopes d,
        ∃ i, regularSimilar d (representative i) P) :
    platonicCount d = n := by
  apply platonicCount_eq_of_representatives representative
  · intro i j hij
    apply hcard
    exact (regularSimilar_vertexCard d hij).symm
  · exact complete

/-- Reduce a dimension-specific classification to an explicit finite indexing
equivalence for its similarity classes. -/
theorem platonicCount_eq_of_equiv_fin {d n : ℕ}
    (e : similarityClasses d ≃ Fin n) :
    platonicCount d = n := by
  rw [platonicCount_eq_encard_similarityClasses, Set.encard]
  calc
    ENat.card (similarityClasses d) = ENat.card (Fin n) := ENat.card_congr e
    _ = n := by simp

/-- A complete, surjective finite label for regular polytopes enumerates their
similarity classes. This is the interface naturally supplied by Schläfli
symbols: completeness says that two polytopes have the same label exactly when
they are similar, while surjectivity supplies every listed class. -/
noncomputable def similarityClassesEquivFinOfLabel {d n : ℕ}
    (label : regularPolytopes d → Fin n)
    (classifies :
      ∀ P Q, regularSimilar d P Q ↔ label P = label Q)
    (onto : Function.Surjective label) :
    similarityClasses d ≃ Fin n := by
  classical
  refine Equiv.ofBijective
    (fun S => label (Classical.choose S.property)) ?_
  constructor
  · intro S T hST
    apply Subtype.ext
    let P := Classical.choose S.property
    let Q := Classical.choose T.property
    have hP :
        (S : Set (regularPolytopes d)) =
          {R | regularSimilar d P R} := by
      simpa [P] using Classical.choose_spec S.property
    have hQ :
        (T : Set (regularPolytopes d)) =
          {R | regularSimilar d Q R} := by
      simpa [Q] using Classical.choose_spec T.property
    have hlabel : label P = label Q := by
      simpa [P, Q] using hST
    ext R
    rw [hP, hQ]
    simp only [Set.mem_setOf_eq]
    rw [classifies P R, classifies Q R, hlabel]
  · intro i
    rcases onto i with ⟨P, hP⟩
    let S : similarityClasses d :=
      ⟨{Q | regularSimilar d P Q}, ⟨P, rfl⟩⟩
    refine ⟨S, ?_⟩
    let Q := Classical.choose S.property
    have hQ :
        (S : Set (regularPolytopes d)) =
          {R | regularSimilar d Q R} := by
      simpa [Q] using Classical.choose_spec S.property
    change label Q = i
    have hPP : regularSimilar d P P :=
      (classifies P P).2 rfl
    have hQP : regularSimilar d Q P := by
      have hp_mem_S : P ∈ (S : Set (regularPolytopes d)) := by
        simpa [S] using hPP
      have hp_mem_classQ :
          P ∈ ({R | regularSimilar d Q R} :
            Set (regularPolytopes d)) := by
        rw [← hQ]
        exact hp_mem_S
      exact hp_mem_classQ
    exact ((classifies Q P).1 hQP).trans hP

/-- Compute `platonicCount` from a finite Schläfli-style class label. -/
theorem platonicCount_eq_of_label {d n : ℕ}
    (label : regularPolytopes d → Fin n)
    (classifies :
      ∀ P Q, regularSimilar d P Q ↔ label P = label Q)
    (onto : Function.Surjective label) :
    platonicCount d = n :=
  platonicCount_eq_of_equiv_fin
    (similarityClassesEquivFinOfLabel label classifies onto)

/-- A finite-valued invariant complete for similarity gives an upper bound on
the number of similarity classes.  Choosing one representative from each
class is enough; invariance of the code in the other direction is not needed. -/
theorem platonicCount_le_of_complete_invariant {d n : ℕ}
    (code : regularPolytopes d → Fin n)
    (complete :
      ∀ P Q, code P = code Q → regularSimilar d P Q) :
    platonicCount d ≤ n := by
  let representative : similarityClasses d → regularPolytopes d :=
    fun S => Classical.choose S.property
  let classCode : similarityClasses d → Fin n :=
    fun S => code (representative S)
  have hinjective : Function.Injective classCode := by
    intro S T hcode
    apply Subtype.ext
    let P := representative S
    let Q := representative T
    have hS :
        (S : Set (regularPolytopes d)) =
          similarityClass d P := by
      simpa only [P, representative, similarityClass] using
        Classical.choose_spec S.property
    have hT :
        (T : Set (regularPolytopes d)) =
          similarityClass d Q := by
      simpa only [Q, representative, similarityClass] using
        Classical.choose_spec T.property
    rw [hS, hT]
    apply (similarityClass_eq_iff d P Q).2
    apply complete
    simpa only [classCode, P, Q] using hcode
  rw [platonicCount_eq_encard_similarityClasses, Set.encard]
  simpa using ENat.card_le_card_of_injective hinjective

/-- The finite classifying data needed for the three clauses of Schläfli's
enumeration. -/
structure FiniteClassification where
  dimThree : similarityClasses 3 ≃ Fin 5
  dimFour : similarityClasses 4 ≃ Fin 6
  highDimensional :
    ∀ d, 5 ≤ d → similarityClasses d ≃ Fin 3

theorem schlafli_classification_of_finiteClassification
    (classification : FiniteClassification) :
    platonicCount 3 = 5 ∧
      platonicCount 4 = 6 ∧
        ∀ d, 5 ≤ d → platonicCount d = 3 := by
  refine ⟨platonicCount_eq_of_equiv_fin classification.dimThree,
    platonicCount_eq_of_equiv_fin classification.dimFour, ?_⟩
  intro d hd
  exact platonicCount_eq_of_equiv_fin (classification.highDimensional d hd)

noncomputable def equivFinOfEncardEq {α : Type*} {s : Set α} {n : ℕ}
    (h : s.encard = n) : s ≃ Fin n := by
  letI : Fintype s := (Set.finite_of_encard_eq_coe h).fintype
  apply Fintype.equivFinOfCardEq
  exact ENat.coe_inj.mp ((Set.coe_fintypeCard s).trans h)

noncomputable def finiteClassificationOfCounts
    (dimThree : platonicCount 3 = 5)
    (dimFour : platonicCount 4 = 6)
    (highDimensional : ∀ d, 5 ≤ d → platonicCount d = 3) :
    FiniteClassification where
  dimThree :=
    equivFinOfEncardEq
      ((platonicCount_eq_encard_similarityClasses 3).symm.trans dimThree)
  dimFour :=
    equivFinOfEncardEq
      ((platonicCount_eq_encard_similarityClasses 4).symm.trans dimFour)
  highDimensional d hd :=
    equivFinOfEncardEq
      ((platonicCount_eq_encard_similarityClasses d).symm.trans
        (highDimensional d hd))

theorem schlafli_classification_iff_nonempty_finiteClassification :
    (platonicCount 3 = 5 ∧
      platonicCount 4 = 6 ∧
        ∀ d, 5 ≤ d → platonicCount d = 3) ↔
      Nonempty FiniteClassification := by
  constructor
  · rintro ⟨dimThree, dimFour, highDimensional⟩
    exact ⟨finiteClassificationOfCounts dimThree dimFour highDimensional⟩
  · rintro ⟨classification⟩
    exact schlafli_classification_of_finiteClassification classification

end Submission.Helpers
