import Mathlib

abbrev putnam_1996_a3_solution : Prop := False
-- False

private def putnam_1996_a3_choices (s : Fin 20) : Finset (Fin 6) :=
  match s.val with
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 1, 4}
  | 3 => {0, 1, 5}
  | 4 => {0, 2, 3}
  | 5 => {0, 2, 4}
  | 6 => {0, 2, 5}
  | 7 => {0, 3, 4}
  | 8 => {0, 3, 5}
  | 9 => {0, 4, 5}
  | 10 => {1, 2, 3}
  | 11 => {1, 2, 4}
  | 12 => {1, 2, 5}
  | 13 => {1, 3, 4}
  | 14 => {1, 3, 5}
  | 15 => {1, 4, 5}
  | 16 => {2, 3, 4}
  | 17 => {2, 3, 5}
  | 18 => {2, 4, 5}
  | _ => {3, 4, 5}

private lemma putnam_1996_a3_choices_containing_card :
    ∀ courses : Finset (Fin 6), courses.card = 2 →
      (Finset.univ.filter (fun s : Fin 20 => courses ⊆ putnam_1996_a3_choices s)).card = 4 := by
  native_decide

private lemma putnam_1996_a3_choices_avoiding_card :
    ∀ courses : Finset (Fin 6), courses.card = 2 →
      (Finset.univ.filter
        (fun s : Fin 20 => ∀ c, c ∈ courses → c ∉ putnam_1996_a3_choices s)).card = 4 := by
  native_decide

/--
Suppose that each of 20 students has made a choice of anywhere from 0 to 6 courses from a total of 6 courses offered. Prove or disprove: there are 5 students and 2 courses such that all 5 have chosen both courses or all 5 have chosen neither course.
-/
theorem putnam_1996_a3 :
    (∀ choices : Fin 20 → Set (Fin 6),
      ∃ (students : Finset (Fin 20)) (courses : Finset (Fin 6)),
        students.card = 5 ∧
        courses.card = 2 ∧
        (↑courses ⊆ ⋂ s ∈ students, choices s ∨ ↑courses ⊆ ⋂ s ∈ students, (choices s)ᶜ))
    ↔ putnam_1996_a3_solution :=
  by
  rw [putnam_1996_a3_solution]
  constructor
  · intro h
    let choices : Fin 20 → Set (Fin 6) := fun s => ↑(putnam_1996_a3_choices s)
    obtain ⟨students, courses, hstudents, hcourses, hsame⟩ := h choices
    rcases hsame with hchosen | hnot_chosen
    · have hsubset :
          students ⊆ Finset.univ.filter (fun s : Fin 20 => courses ⊆ putnam_1996_a3_choices s) := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ s, ?_⟩
        intro c hc
        have hcall : c ∈ ⋂ s ∈ students, choices s := hchosen (by simpa using hc)
        have hcs : c ∈ choices s := by
          simpa using (Set.mem_iInter.mp (Set.mem_iInter.mp hcall s) hs)
        simpa [choices] using hcs
      have hle : students.card ≤ 4 := by
        calc
          students.card ≤
              (Finset.univ.filter (fun s : Fin 20 => courses ⊆ putnam_1996_a3_choices s)).card :=
            Finset.card_le_card hsubset
          _ = 4 := putnam_1996_a3_choices_containing_card courses hcourses
      omega
    · have hsubset :
          students ⊆ Finset.univ.filter
            (fun s : Fin 20 => ∀ c, c ∈ courses → c ∉ putnam_1996_a3_choices s) := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ s, ?_⟩
        intro c hc hcin
        have hcall : c ∈ ⋂ s ∈ students, (choices s)ᶜ := hnot_chosen (by simpa using hc)
        have hcs : c ∈ (choices s)ᶜ := by
          simpa using (Set.mem_iInter.mp (Set.mem_iInter.mp hcall s) hs)
        exact hcs (by simpa [choices] using hcin)
      have hle : students.card ≤ 4 := by
        calc
          students.card ≤
              (Finset.univ.filter
                (fun s : Fin 20 => ∀ c, c ∈ courses → c ∉ putnam_1996_a3_choices s)).card :=
            Finset.card_le_card hsubset
          _ = 4 := putnam_1996_a3_choices_avoiding_card courses hcourses
      omega
  · intro hfalse
    exact hfalse.elim
