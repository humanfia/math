import Mathlib

-- False
/--
Suppose that each of 20 students has made a choice of anywhere from 0 to 6 courses from a total of 6 courses offered. Prove or disprove: there are 5 students and 2 courses such that all 5 have chosen both courses or all 5 have chosen neither course.
-/
theorem putnam_1996_a3 :
    (∀ choices : Fin 20 → Set (Fin 6),
      ∃ (students : Finset (Fin 20)) (courses : Finset (Fin 6)),
        students.card = 5 ∧
        courses.card = 2 ∧
        (↑courses ⊆ ⋂ s ∈ students, choices s ∨ ↑courses ⊆ ⋂ s ∈ students, (choices s)ᶜ))
    ↔ ((False) : Prop ) := by
  constructor
  · intro h
    let choiceFinset : Fin 20 → Finset (Fin 6) := fun s =>
      match s.1 with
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
    let choices : Fin 20 → Set (Fin 6) := fun s => (choiceFinset s : Set (Fin 6))
    have hBothBound : ∀ courses : Finset (Fin 6), courses.card = 2 →
        (Finset.univ.filter (fun s : Fin 20 => courses ⊆ choiceFinset s)).card ≤ 4 := by
      decide
    have hNeitherBound : ∀ courses : Finset (Fin 6), courses.card = 2 →
        (Finset.univ.filter (fun s : Fin 20 => Disjoint courses (choiceFinset s))).card ≤ 4 := by
      decide
    rcases h choices with ⟨students, courses, hstudents, hcourses, hcase⟩
    rcases hcase with hboth | hneither
    · have hsub : students ⊆ Finset.univ.filter (fun s : Fin 20 => courses ⊆ choiceFinset s) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro c hc
        have hcset : c ∈ (courses : Set (Fin 6)) := by simpa using hc
        have hmem : c ∈ choices s := by
          exact Set.mem_iInter₂.mp (hboth hcset) s hs
        simpa [choices] using hmem
      have hle : students.card ≤ (Finset.univ.filter (fun s : Fin 20 => courses ⊆ choiceFinset s)).card :=
        Finset.card_le_card hsub
      have hle4 : students.card ≤ 4 := hle.trans (hBothBound courses hcourses)
      omega
    · have hsub : students ⊆ Finset.univ.filter (fun s : Fin 20 => Disjoint courses (choiceFinset s)) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.disjoint_left]
        intro c hc hcin
        have hcset : c ∈ (courses : Set (Fin 6)) := by simpa using hc
        have hnot : c ∉ choices s := by
          have : c ∈ (choices s)ᶜ := by
            exact Set.mem_iInter₂.mp (hneither hcset) s hs
          simpa using this
        exact hnot (by simpa [choices] using hcin)
      have hle : students.card ≤ (Finset.univ.filter (fun s : Fin 20 => Disjoint courses (choiceFinset s))).card :=
        Finset.card_le_card hsub
      have hle4 : students.card ≤ 4 := hle.trans (hNeitherBound courses hcourses)
      omega
  · intro hfalse
    exact False.elim hfalse
