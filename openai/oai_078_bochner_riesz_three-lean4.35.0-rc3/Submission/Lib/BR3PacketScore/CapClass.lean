/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib

/-!
# Greedy cap classes (Lemma 9.4 of the paper, finite core)

A finite population of atoms and a finite menu of caps with weights `w`.
The greedy procedure repeatedly takes a cap maximizing
`log #(remaining ∩ cap) / ℓ + w(cap)`, assigns its whole remaining contents to
it and removes them.  We record the outcome without the procedure:

* `E x` is the cap assigned to the atom `x`, and `M x` the maximum at the step
  where `x` was removed; the fiber of `E x` is exactly the removed set, so
  `M x = log #fiber / ℓ + w (E x)`;
* every sublevel set `{M ≤ θ}` is the population present at some step, so every
  menu cap meets it in at most `ℓ`-normalized count `θ - w`.

Grouping the removals by an interval `(g - ξ, g]` of the maximum then gives the
two properties of Lemma 9.4: the cap-count bound `log #(class ∩ F)/ℓ + w F ≤ g`
for every menu cap `F`, and the assigned-fiber lower bound
`log #fiber/ℓ > g - ξ - w (E x)`, the fiber lying inside the class.
-/

namespace Submission.Lib.BR3PacketScore

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The normalized greedy score of a cap on a population. -/
noncomputable def capScore (ℓ : ℝ) (w : ι → ℝ) (cap : ι → Finset α) (X : Finset α)
    (F : ι) : ℝ :=
  Real.log ((X ∩ cap F).card : ℝ) / ℓ + w F

omit [DecidableEq α] in
/-- The normalized log-count is monotone along inclusions of nonempty sets. -/
theorem log_card_div_le {S T : Finset α} (hS : S.Nonempty) (hST : S ⊆ T) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : Real.log (S.card : ℝ) / ℓ ≤ Real.log (T.card : ℝ) / ℓ := by
  apply div_le_div_of_nonneg_right _ hℓ.le
  apply Real.log_le_log
  · exact_mod_cast hS.card_pos
  · exact_mod_cast Finset.card_le_card hST

/-- **Greedy cap assignment.** Every finite population covered by a finite cap
menu has an assignment `E` to menu caps and a value `M` such that each fiber of
`E` realizes `M`, and every sublevel set of `M` obeys the cap-count bound. -/
theorem greedy_cap_assignment [Nonempty ι] {ℓ : ℝ} (hℓ : 0 < ℓ) (menu : Finset ι)
    (cap : ι → Finset α) (w : ι → ℝ) :
    ∀ X : Finset α, (∀ x ∈ X, ∃ F ∈ menu, x ∈ cap F) →
    ∃ (E : α → ι) (M : α → ℝ),
      (∀ x ∈ X, E x ∈ menu ∧ x ∈ cap (E x)) ∧
      (∀ x ∈ X, M x =
        Real.log ((X.filter (fun y => E y = E x)).card : ℝ) / ℓ + w (E x)) ∧
      (∀ θ : ℝ, ∀ F ∈ menu, ((X.filter (fun y => M y ≤ θ)) ∩ cap F).Nonempty →
        Real.log (((X.filter (fun y => M y ≤ θ)) ∩ cap F).card : ℝ) / ℓ + w F ≤ θ) := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
  intro hcover
  rcases X.eq_empty_or_nonempty with hX | hX
  · subst hX
    refine ⟨fun _ => Classical.arbitrary ι, fun _ => 0, by simp, by simp, ?_⟩
    intro θ F _ hne
    simp at hne
  -- the caps meeting the population
  set T := menu.filter (fun F => (X ∩ cap F).Nonempty) with hTdef
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨F, hF, hxF⟩ := hcover x hx
    exact ⟨F, Finset.mem_filter.mpr ⟨hF, x, Finset.mem_inter.mpr ⟨hx, hxF⟩⟩⟩
  obtain ⟨F₀, hF₀T, hF₀max⟩ := Finset.exists_max_image T (capScore ℓ w cap X) hT
  have hF₀menu : F₀ ∈ menu := (Finset.mem_filter.mp hF₀T).1
  have hF₀ne : (X ∩ cap F₀).Nonempty := (Finset.mem_filter.mp hF₀T).2
  set X' := X \ cap F₀ with hX'def
  have hX'sub : X' ⊂ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    obtain ⟨y, hy⟩ := hF₀ne
    have hyX' : y ∈ X' := heq ▸ (Finset.mem_inter.mp hy).1
    exact (Finset.mem_sdiff.mp hyX').2 (Finset.mem_inter.mp hy).2
  have hcover' : ∀ x ∈ X', ∃ F ∈ menu, x ∈ cap F := fun x hx =>
    hcover x (Finset.mem_sdiff.mp hx).1
  obtain ⟨E', M', ha', hb', hc'⟩ := ih X' hX'sub hcover'
  -- the new assignment
  let E : α → ι := fun y => if y ∈ cap F₀ then F₀ else E' y
  let M : α → ℝ := fun y => if y ∈ cap F₀ then capScore ℓ w cap X F₀ else M' y
  have hmemX' : ∀ y, y ∈ X → y ∉ cap F₀ → y ∈ X' := fun y hy hn =>
    Finset.mem_sdiff.mpr ⟨hy, hn⟩
  -- an atom of the remaining population is never assigned to `F₀`
  have hE'ne : ∀ y ∈ X', E' y ≠ F₀ := by
    intro y hy heq
    have := (ha' y hy).2
    rw [heq] at this
    exact (Finset.mem_sdiff.mp hy).2 this
  -- the remaining values are at most the current maximum
  have hM'le : ∀ y ∈ X', M' y ≤ capScore ℓ w cap X F₀ := by
    intro y hy
    rw [hb' y hy]
    have hfib : X'.filter (fun z => E' z = E' y) ⊆ X ∩ cap (E' y) := by
      intro z hz
      obtain ⟨hzX', hzE⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hzX').1, ?_⟩
      rw [← hzE]
      exact (ha' z hzX').2
    have hfibne : (X'.filter (fun z => E' z = E' y)).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    have hyT : E' y ∈ T := by
      refine Finset.mem_filter.mpr ⟨(ha' y hy).1, y, ?_⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, (ha' y hy).2⟩
    calc
      _ ≤ Real.log ((X ∩ cap (E' y)).card : ℝ) / ℓ + w (E' y) := by
        linarith [log_card_div_le hfibne hfib hℓ]
      _ = capScore ℓ w cap X (E' y) := rfl
      _ ≤ capScore ℓ w cap X F₀ := hF₀max _ hyT
  refine ⟨E, M, ?_, ?_, ?_⟩
  · -- assignments are compatible menu caps
    intro x hx
    by_cases hxF : x ∈ cap F₀
    · have hEx : E x = F₀ := by simp [E, hxF]
      rw [hEx]
      exact ⟨hF₀menu, hxF⟩
    · have hEx : E x = E' x := by simp [E, hxF]
      rw [hEx]
      exact ha' x (hmemX' x hx hxF)
  · -- every fiber realizes its value
    intro x hx
    by_cases hxF : x ∈ cap F₀
    · have hfib : X.filter (fun y => E y = E x) = X ∩ cap F₀ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_inter, E, if_pos hxF]
        constructor
        · rintro ⟨hyX, hyE⟩
          refine ⟨hyX, ?_⟩
          by_contra hyF
          rw [if_neg hyF] at hyE
          exact hE'ne y (hmemX' y hyX hyF) hyE
        · rintro ⟨hyX, hyF⟩
          exact ⟨hyX, by rw [if_pos hyF]⟩
      have hMx : M x = capScore ℓ w cap X F₀ := by simp [M, hxF]
      have hEx : E x = F₀ := by simp [E, hxF]
      rw [hMx, hfib, hEx]
      rfl
    · have hxX' := hmemX' x hx hxF
      have hfib : X.filter (fun y => E y = E x) = X'.filter (fun y => E' y = E' x) := by
        ext y
        simp only [Finset.mem_filter, E, if_neg hxF]
        constructor
        · rintro ⟨hyX, hyE⟩
          by_cases hyF : y ∈ cap F₀
          · rw [if_pos hyF] at hyE
            exact absurd hyE.symm (hE'ne x hxX')
          · rw [if_neg hyF] at hyE
            exact ⟨hmemX' y hyX hyF, hyE⟩
        · rintro ⟨hyX', hyE⟩
          have hyF : y ∉ cap F₀ := (Finset.mem_sdiff.mp hyX').2
          exact ⟨(Finset.mem_sdiff.mp hyX').1, by rw [if_neg hyF]; exact hyE⟩
      have hMx : M x = M' x := by simp [M, hxF]
      have hEx : E x = E' x := by simp [E, hxF]
      rw [hMx, hfib, hEx]
      exact hb' x hxX'
  · -- sublevel sets obey the cap-count bound
    intro θ F hF hne
    by_cases hθ : capScore ℓ w cap X F₀ ≤ θ
    · -- the whole population is below the level
      have hall : X.filter (fun y => M y ≤ θ) = X := by
        apply Finset.filter_true_of_mem
        intro y hy
        by_cases hyF : y ∈ cap F₀
        · simp only [M, if_pos hyF]
          exact hθ
        · simp only [M, if_neg hyF]
          exact (hM'le y (hmemX' y hy hyF)).trans hθ
      rw [hall] at hne ⊢
      have hFT : F ∈ T := Finset.mem_filter.mpr ⟨hF, hne⟩
      exact (hF₀max F hFT).trans hθ
    · -- the level set lies in the remaining population
      rw [not_le] at hθ
      have hsub : X.filter (fun y => M y ≤ θ) = X'.filter (fun y => M' y ≤ θ) := by
        ext y
        simp only [Finset.mem_filter, M]
        constructor
        · rintro ⟨hyX, hyM⟩
          by_cases hyF : y ∈ cap F₀
          · rw [if_pos hyF] at hyM
            exact absurd hyM (not_le.mpr hθ)
          · rw [if_neg hyF] at hyM
            exact ⟨hmemX' y hyX hyF, hyM⟩
        · rintro ⟨hyX', hyM⟩
          have hyF : y ∉ cap F₀ := (Finset.mem_sdiff.mp hyX').2
          exact ⟨(Finset.mem_sdiff.mp hyX').1, by rw [if_neg hyF]; exact hyM⟩
      rw [hsub] at hne ⊢
      exact hc' θ F hF hne

/-- **Greedy cap classes (Lemma 9.4).** Group the greedy removals by the
interval `(g - ξ, g]` of their maximum.  Every menu cap meets the class in
normalized count at most `g - w`, and the fiber of every atom of the class is
contained in the class and has normalized count more than `g - ξ - w`. -/
theorem greedy_cap_classes [Nonempty ι] {ℓ : ℝ} (hℓ : 0 < ℓ) (menu : Finset ι)
    (cap : ι → Finset α) (w : ι → ℝ) (X : Finset α)
    (hcover : ∀ x ∈ X, ∃ F ∈ menu, x ∈ cap F) :
    ∃ (E : α → ι) (M : α → ℝ),
      (∀ x ∈ X, E x ∈ menu ∧ x ∈ cap (E x)) ∧
      ∀ g ξ : ℝ,
        (∀ F ∈ menu,
          ((X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F).Nonempty →
          Real.log (((X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F).card : ℝ) / ℓ
            + w F ≤ g) ∧
        (∀ x ∈ X.filter (fun y => g - ξ < M y ∧ M y ≤ g),
          X.filter (fun y => E y = E x) ⊆ X.filter (fun y => g - ξ < M y ∧ M y ≤ g) ∧
          g - ξ - w (E x) < Real.log ((X.filter (fun y => E y = E x)).card : ℝ) / ℓ) := by
  obtain ⟨E, M, ha, hb, hc⟩ := greedy_cap_assignment hℓ menu cap w X hcover
  refine ⟨E, M, ha, fun g ξ => ⟨?_, ?_⟩⟩
  · intro F hF hne
    have hsub : (X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F ⊆
        (X.filter (fun y => M y ≤ g)) ∩ cap F := by
      intro y hy
      simp only [Finset.mem_inter, Finset.mem_filter] at hy ⊢
      exact ⟨⟨hy.1.1, hy.1.2.2⟩, hy.2⟩
    have hne' : ((X.filter (fun y => M y ≤ g)) ∩ cap F).Nonempty := hne.mono hsub
    calc
      _ ≤ Real.log (((X.filter (fun y => M y ≤ g)) ∩ cap F).card : ℝ) / ℓ + w F := by
        linarith [log_card_div_le hne hsub hℓ]
      _ ≤ g := hc g F hF hne'
  · intro x hx
    obtain ⟨hxX, hxlo, hxhi⟩ := by simpa only [Finset.mem_filter] using hx
    -- all atoms of a fiber share the value `M`
    have hfibM : ∀ y ∈ X.filter (fun y => E y = E x), M y = M x := by
      intro y hy
      obtain ⟨hyX, hyE⟩ := Finset.mem_filter.mp hy
      rw [hb y hyX, hb x hxX, hyE]
    refine ⟨?_, ?_⟩
    · intro y hy
      have hyX := (Finset.mem_filter.mp hy).1
      rw [Finset.mem_filter, hfibM y hy]
      exact ⟨hyX, hxlo, hxhi⟩
    · have := hb x hxX
      linarith

end Submission.Lib.BR3PacketScore
