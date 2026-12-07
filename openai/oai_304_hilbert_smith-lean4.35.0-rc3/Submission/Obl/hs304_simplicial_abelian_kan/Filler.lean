import Mathlib

open CategoryTheory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_simplicial_abelian_kan

universe u

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- The common faces of the specified faces of a horn agree. -/
def Compatible {n : ℕ} (i : Fin (n + 3))
    (f : Fin (n + 3) → A _⦋n + 1⦌) : Prop :=
  ∀ (j k : Fin (n + 3)) (_hj : j ≠ i) (_hk : k ≠ i) (hjk : j < k),
    A.δ (k.pred (Fin.ne_zero_of_lt hjk)) (f j) =
      A.δ (j.castPred (Fin.ne_last_of_lt hjk)) (f k)

variable {A}

/-- The error in a face has zero lower faces wherever a filler is already correct. -/
lemma error_lower {n : ℕ} {i : Fin (n + 3)}
    {f : Fin (n + 3) → A _⦋n + 1⦌} (hf : Compatible A i f)
    (x : A _⦋n + 2⦌) (r : Fin (n + 3)) (hr : r ≠ i)
    (j : Fin (n + 2)) (hj : j.castSucc ≠ i) (hjr : j.castSucc < r)
    (hx : A.δ j.castSucc x = f j.castSucc) :
    A.δ j (f r - A.δ r x) = 0 := by
  rw [map_sub, sub_eq_zero]
  have hδ : A.δ j (A.δ r x) =
      A.δ (r.pred (Fin.ne_zero_of_lt hjr)) (A.δ j.castSucc x) :=
    congrArg (fun g => g x) (A.δ_comp_δ' hjr)
  rw [hδ, hx]
  simpa only [Fin.castPred_castSucc] using (hf j.castSucc r hj hr hjr).symm

/-- The analogous error vanishes on a higher face that has already been fixed. -/
lemma error_upper {n : ℕ} {i : Fin (n + 3)}
    {f : Fin (n + 3) → A _⦋n + 1⦌} (hf : Compatible A i f)
    (x : A _⦋n + 2⦌) (r : Fin (n + 3)) (hr : r ≠ i)
    (j : Fin (n + 2)) (hj : j.succ ≠ i) (hrj : r < j.succ)
    (hx : A.δ j.succ x = f j.succ) :
    A.δ j (f r - A.δ r x) = 0 := by
  rw [map_sub, sub_eq_zero]
  have hle : r ≤ j.castSucc := by
    change r.val ≤ j.val
    have : r.val < j.val + 1 := hrj
    omega
  have hδ : A.δ (r.castPred (Fin.ne_last_of_lt hrj)) (A.δ j.succ x) =
      A.δ j (A.δ r x) :=
    congrArg (fun g => g x) (A.δ_comp_δ'' hle)
  rw [← hδ, hx]
  simpa only [Fin.pred_succ] using hf r j.succ hr hj hrj

/-- A degeneracy preserves vanishing of strictly lower faces. -/
lemma degeneracy_lower {n : ℕ} (s j : Fin (n + 2)) (hjs : j < s)
    (e : A _⦋n + 1⦌) (he : A.δ j e = 0) :
    A.δ j.castSucc (A.σ s e) = 0 := by
  obtain ⟨s, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjs)
  have hle : j ≤ s.castSucc := by
    change j.val ≤ s.val
    have : j.val < s.val + 1 := hjs
    omega
  have hδ := congrArg (fun g => g e) (A.δ_comp_σ_of_le hle)
  change A.δ j.castSucc (A.σ s.succ e) = A.σ s (A.δ j e) at hδ
  simpa only [he, map_zero] using hδ

/-- A degeneracy preserves vanishing of faces strictly above its two sections. -/
lemma degeneracy_upper {n : ℕ} (s j : Fin (n + 2)) (hsj : s < j)
    (e : A _⦋n + 1⦌) (he : A.δ j e = 0) :
    A.δ j.succ (A.σ s e) = 0 := by
  have hlt : s.succ < j.succ := by
    change s.val + 1 < j.val + 1
    exact Nat.add_lt_add_right hsj 1
  have hδ := congrArg (fun g => g e) (A.δ_comp_σ_of_gt' hlt)
  simpa only [AddCommGrpCat.comp_apply, Fin.pred_succ, he, map_zero] using hδ

/-- Correct the faces below the missing face, in increasing order. -/
lemma fill_lower {n : ℕ} {i : Fin (n + 3)}
    {f : Fin (n + 3) → A _⦋n + 1⦌} (hf : Compatible A i f) :
    ∀ (m : ℕ), m ≤ i.val →
      ∃ x : A _⦋n + 2⦌, ∀ j : Fin (n + 3), j.val < m → A.δ j x = f j := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, fun j hj => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, hx⟩ := ih (by omega)
    let s : Fin (n + 2) := ⟨m, by have hi := i.isLt; omega⟩
    let r : Fin (n + 3) := s.castSucc
    have hri : r < i := by change m < i.val; omega
    let e := f r - A.δ r x
    refine ⟨x + A.σ s e, ?_⟩
    intro j hj
    by_cases hjm : j.val = m
    · have hjr : j = r := Fin.ext hjm
      subst j
      have hσ : A.δ r (A.σ s e) = e :=
        congrArg (fun g => g e) (A.δ_comp_σ_self (i := s))
      rw [map_add, hσ]
      dsimp [e]
      abel
    · have hjm' : j.val < m := by omega
      have hjr : j < r := hjm'
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjr)
      have hjs : j < s := hjm'
      have hji : j.castSucc ≠ i := ne_of_lt (lt_trans hjr hri)
      have he : A.δ j e = 0 :=
        error_lower hf x r (ne_of_lt hri) j hji hjr (hx j.castSucc hjm')
      rw [map_add, degeneracy_lower s j hjs e he, add_zero, hx j.castSucc hjm']

/-- Correct the upper faces in decreasing order, retaining all lower faces. -/
lemma fill_upper {n : ℕ} {i : Fin (n + 3)}
    {f : Fin (n + 3) → A _⦋n + 1⦌} (hf : Compatible A i f)
    (x : A _⦋n + 2⦌) (hx : ∀ j : Fin (n + 3), j < i → A.δ j x = f j) :
    ∀ (m : ℕ), m ≤ n + 2 - i.val →
      ∃ y : A _⦋n + 2⦌,
        (∀ j : Fin (n + 3), j < i → A.δ j y = f j) ∧
        (∀ j : Fin (n + 3), n + 2 - m < j.val → A.δ j y = f j) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨x, hx, ?_⟩
    intro j hj
    have := j.isLt
    omega
  | succ m ih =>
    intro hm
    obtain ⟨y, hyl, hyu⟩ := ih (by omega)
    have hmN : m < n + 2 := by omega
    let s : Fin (n + 2) := ⟨n + 1 - m, by omega⟩
    let r : Fin (n + 3) := s.succ
    have hrval : r.val = n + 2 - m := by dsimp [r, s]; omega
    have hir : i < r := by
      change i.val < r.val
      rw [hrval]
      omega
    let e := f r - A.δ r y
    refine ⟨y + A.σ s e, ?_, ?_⟩
    · intro j hji
      have hjr : j < r := lt_trans hji hir
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjr)
      have hjs : j < s := by
        change j.val < n + 1 - m
        have hji' : j.val < i.val := hji
        have hir' : i.val < r.val := hir
        rw [hrval] at hir'
        omega
      have he : A.δ j e = 0 :=
        error_lower hf y r (ne_of_gt hir) j (ne_of_lt hji) hjr (hyl j.castSucc hji)
      rw [map_add, degeneracy_lower s j hjs e he, add_zero, hyl j.castSucc hji]
    · intro j hj
      by_cases hjr : j = r
      · subst j
        have hσ : A.δ r (A.σ s e) = e :=
          congrArg (fun g => g e) (A.δ_comp_σ_succ (i := s))
        rw [map_add, hσ]
        dsimp [e]
        abel
      · have hrj : r < j := by
          have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
          change r.val < j.val
          omega
        have hjold : n + 2 - m < j.val := by rw [← hrval]; exact hrj
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hrj)
        have hsj : s < j := by
          change n + 1 - m < j.val
          have hrj' : r.val < j.val + 1 := hrj
          rw [hrval] at hrj'
          omega
        have he : A.δ j e = 0 :=
          error_upper hf y r (ne_of_gt hir) j (ne_of_gt (lt_trans hir hrj)) hrj
            (hyu j.succ hjold)
        rw [map_add, degeneracy_upper s j hsj e he, add_zero, hyu j.succ hjold]

/-- Every compatible family of faces other than one has a filler. -/
theorem exists_filler {n : ℕ} {i : Fin (n + 3)}
    {f : Fin (n + 3) → A _⦋n + 1⦌} (hf : Compatible A i f) :
    ∃ x : A _⦋n + 2⦌, ∀ j : Fin (n + 3), j ≠ i → A.δ j x = f j := by
  obtain ⟨x, hx⟩ := fill_lower hf i.val (le_refl _)
  obtain ⟨y, hyl, hyu⟩ :=
    fill_upper hf x (fun j hj => hx j hj) (n + 2 - i.val) (le_refl _)
  refine ⟨y, fun j hj => ?_⟩
  rcases lt_or_gt_of_ne hj with hji | hij
  · exact hyl j hji
  · apply hyu j
    have hi := i.isLt
    change i.val < j.val at hij
    omega

/-- A one-dimensional horn is filled by the degenerate edge of its vertex. -/
theorem exists_filler_zero (i : Fin 2) (f : Fin 2 → A _⦋0⦌) :
    ∃ x : A _⦋1⦌, ∀ j : Fin 2, j ≠ i → A.δ j x = f j := by
  fin_cases i
  · refine ⟨A.σ 0 (f 1), ?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact congrArg (fun g => g (f 1)) (A.δ_comp_σ_succ (i := (0 : Fin 1)))
  · refine ⟨A.σ 0 (f 0), ?_⟩
    intro j hj
    fin_cases j
    · exact congrArg (fun g => g (f 0)) (A.δ_comp_σ_self (i := (0 : Fin 1)))
    · exact (hj rfl).elim

end Submission.Obl.hs304_simplicial_abelian_kan
