import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.two_row_matching`

Two lists of positive reals with equal sums admit a common refinement into
blocks of positive entries, one block per entry, whose flattened lists are
permutations of each other and have at most `a.length + b.length - 1` entries.

The proof is by induction on `a.length + b.length`: compare the first entries
of the two lists.  If they are equal, both become a one-element block and the
tails are matched recursively.  If `a₁ < b₁`, the entry `a₁` becomes its own
block in `A` and the first block of `B` is the split `[a₁, b₁ - a₁]`; the
residual `b₁ - a₁` is prepended to the first block of the recursive matching
of `a'` against `(b₁ - a₁) :: b'`.  The case `b₁ < a₁` is symmetric.
-/

namespace Submission.Obl.two_row_matching

private lemma pos_of_cons {a : ℝ} {A : List (List ℝ)} (ha : 0 < a)
    (hA : ∀ bl ∈ A, ∀ x ∈ bl, 0 < x) :
    ∀ bl ∈ [a] :: A, ∀ x ∈ bl, 0 < x := by
  intro bl hbl x hx
  rcases List.mem_cons.mp hbl with hbl | hbl
  · rw [hbl] at hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact ha
  · exact hA bl hbl x hx

private lemma pos_of_cons_head {a : ℝ} {b0 : List ℝ} {B : List (List ℝ)} (ha : 0 < a)
    (hB : ∀ bl ∈ b0 :: B, ∀ x ∈ bl, 0 < x) :
    ∀ bl ∈ (a :: b0) :: B, ∀ x ∈ bl, 0 < x := by
  intro bl hbl x hx
  rcases List.mem_cons.mp hbl with hbl | hbl
  · rw [hbl] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]
      exact ha
    · exact hB b0 (by simp) x hx
  · exact hB bl (List.mem_cons.mpr (Or.inr hbl)) x hx

private lemma two_row_matching_aux :
    ∀ n : ℕ, ∀ (a b : List ℝ), a.length + b.length ≤ n →
      (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) → a.sum = b.sum →
      ∃ (A B : List (List ℝ)), A.map List.sum = a ∧ B.map List.sum = b ∧
        A.flatten.length ≤ a.length + b.length - 1 ∧ List.Perm A.flatten B.flatten ∧
        (∀ bl ∈ A, ∀ x ∈ bl, 0 < x) ∧ (∀ bl ∈ B, ∀ x ∈ bl, 0 < x) := by
  intro n
  induction n with
  | zero =>
      intro a b hle ha hb hsum
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [ha0, hb0]
      exact ⟨[], [], rfl, rfl, by simp, List.Perm.nil, by simp, by simp⟩
  | succ n ih =>
      intro a b hle ha hb hsum
      rcases a with _ | ⟨a₁, a'⟩
      · rcases b with _ | ⟨b₁, b'⟩
        · exact ⟨[], [], rfl, rfl, by simp, List.Perm.nil, by simp, by simp⟩
        · exfalso
          have hp : 0 < b₁ + b'.sum := by
            have h := List.sum_pos (b₁ :: b') hb (by simp)
            simpa using h
          simp only [List.sum_nil, List.sum_cons] at hsum
          linarith
      · rcases b with _ | ⟨b₁, b'⟩
        · exfalso
          have hp : 0 < a₁ + a'.sum := by
            have h := List.sum_pos (a₁ :: a') ha (by simp)
            simpa using h
          simp only [List.sum_nil, List.sum_cons] at hsum
          linarith
        · rcases lt_trichotomy a₁ b₁ with hlt | heq | hgt
          · have hbpos : 0 < b₁ - a₁ := sub_pos.mpr hlt
            have hsum' : a'.sum = (b₁ - a₁) + b'.sum := by
              simp only [List.sum_cons] at hsum
              linarith
            have hle' : a'.length + ((b₁ - a₁) :: b').length ≤ n := by
              simp only [List.length_cons] at hle ⊢
              omega
            obtain ⟨A', B', hA', hB', hlen', hperm', hposA', hposB'⟩ :=
              ih a' ((b₁ - a₁) :: b') hle' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
                (fun x hx => by
                  rcases List.mem_cons.mp hx with hx | hx
                  · rw [hx]; exact hbpos
                  · exact hb x (List.mem_cons.mpr (Or.inr hx))) hsum'
            rcases B' with _ | ⟨b0, B''⟩
            · simp at hB'
            · simp at hB'
              obtain ⟨hb0, hB''⟩ := hB'
              refine ⟨[a₁] :: A', (a₁ :: b0) :: B'', ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp [hA']
              · have hbb : (a₁ :: b0).sum = b₁ := by
                  simp only [List.sum_cons]; linarith
                simp only [List.map_cons, hbb, hB'']
              · have hfl : ([a₁] :: A').flatten.length = A'.flatten.length + 1 := by simp
                have hrhs : (a₁ :: a').length + (b₁ :: b').length - 1 = a'.length + b'.length + 1 := by
                  simp only [List.length_cons]; omega
                have hbnd : A'.flatten.length ≤ a'.length + b'.length := by
                  simp only [List.length_cons] at hlen'; omega
                omega
              · simpa using List.Perm.cons a₁ hperm'
              · exact pos_of_cons (ha a₁ (by simp)) hposA'
              · exact pos_of_cons_head (ha a₁ (by simp)) hposB'
          · have hb1pos : 0 < b₁ := hb b₁ (by simp)
            have hsum' : a'.sum = b'.sum := by
              simp only [List.sum_cons] at hsum
              linarith
            have hle' : a'.length + b'.length ≤ n := by
              simp only [List.length_cons] at hle
              omega
            obtain ⟨A', B', hA', hB', hlen', hperm', hposA', hposB'⟩ :=
              ih a' b' hle' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
                (fun x hx => hb x (List.mem_cons.mpr (Or.inr hx))) hsum'
            refine ⟨[a₁] :: A', [b₁] :: B', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [hA']
            · simp [hB']
            · have hfl : ([a₁] :: A').flatten.length = A'.flatten.length + 1 := by simp
              have hrhs : (a₁ :: a').length + (b₁ :: b').length - 1 = a'.length + b'.length + 1 := by
                simp only [List.length_cons]; omega
              have hbnd : A'.flatten.length ≤ a'.length + b'.length := by omega
              omega
            · have hp : List.Perm (a₁ :: A'.flatten) (b₁ :: B'.flatten) := by
                rw [heq]
                exact List.Perm.cons b₁ hperm'
              simpa using hp
            · exact pos_of_cons (ha a₁ (by simp)) hposA'
            · exact pos_of_cons hb1pos hposB'
          · have hapos : 0 < a₁ - b₁ := sub_pos.mpr hgt
            have hsum' : (a₁ - b₁) + a'.sum = b'.sum := by
              simp only [List.sum_cons] at hsum
              linarith
            have hle' : ((a₁ - b₁) :: a').length + b'.length ≤ n := by
              simp only [List.length_cons] at hle ⊢
              omega
            obtain ⟨A', B', hA', hB', hlen', hperm', hposA', hposB'⟩ :=
              ih ((a₁ - b₁) :: a') b' hle'
                (fun x hx => by
                  rcases List.mem_cons.mp hx with hx | hx
                  · rw [hx]; exact hapos
                  · exact ha x (List.mem_cons.mpr (Or.inr hx)))
                (fun x hx => hb x (List.mem_cons.mpr (Or.inr hx))) hsum'
            rcases A' with _ | ⟨a0, A''⟩
            · simp at hA'
            · simp at hA'
              obtain ⟨ha0, hA''⟩ := hA'
              refine ⟨(b₁ :: a0) :: A'', [b₁] :: B', ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have haa : (b₁ :: a0).sum = a₁ := by
                  simp only [List.sum_cons]; linarith
                simp only [List.map_cons, haa, hA'']
              · simp [hB']
              · have hfl : ((b₁ :: a0) :: A'').flatten.length = (a0 :: A'').flatten.length + 1 := by
                  simp
                have hrhs : (a₁ :: a').length + (b₁ :: b').length - 1 = a'.length + b'.length + 1 := by
                  simp only [List.length_cons]; omega
                have hbnd : (a0 :: A'').flatten.length ≤ a'.length + b'.length := by
                  simp only [List.length_cons] at hlen'; omega
                omega
              · simpa using List.Perm.cons b₁ hperm'
              · exact pos_of_cons_head (hb b₁ (by simp)) hposA'
              · exact pos_of_cons (hb b₁ (by simp)) hposB'

end Submission.Obl.two_row_matching

theorem Submission.two_row_matching : ∀ (a b : List ℝ), (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) → a.sum = b.sum → ∃ (A B : List (List ℝ)), A.map List.sum = a ∧ B.map List.sum = b ∧ A.flatten.length ≤ a.length + b.length - 1 ∧ List.Perm A.flatten B.flatten ∧ (∀ bl ∈ A, ∀ x ∈ bl, 0 < x) ∧ (∀ bl ∈ B, ∀ x ∈ bl, 0 < x) := by
  intro a b ha hb hsum
  exact Submission.Obl.two_row_matching.two_row_matching_aux (a.length + b.length) a b le_rfl ha hb hsum
