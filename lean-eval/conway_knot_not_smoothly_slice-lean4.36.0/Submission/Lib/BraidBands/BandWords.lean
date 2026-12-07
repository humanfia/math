-- Adapted from: here:o011
import Submission.Lib.RibbonPresentation

namespace Submission.Lib.BraidBands

open Submission.Lib.RibbonPresentation Submission.Lib.BraidLee

theorem movie_source_valid {a b : Diagram} {s : ℕ} (h : Movie a b s) : a.Valid := by
  induction h with
  | refl h => exact h
  | snoc _ _ _ ih => exact ih

theorem movie_target_valid {a b : Diagram} {s : ℕ} (h : Movie a b s) : b.Valid := by
  cases h <;> assumption

theorem movie_comp {a b c : Diagram} {s t : ℕ} (h : Movie a b s) (k : Movie b c t) :
    Movie a c (s + t) := by
  induction k with
  | refl => simpa using h
  | snoc _ move valid ih => simpa only [Nat.add_assoc] using ih.snoc move valid

theorem movie_reverse {a b : Diagram} {s : ℕ} (h : Movie a b s) : Movie b a s := by
  induction h with
  | refl ha => exact .refl _ ha
  | snoc prev step valid ih =>
    have undo := (Movie.refl _ valid).snoc step.symm (movie_target_valid prev)
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm] using movie_comp undo ih

def WordValid (n : ℕ) (w : List ℤ) : Prop :=
  ∀ g ∈ w, 0 < g.natAbs ∧ g.natAbs < n

@[local simp] theorem wordValid_nil (n : ℕ) : WordValid n [] := by simp [WordValid]

@[local simp] theorem wordValid_cons {n : ℕ} {g : ℤ} {w : List ℤ} :
    WordValid n (g :: w) ↔ (0 < g.natAbs ∧ g.natAbs < n) ∧ WordValid n w := by
  simp [WordValid]

@[local simp] theorem wordValid_append {n : ℕ} {u v : List ℤ} :
    WordValid n (u ++ v) ↔ WordValid n u ∧ WordValid n v := by
  simp [WordValid, or_imp, forall_and, and_assoc, and_left_comm, and_comm]

/-- The negative letters of a braid word in reverse order. -/
def inverseWord (w : List ℤ) : List ℤ := w.reverse.map (- ·)

@[local simp] theorem inverseWord_cons (g : ℤ) (w : List ℤ) :
    inverseWord (g :: w) = inverseWord w ++ [-g] := by simp [inverseWord]

@[local simp] theorem wordValid_inverse {n : ℕ} {w : List ℤ} :
    WordValid n (inverseWord w) ↔ WordValid n w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [ih, and_comm]

/-- A band given by a signed generator transported along a braid. -/
structure Band where
  path : List ℤ
  crossing : ℤ

def Band.word (B : Band) : List ℤ := B.path ++ [B.crossing] ++ inverseWord B.path

def Band.Valid (B : Band) (n : ℕ) : Prop :=
  WordValid n B.path ∧ 0 < B.crossing.natAbs ∧ B.crossing.natAbs < n

@[local simp] theorem band_word_valid {n : ℕ} {B : Band} : WordValid n B.word ↔ B.Valid n := by
  simp [Band.word, Band.Valid, and_assoc, and_left_comm, and_comm]

/-- Insert a braid and its inverse into an arbitrary word by nested inverse
pairs. Each step is one of the zero-cost moves of the frozen presentation. -/
theorem insert_inverse_pair {n : ℕ} (hn : 0 < n) (w : List ℤ) (hw : WordValid n w)
    (u v : List ℤ) (hu : WordValid n u) (hv : WordValid n v) :
    Movie ⟨n, u ++ v⟩ ⟨n, u ++ w ++ inverseWord w ++ v⟩ 0 := by
  induction w generalizing u v with
  | nil =>
    simpa [inverseWord] using Movie.refl (⟨n, u ++ v⟩ : Diagram)
      ⟨hn, wordValid_append.mpr ⟨hu, hv⟩⟩
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := wordValid_cons.mp hw
    have h₁ := (Movie.refl (⟨n, u ++ v⟩ : Diagram) ⟨hn, wordValid_append.mpr ⟨hu, hv⟩⟩).snoc
      (Or.inr (Move.cancel n u v g)) ⟨hn, by
        change WordValid n (u ++ [g, -g] ++ v)
        simpa [hg] using And.intro hu hv⟩
    have h₂ := ih hw (u ++ [g]) (-g :: v)
      (by simpa using And.intro hu hg) (by simpa using And.intro hg hv)
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      inverseWord_cons] at h₁ h₂ ⊢
    exact movie_comp h₁ h₂

/-- Insert a transported band at any word position, at total cost one. -/
theorem insert_band {n : ℕ} (hn : 0 < n) (B : Band) (hB : B.Valid n)
    (u v : List ℤ) (hu : WordValid n u) (hv : WordValid n v) :
    Movie ⟨n, u ++ v⟩ ⟨n, u ++ B.word ++ v⟩ 1 := by
  have h := insert_inverse_pair hn B.path hB.1 u v hu hv
  have step := Move.band n (u ++ B.path) (inverseWord B.path ++ v) B.crossing
  have hvalid : (⟨n, u ++ B.word ++ v⟩ : Diagram).Valid :=
    ⟨hn, wordValid_append.mpr ⟨wordValid_append.mpr ⟨hu, band_word_valid.mpr hB⟩, hv⟩⟩
  simp only [Band.word, List.append_assoc, List.singleton_append] at step h hvalid ⊢
  exact h.snoc (Or.inl step) hvalid

/-- Insert the missing bands of a sublist, leaving all common factors in their
original order. The cost is the exact number of omitted factors. -/
theorem insert_sublist {n : ℕ} (hn : 0 < n) {S L : List Band} (sub : S.Sublist L)
    (hL : ∀ B ∈ L, B.Valid n) (u : List ℤ) (hu : WordValid n u) :
    Movie ⟨n, u ++ S.flatMap Band.word⟩ ⟨n, u ++ L.flatMap Band.word⟩
      (L.length - S.length) := by
  induction sub generalizing u with
  | slnil => simpa using Movie.refl (⟨n, u⟩ : Diagram) ⟨hn, hu⟩
  | @cons S L B sub ih =>
    have hB := hL B List.mem_cons_self
    have hL' := fun C hC => hL C (List.mem_cons_of_mem B hC)
    have hwords : WordValid n (S.flatMap Band.word) := by
      intro g hg
      obtain ⟨C, hC, hg⟩ := List.mem_flatMap.mp hg
      exact (band_word_valid.mpr (hL' C (sub.subset hC))) g hg
    have step := insert_band hn B hB u _ hu hwords
    have rest := ih hL' (u ++ B.word) (wordValid_append.mpr ⟨hu, band_word_valid.mpr hB⟩)
    have h := movie_comp step rest
    have le := sub.length_le
    simpa only [List.flatMap_cons, List.append_assoc, List.length_cons,
      show 1 + (L.length - S.length) = L.length + 1 - S.length by omega] using h
  | @cons_cons S L B sub ih =>
    have hB := hL B List.mem_cons_self
    have rest := ih (fun C hC => hL C (List.mem_cons_of_mem B hC)) (u ++ B.word)
      (wordValid_append.mpr ⟨hu, band_word_valid.mpr hB⟩)
    simpa using rest

end Submission.Lib.BraidBands
