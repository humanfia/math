import Submission.DensityHalesJewett.Induction
import Submission.Encoding

open Combinatorics

namespace Submission.Helpers

noncomputable def encodedWords (E : Finset ℕ) (d m : ℕ) :
    Finset (Fin m → Fin (d + 1)) :=
  Finset.univ.filter fun word => wordEncode d m word ∈ E

@[simp] lemma mem_encodedWords {E : Finset ℕ} {d m : ℕ}
    {word : Fin m → Fin (d + 1)} :
    word ∈ encodedWords E d m ↔ wordEncode d m word ∈ E := by
  simp [encodedWords]

lemma card_encodedWords (E : Finset ℕ) (d m : ℕ) (hd : 1 ≤ d)
    (hE : E ⊆ Finset.range ((d + 1) ^ m)) :
    (encodedWords E d m).card = E.card := by
  apply Finset.card_bij (fun word _ => wordEncode d m word)
  · intro word hword
    exact mem_encodedWords.mp hword
  · intro first hfirst second hsecond heq
    exact wordEncode_injective d m hd heq
  · intro value hvalue
    have hvalueBound : value < (d + 1) ^ m := Finset.mem_range.mp (hE hvalue)
    obtain ⟨word, hword⟩ := (wordEncodeFin_bijective d m hd).2
      ⟨value, hvalueBound⟩
    have hencode := congrArg Fin.val hword
    change wordEncode d m word = value at hencode
    refine ⟨word, mem_encodedWords.mpr ?_, hencode⟩
    rw [hencode]
    exact hvalue

set_option maxHeartbeats 400000 in
theorem finitarySzemeredi : FinitarySzemeredi := by
  intro q d hq hd
  obtain ⟨m, hm⟩ := densityHalesJewett (d + 1) q (by omega) hq
  let N := (d + 1) ^ m
  have hN : 1 ≤ N := by
    have : 0 < N := by
      dsimp [N]
      exact pow_pos (by omega) m
    omega
  refine ⟨N, hN, fun E hE hdense => ?_⟩
  let words := encodedWords E d m
  have hcard : words.card = E.card := by
    exact card_encodedWords E d m hd (by simpa only [N] using hE)
  have hwordDense : (d + 1) ^ m ≤ q * words.card := by
    simpa only [N, hcard] using hdense
  obtain ⟨line, hline⟩ := hm words hwordDense
  apply lineEncodesProgression E d m hd line
  intro value
  exact mem_encodedWords.mp (hline value)

end Submission.Helpers
