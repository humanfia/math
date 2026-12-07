import Submission.VerticalRefinement

open LeanEval.Combinatorics.AlternatingSignMatrix
open Matrix
open scoped BigOperators

namespace Submission.Helpers

def SizedSubset (N m : ℕ) :=
  { s : Finset (Fin N) // s.card = m }

instance instFiniteSizedSubset (N m : ℕ) : Finite (SizedSubset N m) :=
  Finite.of_injective (fun s => s.1) Subtype.val_injective

noncomputable instance instFintypeSizedSubset (N m : ℕ) :
    Fintype (SizedSubset N m) :=
  Fintype.ofFinite _

def prefixCard {N m : ℕ} (s : SizedSubset N m) (k : Fin N) : ℕ :=
  (s.1.filter fun j => j ≤ k).card

def SubsetInterlaces {N m : ℕ}
    (upper : SizedSubset N m) (lower : SizedSubset N (m + 1)) : Prop :=
  ∀ k, prefixCard lower k = prefixCard upper k ∨
    prefixCard lower k = prefixCard upper k + 1

instance instDecidableSubsetInterlaces {N m : ℕ}
    (upper : SizedSubset N m) (lower : SizedSubset N (m + 1)) :
    Decidable (SubsetInterlaces upper lower) := by
  unfold SubsetInterlaces prefixCard
  infer_instance

def SubsetChain (N m : ℕ) (bottom : SizedSubset N m) :=
  { rows : (r : Fin (m + 1)) → SizedSubset N r.1 //
      rows (Fin.last m) = bottom ∧
        ∀ i : Fin m, SubsetInterlaces (rows i.castSucc) (rows i.succ) }

instance instFiniteSubsetChain (N m : ℕ) (bottom : SizedSubset N m) :
    Finite (SubsetChain N m bottom) :=
  Finite.of_injective (fun T => T.1) Subtype.val_injective

noncomputable instance instFintypeSubsetChain
    (N m : ℕ) (bottom : SizedSubset N m) :
    Fintype (SubsetChain N m bottom) :=
  Fintype.ofFinite _

def omittedSubset (n : ℕ) (k : Fin (n + 1)) : SizedSubset (n + 1) n :=
  ⟨{k}ᶜ, by simp [Finset.card_compl]⟩

lemma stage_sum {N : ℕ} (C : InterlacingPattern N) (r : Fin (N + 1)) :
    ∑ j, C.1 r j = (r.1 : ℤ) := by
  induction r using Fin.induction with
  | zero =>
      simp [C.property.2.1]
  | succ i ih =>
      have hrow := C.property.2.2.2.2 i
      simp only [patternMatrix] at hrow
      rw [Finset.sum_sub_distrib] at hrow
      calc
        (∑ j, C.1 i.succ j) = (∑ j, C.1 i.castSucc j) + 1 := by omega
        _ = (i.1 : ℤ) + 1 := by simpa using ih
        _ = ((i.succ).1 : ℤ) := by simp

def stageSupport {N : ℕ} (C : InterlacingPattern N) (r : Fin (N + 1)) :
    Finset (Fin N) :=
  Finset.univ.filter fun j => C.1 r j = 1

lemma stageSupport_card {N : ℕ} (C : InterlacingPattern N) (r : Fin (N + 1)) :
    (stageSupport C r).card = r.1 := by
  have hindicator :
      (∑ j : Fin N, C.1 r j) =
        ∑ j : Fin N, if C.1 r j = 1 then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rcases C.property.1 r j with hzero | hone
    · simp [hzero]
    · simp [hone]
  have hcard :
      (∑ j : Fin N, if C.1 r j = 1 then (1 : ℤ) else 0) =
        ((stageSupport C r).card : ℤ) := by
    simp [stageSupport]
  have hsum := stage_sum C r
  rw [hindicator, hcard] at hsum
  exact_mod_cast hsum

def stageSubset {N : ℕ} (C : InterlacingPattern N) (r : Fin (N + 1)) :
    SizedSubset N r.1 :=
  ⟨stageSupport C r, stageSupport_card C r⟩

lemma stagePrefix_sum_eq_card {N : ℕ} (C : InterlacingPattern N)
    (r : Fin (N + 1)) (k : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ k), C.1 r j) =
      ((stageSupport C r).filter (fun j => j ≤ k)).card := by
  calc
    (∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ k), C.1 r j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≤ k),
          if C.1 r j = 1 then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rcases C.property.1 r j with hzero | hone
      · simp [hzero]
      · simp [hone]
    _ = ((stageSupport C r).filter (fun j => j ≤ k)).card := by
      simp [stageSupport, Finset.filter_filter, and_comm]

lemma stageSubset_interlaces {N : ℕ} (C : InterlacingPattern N) (i : Fin N) :
    SubsetInterlaces (stageSubset C i.castSucc) (stageSubset C i.succ) := by
  intro k
  have hpartial := C.property.2.2.2.1 i k
  unfold rowPartialSum at hpartial
  simp only [patternMatrix, Finset.sum_sub_distrib] at hpartial
  rw [stagePrefix_sum_eq_card, stagePrefix_sum_eq_card] at hpartial
  change
    ((prefixCard (stageSubset C i.succ) k : ℕ) : ℤ) -
        ((prefixCard (stageSubset C i.castSucc) k : ℕ) : ℤ) = 0 ∨
      ((prefixCard (stageSubset C i.succ) k : ℕ) : ℤ) -
        ((prefixCard (stageSubset C i.castSucc) k : ℕ) : ℤ) = 1 at hpartial
  rcases hpartial with hzero | hone
  · left
    have hcast :
        ((prefixCard (stageSubset C i.succ) k : ℕ) : ℤ) =
          ((prefixCard (stageSubset C i.castSucc) k : ℕ) : ℤ) := by
      omega
    exact_mod_cast hcast
  · right
    have hcast :
        ((prefixCard (stageSubset C i.succ) k : ℕ) : ℤ) =
          ((prefixCard (stageSubset C i.castSucc) k : ℕ) : ℤ) + 1 := by
      omega
    exact_mod_cast hcast

lemma bottomPattern_stageSubset_last
    {n : ℕ} {k : Fin (n + 1)} (C : BottomRefinedPattern n k) :
    stageSubset C.1 (Fin.last n).castSucc = omittedSubset n k := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [stageSubset, stageSupport, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj
    simp only [omittedSubset, Finset.mem_compl, Finset.mem_singleton]
    intro hjk
    subst j
    have hkzero := C.property
    omega
  · calc
      ({k}ᶜ : Finset (Fin (n + 1))).card = n := by
        simp [Finset.card_compl]
      _ ≤ (stageSubset C.1 (Fin.last n).castSucc).1.card := by
        have hs := (stageSubset C.1 (Fin.last n).castSucc).property
        simp only [Fin.val_castSucc, Fin.val_last] at hs
        omega

def bottomPatternSubsetRows {n : ℕ} {k : Fin (n + 1)}
    (C : BottomRefinedPattern n k) :
    (r : Fin (n + 1)) → SizedSubset (n + 1) r.1 :=
  fun r => stageSubset C.1 r.castSucc

def bottomPatternToSubsetChain {n : ℕ} {k : Fin (n + 1)}
    (C : BottomRefinedPattern n k) :
    SubsetChain (n + 1) n (omittedSubset n k) :=
  ⟨bottomPatternSubsetRows C, by
    refine ⟨?_, ?_⟩
    · exact bottomPattern_stageSubset_last C
    · intro i
      exact stageSubset_interlaces C.1 i.castSucc⟩

end Submission.Helpers
