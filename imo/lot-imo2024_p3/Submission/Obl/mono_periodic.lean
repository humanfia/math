import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.mono_periodic`

If `w : ℕ → ℕ` takes values in `{1, …, C}` and the successor after two consecutive
occurrences of the same value is nonincreasing, then `w` is eventually periodic.

The proof: for each value `b`, the successor values after occurrences of `b` are
nonincreasing in the occurrence order; since they are natural numbers, they are eventually
constant (take `v` to be the least successor value ever attained, at an occurrence `t`;
a least counterexample `s > t` to "successor `= v`" would have a predecessor occurrence
`p ≥ t` with successor `v`, contradicting the monotonicity hypothesis).  Hence after a
threshold `M` the sequence follows a fixed map `v` on the finite set `{1, …, C}`, and two
equal values among `w M, …, w (M + C)` give a period by induction.
-/

namespace Submission.Obl.mono_periodic

/-- The hypothesis of the theorem: the successor after the second of two consecutive
occurrences of a value is at most the successor after the first. -/
def MonoSucc (w : ℕ → ℕ) : Prop :=
  ∀ (b s s' : ℕ), s < s' → w s = b → w s' = b →
    (∀ u : ℕ, s < u → u < s' → w u ≠ b) → w (s' + 1) ≤ w (s + 1)

/-- For each value `b`, the successors after occurrences of `b` are eventually constant. -/
lemma exists_eventual_succ {w : ℕ → ℕ} (hM : MonoSucc w) (b : ℕ) :
    ∃ v T : ℕ, ∀ s : ℕ, T ≤ s → w s = b → w (s + 1) = v := by
  classical
  by_cases hocc : ∃ t, w t = b
  · -- `v` is the least value attained as a successor of an occurrence of `b`.
    obtain ⟨t0, ht0⟩ := hocc
    set P : ℕ → Prop := fun x => ∃ t, w t = b ∧ w (t + 1) = x with hPdef
    have hP : ∃ x, P x := ⟨w (t0 + 1), t0, ht0, rfl⟩
    set v : ℕ := Nat.find hP with hvdef
    obtain ⟨tv, htv, htv'⟩ := Nat.find_spec hP
    refine ⟨v, tv, ?_⟩
    intro s hs hsb
    by_contra hne
    -- `s` is a "bad" occurrence: at time `≥ tv` with successor `≠ v`.
    set Bad : ℕ → Prop := fun t => tv ≤ t ∧ w t = b ∧ w (t + 1) ≠ v with hBaddef
    have hbad : ∃ t, Bad t := ⟨s, hs, hsb, hne⟩
    set s0 : ℕ := Nat.find hbad with hs0def
    have hs0spec : Bad s0 := Nat.find_spec hbad
    obtain ⟨hs0ge, hs0b, hs0ne⟩ := hs0spec
    -- `tv` is not bad.
    have htvnot : ¬ Bad tv := by
      intro h
      exact h.2.2 htv'
    have hlt : tv < s0 := by
      rcases lt_or_eq_of_le hs0ge with h | h
      · exact h
      · exfalso
        apply htvnot
        rw [h]
        exact ⟨hs0ge, hs0b, hs0ne⟩
    -- `p` is the last occurrence of `b` strictly before `s0`.
    set p : ℕ := Nat.findGreatest (fun t => t < s0 ∧ w t = b) s0 with hpdef
    have hpspec : p < s0 ∧ w p = b :=
      Nat.findGreatest_spec (P := fun t => t < s0 ∧ w t = b) (n := s0) (m := tv)
        (le_of_lt hlt) ⟨hlt, htv⟩
    have hpge : tv ≤ p :=
      Nat.le_findGreatest (P := fun t => t < s0 ∧ w t = b) (n := s0) (m := tv)
        (le_of_lt hlt) ⟨hlt, htv⟩
    -- `p` is not bad, being an occurrence before the least bad one.
    have hpnot : ¬ Bad p := Nat.find_min hbad (show p < Nat.find hbad from hpspec.1)
    have hpp1 : w (p + 1) = v := by
      by_contra h
      exact hpnot ⟨hpge, hpspec.2, h⟩
    -- no occurrence of `b` lies strictly between `p` and `s0`.
    have hno : ∀ u : ℕ, p < u → u < s0 → w u ≠ b := by
      intro u hpu hus0 hub
      have hpu_le : u ≤ p :=
        Nat.le_findGreatest (P := fun t => t < s0 ∧ w t = b) (n := s0) (m := u)
          (le_of_lt hus0) ⟨hus0, hub⟩
      omega
    have hle : w (s0 + 1) ≤ w (p + 1) := hM b p s0 hpspec.1 hpspec.2 hs0b hno
    rw [hpp1] at hle
    have hge : v ≤ w (s0 + 1) := Nat.find_min' hP ⟨s0, hs0b, rfl⟩
    exact hs0ne (le_antisymm hle hge)
  · -- `b` occurs nowhere: the statement is vacuous.
    exact ⟨0, 0, fun s _ hs => (hocc ⟨s, hs⟩).elim⟩

/-- Once the sequence follows the fixed map `v` from time `M` on, two equal values at
times `M + i` and `M + j` stay equal forever after. -/
lemma shifts_eq {w v : ℕ → ℕ} {M : ℕ} (hrec : ∀ m : ℕ, M ≤ m → w (m + 1) = v (w m))
    {i j : ℕ} (heq : w (M + i) = w (M + j)) :
    ∀ k : ℕ, w (M + i + k) = w (M + j + k) := by
  intro k
  induction k with
  | zero => simpa using heq
  | succ k ih =>
    have hi : w (M + i + (k + 1)) = v (w (M + i + k)) := by
      rw [show M + i + (k + 1) = (M + i + k) + 1 by omega]
      exact hrec (M + i + k) (by omega)
    have hj : w (M + j + (k + 1)) = v (w (M + j + k)) := by
      rw [show M + j + (k + 1) = (M + j + k) + 1 by omega]
      exact hrec (M + j + k) (by omega)
    rw [hi, hj, ih]

end Submission.Obl.mono_periodic

theorem Submission.mono_periodic : ∀ (C : ℕ) (w : ℕ → ℕ), 0 < C → (∀ m : ℕ, 0 < w m ∧ w m ≤ C) → (∀ (b s s' : ℕ), s < s' → w s = b → w s' = b → (∀ u : ℕ, s < u → u < s' → w u ≠ b) → w (s' + 1) ≤ w (s + 1)) → Imo2024P3.EventuallyPeriodic w := by
  intro C w hC hw hM
  classical
  have hMs : Submission.Obl.mono_periodic.MonoSucc w := hM
  choose v T hspec using fun b => Submission.Obl.mono_periodic.exists_eventual_succ hMs b
  -- `M` is past every threshold.
  set M : ℕ := (Finset.Icc 1 C).sup T with hMdef
  have hMle : ∀ b ∈ Finset.Icc 1 C, T b ≤ M := by
    intro b hb
    rw [hMdef]
    exact Finset.le_sup (f := T) hb
  -- From time `M` on, the sequence follows the fixed map `v`.
  have hrec : ∀ m : ℕ, M ≤ m → w (m + 1) = v (w m) := by
    intro m hm
    obtain ⟨hpos, hleC⟩ := hw m
    have hmem : w m ∈ Finset.Icc 1 C := Finset.mem_Icc.mpr ⟨hpos, hleC⟩
    exact hspec (w m) m (le_trans (hMle (w m) hmem) hm) rfl
  -- Pigeonhole: among the `C + 1` values `w M, …, w (M + C)` two coincide.
  have hcard : (Finset.Icc 1 C).card < (Finset.range (C + 1)).card := by
    rw [Nat.card_Icc, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, hwij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (C + 1)) (t := Finset.Icc 1 C) (f := fun k => w (M + k)) hcard
    (fun x _ => by
      obtain ⟨hpos, hleC⟩ := hw (M + x)
      exact Finset.mem_Icc.mpr ⟨hpos, hleC⟩)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · -- `i < j`: the period is `j - i`, starting at `M + i`.
    refine ⟨j - i, M + i, by omega, ?_⟩
    intro m hm
    obtain ⟨k, hk⟩ : ∃ k, m = M + i + k := ⟨m - (M + i), by omega⟩
    rw [hk, show M + i + k + (j - i) = M + j + k by omega]
    exact (Submission.Obl.mono_periodic.shifts_eq hrec hwij k).symm
  · -- `j < i`: the period is `i - j`, starting at `M + j`.
    refine ⟨i - j, M + j, by omega, ?_⟩
    intro m hm
    obtain ⟨k, hk⟩ : ∃ k, m = M + j + k := ⟨m - (M + j), by omega⟩
    rw [hk, show M + j + k + (i - j) = M + i + k by omega]
    exact Submission.Obl.mono_periodic.shifts_eq hrec hwij k
