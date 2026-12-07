import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.BorelDegree
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.RegularParameters
import Submission.Lib.FiniteMorseApproximation.Family

/-! Choose a single auxiliary sphere and homological degree for all fibers. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.SignedDegrees

open Filter BorelDegree
open Submission.Lib.FiniteMorseApproximation

theorem index_bound {b c : ℕ} (f : State b c → ℝ) (x : State b c) :
    index f x ≤ Module.finrank ℝ (State b c) := by
  apply csSup_le
  · exact ⟨0,⊥,by simp,by simp⟩
  · rintro n ⟨W,rfl,_⟩
    exact Submodule.finrank_le W

/-- The tested degree is k+2, so its two neighbors are positive. -/
structure Tests (R D : ℕ) (e i : ℤ) (N k : ℕ) : Prop where
  pos : 0 < N
  fixed : ∀ s : ℕ, s ≤ D → ((R:ℤ)-s)%2 = 0 → |(R:ℤ)-s|+1 < e*grading e i →
    FixedDegree s ((k:ℤ)+2) N
  unit : ∀ s : ℕ, s ≤ D → |(R:ℤ)-1-s|+1 < e*grading e i →
    ∀ n : ℕ, k+1 ≤ n → n ≤ k+3 → ¬FreeDegree s n N
  sampleFixed : ∀ s : ℕ, e*grading e i < e*((R:ℤ)-s) → ¬FixedDegree s ((k:ℤ)+2) N
  sampleFree : ∀ s : ℕ, s ≤ D → FreeDegree s ((k:ℤ)+2) N → (R:ℤ)-1-s = grading e i

theorem choose {Q : Type*} (P : Family Q) {e i : ℤ} (he : e = 1 ∨ e = -1)
    {L V H : ℝ} (test : P.IndexTests L V H e i) :
    ∃ N k, Tests P.referenceIndex (Module.finrank ℝ P.Space) e i N k := by
  let R := P.referenceIndex
  let D := Module.finrank ℝ P.Space
  let d := grading e i
  obtain ⟨_,⟨t,ht,_⟩,_⟩ := RegularParameters.between test.full_measure
    (a := 0) (b := 1) le_rfl le_rfl zero_lt_one
  obtain ⟨x,_,_,_,_,_,hx⟩ := test.reference t ht
  have hed : 1 < e * grading e i := by
    linarith [abs_nonneg ((P.referenceIndex:ℤ) - index (P.action L (t,0)) x)]
  have large : ∀ᶠ N : ℕ in atTop, 2 ≤ degree e R d N := by
    filter_upwards [eventually_ge_atTop (|d|+4).toNat] with N hN
    have h : |d|+4 ≤ (N:ℤ) := by omega
    rcases he with rfl | rfl
    · change 2 ≤ (R:ℤ)-1-d + (2*(N:ℤ)-1)
      have hd := le_abs_self d
      omega
    · simp [degree,d,grading,Submission.Lib.FiniteMorseApproximation.shift] at hed ⊢
      omega
  have fixed (s : Fin (D+1)) : ∀ᶠ N : ℕ in atTop,
      ((R:ℤ)-(s.val:ℕ))%2 = 0 → |(R:ℤ)-s.val|+1 < e*d →
      FixedDegree s.val (degree e R d N) N := by
    by_cases hp : ((R:ℤ)-s.val)%2 = 0
    · by_cases hu : |(R:ℤ)-s.val|+1 < e*d
      · filter_upwards [unit_fixed he i R s.val hp hu] with N hn
        exact fun _ _ => hn
      · exact Filter.Eventually.of_forall fun _ _ h => (hu h).elim
    · exact Filter.Eventually.of_forall fun _ h => (hp h).elim
  have together := (eventually_all.mpr fixed).and
    ((free_unit_exclusion he R d D).and ((free_sample_index he R d D).and
      (large.and (eventually_ge_atTop 1))))
  obtain ⟨N,hfixed,hunit,hsample,hm,hN⟩ := together.exists
  let k := (degree e R d N-2).toNat
  have hk : (k:ℤ)+2 = degree e R d N := by dsimp [k]; omega
  refine ⟨N,k,hN,?_,?_,?_,?_⟩
  · intro s hs hp hu
    rw [hk]
    exact hfixed ⟨s,by omega⟩ hp hu
  · intro s hs hu n hlo hhi hn
    let l := (n:ℤ) - degree e R d N
    apply hunit s (Nat.cast_nonneg _) (by exact_mod_cast hs) hu l
    · dsimp [l]
      rw [abs_le]
      omega
    · rwa [show degree e R d N + l = (n:ℤ) by dsimp [l]; ring]
  · intro s h
    rw [hk]
    exact sample_fixed_exclusion he h N
  · intro s hs h
    apply hsample s (Nat.cast_nonneg _) (by exact_mod_cast hs)
    rwa [← hk]

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.SignedDegrees
