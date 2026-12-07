import Submission.Obl.Weinstein__vortexDiskCompactness.Packing

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Set Metric Function

/-- Among sufficiently many separated annuli of the prescribed ratio, one
misses every low point. All radii are fixed before the functions are chosen. -/
theorem free_annulus (N : ℕ) {q d H : ℝ} (hq : 0 < q) (hd : 0 < d) (hH : 1 ≤ H) :
    ∃ R > (0 : ℝ), ∀ u : ℂ → ℂ,
      (∀ w : Fin (N+1) → ℂ, (∀ i, ‖w i‖ < R ∧ ‖u (w i)‖ ≤ 1/2) →
        Pairwise (fun i j ↦ d ≤ dist (w i) (w j)) → False) →
      ∃ a : ℝ, q ≤ a ∧ H*a < R ∧
        ∀ z : ℂ, ‖z‖ ∈ Icc a (H*a) → 1/2 < ‖u z‖ := by
  classical
  let s : ℕ → ℝ := Nat.rec q (fun _ x ↦ H*x + d)
  have hsucc (n : ℕ) : s (n+1) = H*s n+d := rfl
  have hp (n : ℕ) : 0 < s n := by
    induction n with
    | zero => exact hq
    | succ n ih => rw [hsucc]; positivity
  have hm : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hsucc]; nlinarith [mul_nonneg (sub_nonneg.mpr hH) (hp n).le]
  let R := s (N+1)
  refine ⟨R, hp (N+1), fun u hpack ↦ ?_⟩
  by_contra! hbad
  have bad (i : Fin (N+1)) : ∃ z : ℂ, ‖z‖ ∈ Icc (s i) (H*s i) ∧ ‖u z‖ ≤ 1/2 := by
    apply hbad (s i) (hm.monotone (Nat.zero_le i.val))
    have h := hm.monotone (Nat.succ_le_of_lt i.isLt)
    rw [hsucc i.val] at h
    dsimp [R]; linarith
  choose w hw hlow using bad
  have hstep {i j : Fin (N+1)} (h : i < j) : d ≤ dist (w i) (w j) := by
    have hn := hm.monotone (Nat.succ_le_of_lt (show i.val < j.val from h))
    rw [hsucc] at hn
    have hdist := norm_sub_norm_le (w j) (w i)
    rw [dist_comm, dist_eq_norm]
    linarith [(hw i).2, (hw j).1]
  apply hpack w
  · intro i
    have hn := hm.monotone (Nat.succ_le_of_lt i.isLt)
    rw [hsucc i.val] at hn
    exact ⟨by dsimp [R]; linarith [(hw i).2], hlow i⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hstep h
    · rw [dist_comm]; exact hstep h

end Submission.Obl.Weinstein__vortexDiskCompactness
