-- Adapted from session x0334, branch o088/x0334 (PSP/Bins.lean),
-- same LOT tree, shared partial proof of o124.
import Mathlib

set_option autoImplicit false

/-!
# Counting floor bins

Elementary finite counting used in the two-scale projection exclusion:
comparison of the numbers of floor bins of two functions that differ by a constant
plus a bounded error, and the bounded overlap of bin images of a partition.
-/

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- If `f` is within `K` of `g + c` on `S`, the number of floor bins of `f` on `S` is at most
`2 ⌈K⌉ + 3` times the number of floor bins of `g`. -/
theorem card_image_floor_le_of_close {α : Type*} [DecidableEq α] (S : Finset α)
    (f g : α → ℝ) (c K : ℝ) (hclose : ∀ x ∈ S, |f x - (g x + c)| ≤ K) :
    ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤
      (2 * (⌈K⌉₊ : ℝ) + 3) * (S.image (fun x => ⌊g x⌋)).card := by
  classical
  set N : ℕ := ⌈K⌉₊ with hN
  have hKN : K ≤ (N : ℝ) := Nat.le_ceil K
  have hsub : S.image (fun x => ⌊f x⌋) ⊆ (S.image (fun x => ⌊g x⌋)).biUnion
      (fun n => Finset.Icc (n + ⌊c⌋ - (N : ℤ) - 1) (n + ⌊c⌋ + (N : ℤ) + 1)) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_biUnion.mpr ⟨⌊g x⌋, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    have h1 := hclose x hx
    rw [abs_le] at h1
    have hg1 := Int.floor_le (g x)
    have hg2 := Int.lt_floor_add_one (g x)
    have hc1 := Int.floor_le c
    have hc2 := Int.lt_floor_add_one c
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊g x⌋ + ⌊c⌋ - (N : ℤ) - 1 : ℤ) : ℝ) ≤ f x := by
        push_cast; linarith
      exact Int.le_floor.mpr this
    · have : f x < ((⌊g x⌋ + ⌊c⌋ + (N : ℤ) + 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith
      exact Int.floor_le_iff.mpr this
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : ∑ n ∈ S.image (fun x => ⌊g x⌋),
      (Finset.Icc (n + ⌊c⌋ - (N : ℤ) - 1) (n + ⌊c⌋ + (N : ℤ) + 1)).card =
      ∑ n ∈ S.image (fun x => ⌊g x⌋), (2 * N + 3) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Int.card_Icc]
    omega
  rw [hsum, Finset.sum_const, smul_eq_mul] at hcard
  have : ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤
      ((S.image (fun x => ⌊g x⌋)).card * (2 * N + 3) : ℕ) := by exact_mod_cast hcard
  push_cast at this
  linarith

end Submission.Obl.br3_rw_local_strip_abc_exclusion

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- Bounded overlap: if every value of `f` on `T` is attained in at most `M` classes `g = j`
(`j ∈ J`), the class images of `f` have total size at most `M` times the image of `f`. -/
theorem sum_card_image_filter_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (T : Finset α) (J : Finset γ) (f : α → β) (g : α → γ) (M : ℕ)
    (hM : ∀ n ∈ T.image f,
      (J.filter (fun j => ∃ x ∈ T, g x = j ∧ f x = n)).card ≤ M) :
    ∑ j ∈ J, ((T.filter (fun x => g x = j)).image f).card ≤ M * (T.image f).card := by
  classical
  have hrw : ∀ j ∈ J, ((T.filter (fun x => g x = j)).image f).card =
      ∑ n ∈ T.image f, if n ∈ (T.filter (fun x => g x = j)).image f then 1 else 0 := by
    intro j _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, x, hx, rfl⟩
    · rintro ⟨-, h⟩
      exact h
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
  calc ∑ n ∈ T.image f, ∑ j ∈ J,
        (if n ∈ (T.filter (fun x => g x = j)).image f then 1 else 0)
      = ∑ n ∈ T.image f, (J.filter (fun j => ∃ x ∈ T, g x = j ∧ f x = n)).card := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hj, x, hx, hfx⟩
          exact ⟨hj, x, hx.1, hx.2, hfx⟩
        · rintro ⟨hj, x, hx, hgx, hfx⟩
          exact ⟨hj, x, ⟨hx, hgx⟩, hfx⟩
    _ ≤ ∑ n ∈ T.image f, M := Finset.sum_le_sum fun n hn => hM n hn
    _ = M * (T.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Submission.Obl.br3_rw_local_strip_abc_exclusion
