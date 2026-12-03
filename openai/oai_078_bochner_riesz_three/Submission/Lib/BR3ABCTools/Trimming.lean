/- Adapted from: here:o088
 Robust mass trimming for two finite partitions. -/

import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Coarse and fine occupied-bin pairs can be counted from either side, without
assuming that the two partitions are nested. -/
theorem sum_fiber_image_card_comm {X A B : Type*} [DecidableEq A] [DecidableEq B]
    (F : Finset X) (c : X → A) (f : X → B) :
    (∑ a ∈ F.image c, (((F.filter (fun x => c x = a)).image f).card : ℝ)) =
      ∑ b ∈ F.image f, (((F.filter (fun x => f x = b)).image c).card : ℝ) := by
  classical
  let R (a : A) (b : B) := ∃ x ∈ F, c x = a ∧ f x = b
  have hleft (a : A) : (F.filter (fun x => c x = a)).image f =
      (F.image f).filter (R a) := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hxF, hcx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxF, x, hxF, hcx, rfl⟩
    · intro hb
      obtain ⟨x, hxF, hcx, hfx⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxF, hcx⟩, hfx⟩
  have hright (b : B) : (F.filter (fun x => f x = b)).image c =
      (F.image c).filter (fun a => R a b) := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hxF, hfx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem c hxF, x, hxF, rfl, hfx⟩
    · intro ha
      obtain ⟨x, hxF, hcx, hfx⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxF, hfx⟩, hcx⟩
  simp_rw [hleft, hright]
  have hsum (S : Finset A) (T : Finset B) :
      (∑ a ∈ S, ((T.filter (R a)).card : ℝ)) =
        ∑ b ∈ T, ((S.filter (fun a => R a b)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  exact hsum _ _

/-- A robust lower bound for coarse projection support removes the original mass
in strips having too many fine bins. The fine-to-coarse overlap cost is explicit. -/
theorem small_mass_in_heavy_projection_fibers {X A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (F : Finset X) (μ : X → ℝ) (c : X → A) (f : X → B)
    {q N T J : ℝ} (hT : 0 < T) (hJ : 0 ≤ J)
    (hrobust : ∀ Q : Finset X, Q ⊆ F → q ≤ ∑ x ∈ Q, μ x →
      N ≤ ((Q.image c).card : ℝ))
    (hoverlap : ∀ b ∈ F.image f,
      (((F.filter (fun x => f x = b)).image c).card : ℝ) ≤ J)
    (hbudget : J * (F.image f).card < T * N) :
    let bad := (F.image c).filter
      (fun a => T ≤ (((F.filter (fun x => c x = a)).image f).card : ℝ))
    (∑ x ∈ F.filter (fun x => c x ∈ bad), μ x) < q := by
  classical
  intro bad
  have hcount : T * bad.card ≤ J * (F.image f).card := by
    calc
      T * bad.card = ∑ _a ∈ bad, T := by simp [mul_comm]
      _ ≤ ∑ a ∈ bad, (((F.filter (fun x => c x = a)).image f).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        exact (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ F.image c, (((F.filter (fun x => c x = a)).image f).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a ha hnot => Nat.cast_nonneg _)
      _ = ∑ b ∈ F.image f, (((F.filter (fun x => f x = b)).image c).card : ℝ) :=
        sum_fiber_image_card_comm F c f
      _ ≤ ∑ _b ∈ F.image f, J := Finset.sum_le_sum hoverlap
      _ = J * (F.image f).card := by simp [mul_comm]
  have hbadcard : (bad.card : ℝ) < N :=
    (mul_lt_mul_iff_of_pos_left hT).mp (hcount.trans_lt hbudget)
  by_contra hmass
  have hlow := hrobust (F.filter (fun x => c x ∈ bad)) (Finset.filter_subset _ _)
    (le_of_not_gt hmass)
  have hsub : (F.filter (fun x => c x ∈ bad)).image c ⊆ bad := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hx).2
  exact (not_lt_of_ge (hlow.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))) hbadcard

end Submission.Lib.BR3ABCTools
