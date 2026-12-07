import Mathlib
import ChallengeDeps
import Submission.Obl.p6__window_residue_in
import Submission.Obl.p6__window_residue_unique
set_option linter.unusedVariables false

/-!
# `Submission.p6.residue_window`

Glue for the split of o008. In the window `(m, m + L]` there is exactly one integer in
each residue class mod `L`, namely
`k_r = r + (m / L) * L + (if r ≤ m % L then L else 0)`:
`Submission.p6.window_residue_in` places each `k_r` in the window with residue `r`, and
`Submission.p6.window_residue_unique` shows that any window element of residue `r` is
`k_r`. Hence `r ↦ k_r` is a bijection from `R` onto the filtered window, and the
cardinalities agree. The hypothesis `m % L ∈ R` is not used.
-/

theorem Submission.p6.residue_window : ∀ (L : ℕ) (hL : 0 < L) (R : Finset ℕ) (hRsub : R ⊆ Finset.range L) (m : ℕ) (hm : m % L ∈ R), ((Finset.Ioc m (m + L)).filter (fun k => k % L ∈ R)).card = R.card := by
  intro L hL R hRsub m hm
  -- the element of the window (m, m + L] in residue class r
  set f := fun r : ℕ => r + (m / L) * L + (if r ≤ m % L then L else 0) with hf
  have hRlt : ∀ r ∈ R, r < L := fun r hr => Finset.mem_range.1 (hRsub hr)
  -- each f r lies in the window and has residue r
  have hIn : ∀ r ∈ R, f r ∈ Finset.Ioc m (m + L) ∧ f r % L = r :=
    fun r hr => Submission.p6.window_residue_in L hL m r (hRlt r hr)
  -- the filtered window is exactly the image of R under f
  have hFE : ((Finset.Ioc m (m + L)).filter (fun k => k % L ∈ R)) = R.image f := by
    ext k
    constructor
    · -- k in the filtered window: k = f (k % L), and k % L ∈ R
      intro hk
      have hkIoc : k ∈ Finset.Ioc m (m + L) := (Finset.mem_filter.1 hk).1
      have hkR : k % L ∈ R := (Finset.mem_filter.1 hk).2
      have hklt : k % L < L := Nat.mod_lt k hL
      have hkeq : k = f (k % L) := by
        simpa [hf] using Submission.p6.window_residue_unique L hL m k (k % L) hklt hkIoc rfl
      rw [hkeq]
      exact Finset.mem_image_of_mem f hkR
    · -- k in R.image f: k = f r for r ∈ R, and f r is in the filtered window
      intro hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hk
      have h := hIn r hr
      simp only [Finset.mem_filter]
      exact ⟨h.1, by rw [h.2]; exact hr⟩
  -- f is injective on R
  have hInjOn : Set.InjOn f R := by
    intro r hr r' hr' h
    have h1 : f r % L = r := (hIn r hr).2
    have h2 : f r' % L = r' := (hIn r' hr').2
    rw [← h] at h2
    exact h1.symm.trans h2
  calc ((Finset.Ioc m (m + L)).filter (fun k => k % L ∈ R)).card
      = (R.image f).card := by rw [hFE]
      _ = R.card := Finset.card_image_of_injOn hInjOn
