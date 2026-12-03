/-
Adapted from: here:o088

Original weighted finite conditional nonconcentration tools, session x0331.
-/

import Submission.Lib.BR3ABCTools.BufferedFibers

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Keep whole original cells in one translated grid, retaining three quarters
of the original mass. Each kept cell contains an entire centered neighbourhood
of an original support point, so any lower neighbourhood mass is preserved. -/
theorem exists_buffered_full_cells {X : Type*} [DecidableEq X]
    (T : Finset X) (μ v : X → ℝ) {r M : ℝ}
    (hr : 0 < r) (hμ : ∀ x ∈ T, 0 ≤ μ x)
    (hlower : ∀ a ∈ T,
      M ≤ ∑ x ∈ T.filter (fun x => |v x - v a| ≤ r / 64), μ x) :
    ∃ (k : Fin 16) (U : Finset X), U ⊆ T ∧
      (3 / 4 : ℝ) * (∑ x ∈ T, μ x) ≤ ∑ x ∈ U, μ x ∧
      (∀ i : ℤ,
        U.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) =
          T.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) ∨
        U.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) = ∅) ∧
      ∀ i : ℤ,
        (U.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i)).Nonempty →
        M ≤ ∑ x ∈ U.filter
          (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i), μ x := by
  classical
  let V (a : X) := T.filter (fun x => |v x - v a| ≤ r / 64)
  obtain ⟨k, A, hAT, hmass, hbuffer⟩ :=
    exists_buffered_whole_fibers T μ v V (fun _ x => v x) hr hμ
      (fun a ha x hx => (Finset.mem_filter.mp hx).2)
  let f : X → ℤ := fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋
  let U := T.filter (fun x => f x ∈ A.image f)
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have hAU : A ⊆ U := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hAT hx, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  refine ⟨k, U, hUT, hmass.trans ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg hAU (fun x hx _ => hμ x (hUT hx))
  · intro i
    change U.filter (fun x => f x = i) = T.filter (fun x => f x = i) ∨
      U.filter (fun x => f x = i) = ∅
    by_cases hi : i ∈ A.image f
    · left
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxT, hxA⟩, hxi⟩
        exact ⟨hxT, hxi⟩
      · rintro ⟨hxT, hxi⟩
        exact ⟨⟨hxT, hxi ▸ hi⟩, hxi⟩
    · right
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxU, hxi⟩ := Finset.mem_filter.mp hx
      exact hi (hxi ▸ (Finset.mem_filter.mp hxU).2)
  · intro i hi
    change (U.filter (fun x => f x = i)).Nonempty at hi
    change M ≤ ∑ x ∈ U.filter (fun x => f x = i), μ x
    obtain ⟨x, hx⟩ := hi
    obtain ⟨hxU, hxi⟩ := Finset.mem_filter.mp hx
    have hiA : i ∈ A.image f := hxi ▸ (Finset.mem_filter.mp hxU).2
    obtain ⟨a, haA, hai⟩ := Finset.mem_image.mp hiA
    obtain ⟨n, hn⟩ := hbuffer a haA
    have haV : a ∈ V a := Finset.mem_filter.mpr ⟨hAT haA, by simp; positivity⟩
    have han : f a = n := hn a haV
    have hsub : V a ⊆ U.filter (fun x => f x = i) := by
      intro y hy
      have hyt : y ∈ T := (Finset.mem_filter.mp hy).1
      have hyi : f y = i := (hn y hy).trans (han.symm.trans hai)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hyt, hyi ▸ hiA⟩, hyi⟩
    exact (hlower a (hAT haA)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ =>
        hμ y (hUT (Finset.mem_filter.mp hy).1)))

/-- A centered lower population and an absolute upper bound give conditional
nonconcentration in retained whole floor cells. No lower bound on an arbitrary
occupied unshifted cell is inferred. -/
theorem exists_buffered_conditional_nc {X : Type*} [DecidableEq X]
    (T : Finset X) (μ v : X → ℝ) {δ r b q L : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hq : 0 < q) (hL : 0 ≤ L)
    (hμ : ∀ x ∈ T, 0 ≤ μ x)
    (hlower : ∀ a ∈ T,
      q * (r / 64) ^ b * (∑ x ∈ T, μ x) ≤
        ∑ x ∈ T.filter (fun x => |v x - v a| ≤ r / 64), μ x)
    (hupper : ∀ z R : ℝ, δ ≤ R → R ≤ r →
      (∑ x ∈ T.filter (fun x => |v x - z| ≤ R), μ x) ≤
        L * R ^ b * (∑ x ∈ T, μ x)) :
    ∃ (k : Fin 16) (U : Finset X), U ⊆ T ∧
      (3 / 4 : ℝ) * (∑ x ∈ T, μ x) ≤ ∑ x ∈ U, μ x ∧
      (∀ i : ℤ,
        U.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) =
          T.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) ∨
        U.filter (fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i) = ∅) ∧
      ∀ (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r →
        (∑ x ∈ U.filter (fun x =>
          ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i ∧ |v x - z| ≤ R), μ x) ≤
        ((64 : ℝ) ^ b * (L / q)) * (R / r) ^ b *
          (∑ x ∈ U.filter (fun x =>
            ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋ = i), μ x) := by
  classical
  obtain ⟨k, U, hUT, hmass, hwhole, hcell⟩ :=
    exists_buffered_full_cells T μ v hr hμ hlower
  refine ⟨k, U, hUT, hmass, hwhole, ?_⟩
  intro i z R hδR hRr
  let f : X → ℤ := fun x => ⌊v x / r - (k : ℕ) / (16 : ℝ)⌋
  let W := U.filter (fun x => f x = i)
  obtain hW | hW := W.eq_empty_or_nonempty
  · have hempty : U.filter (fun x => f x = i ∧ |v x - z| ≤ R) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hxW : x ∈ W := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
      simp only [hW, Finset.notMem_empty] at hxW
    change (∑ x ∈ U.filter (fun x => f x = i ∧ |v x - z| ≤ R), μ x) ≤
      _ * (∑ x ∈ W, μ x)
    simp only [hempty, hW, Finset.sum_empty, mul_zero, le_refl]
  have hR : 0 < R := hδ.trans_le hδR
  have hD : 0 < q * (r / 64) ^ b := mul_pos hq
    (Real.rpow_pos_of_pos (by positivity) _)
  have hlow := hcell i hW
  have hsub : U.filter (fun x => f x = i ∧ |v x - z| ≤ R) ⊆
      T.filter (fun x => |v x - z| ≤ R) := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨hUT (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2⟩
  have hnum := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ =>
    hμ x (Finset.mem_filter.mp hx).1)).trans (hupper z R hδR hRr)
  have hnumD := mul_le_mul_of_nonneg_right hnum hD.le
  have hlowL := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg hL (Real.rpow_nonneg hR.le b))
  have hquot : L * R ^ b / (q * (r / 64) ^ b) =
      (64 : ℝ) ^ b * (L / q) * (R / r) ^ b := by
    rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 64) b,
      Real.div_rpow hR.le hr.le b]
    field_simp
  calc
    _ ≤ (L * R ^ b * (∑ x ∈ W, μ x)) / (q * (r / 64) ^ b) := by
      apply (le_div_iff₀ hD).mpr
      dsimp only [W, f]
      nlinarith only [hnumD, hlowL]
    _ = _ := by rw [← div_mul_eq_mul_div, hquot]

end Submission.Lib.BR3ABCTools
