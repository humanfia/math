/-
Adapted from: here:o141
Own x0512 proof, commit46667ff8,
Submission/Obl/br3_rw_ahlfors_two_scale_gain/ChartChainCompensation.lean.
Only the namespace is changed; accepted prerequisites remain imports.
-/
import Submission.Lib.BR3ChartChainCuts

/-! Own scalar consequences of the accepted chain cuts. They cancel the
actual outer information before optimizing the chart cuts. -/
set_option autoImplicit false
namespace Submission.Lib.BR3ChartProfileTools.Information

open Submission.Lib.BR3ChartChainCuts

/-- One actual outer information value cancels exactly at every pair of cuts. -/
theorem information_cancellation (p γ L A B tail I : ℝ) :
    I + cutCost p γ L (A - I) (B - I) tail = cutCost p γ L A B tail := by
  rw [cutCost_eq, cutCost_eq]
  have hh : B - I - (A - I) = B - A := by ring
  rw [hh]
  ring

/-- Nonnegativity of chart entropy may be retained without introducing
any optimization over the unknown actual outer information. -/
theorem clipped_information_cancellation (p γ L A B tail I : ℝ) :
    I + cutCost p γ L (max 0 (A - I)) (max 0 (B - I)) tail =
      cutCost p γ L (max I A) (max I B) tail := by
  have hmax (X : ℝ) : max 0 (X - I) = max I X - I := by
    simp only [max_def]
    split_ifs <;> linarith
  rw [hmax, hmax]
  exact information_cancellation p γ L (max I A) (max I B) tail I

/-- A known lower bound for outer information gives a simultaneous lower
bound for every cut, even after enforcing nonnegative chart entropy. -/
theorem clipped_cost_mono_information {p γ L A B tail I₀ I : ℝ} (hI : I₀ ≤ I) :
    I₀ + cutCost p γ L (max 0 (A - I₀)) (max 0 (B - I₀)) tail ≤
      I + cutCost p γ L (max 0 (A - I)) (max 0 (B - I)) tail := by
  rw [clipped_information_cancellation, clipped_information_cancellation]
  exact cutCost_mono (max_le_max hI le_rfl) (max_le_max hI le_rfl)

/-- This supplies a concrete cut lower bound under an arbitrary inherited
profile and an arbitrary actual outer information value. -/
theorem inherited_information_cut_bound (p : ℝ → ℝ) (γ : ℝ) (l D X : ℕ → ℝ)
    (J : ℕ) (I : ℝ)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x)
    (hX : ∀ k, k ≤ J → X k - I ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
        (X a) (X b) (depth l J - depth l b) ≤ I + chainCost p γ l D J := by
  obtain ⟨a, b, hab, hbJ, hcost⟩ :=
    inherited_cut_bound p γ l D (fun k => X k - I) J hγ hl hD hmono hp hpmono hX
  refine ⟨a, b, hab, hbJ, ?_⟩
  rw [← information_cancellation _ _ _ _ _ _ I]
  exact add_le_add le_rfl hcost

/-- A prescribed lower bound for outer information is kept at both cuts.
This eliminates the numerical minimization over the unknown actual value. -/
theorem inherited_clipped_information_cut_bound (p : ℝ → ℝ) (γ : ℝ) (l D X : ℕ → ℝ)
    (J : ℕ) (I₀ I : ℝ) (hI : I₀ ≤ I)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x)
    (hX : ∀ k, k ≤ J → X k - I ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
        (max I₀ (X a)) (max I₀ (X b)) (depth l J - depth l b) ≤ I + chainCost p γ l D J := by
  apply inherited_information_cut_bound p γ l D (fun k => max I₀ (X k)) J I
    hγ hl hD hmono hp hpmono
  intro k hk
  have hh : 0 ≤ height l D k := by
    apply Finset.sum_nonneg
    intro i hi
    have hiJ : i < J := (Finset.mem_range.mp hi).trans_le hk
    exact mul_nonneg (hl i hiJ).le (hD i hiJ)
  simp only [max_def]
  split_ifs
  · exact hX k hk
  · exact (sub_nonpos.mpr hI).trans hh

/-- A common finite-scale error is paid once, after cancellation. -/
theorem inherited_information_cut_bound_error (p : ℝ → ℝ) (γ : ℝ) (l D X : ℕ → ℝ)
    (J : ℕ) (I ε : ℝ)
    (hγ : 0 ≤ γ) (hl : ∀ i < J, 0 < l i) (hD : ∀ i < J, 0 ≤ D i)
    (hmono : ∀ i j, i ≤ j → j < J → D i ≤ D j)
    (hp : ∀ x : ℝ, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    (hpmono : ∀ x y : ℝ, 0 < x → x ≤ y → p y ≤ p x)
    (hX : ∀ k, k ≤ J → X k - I - ε ≤ height l D k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ J ∧
      cutCost (p (depth l b - depth l a)) γ (depth l b - depth l a)
        (X a) (X b) (depth l J - depth l b) ≤ I + chainCost p γ l D J + ε := by
  obtain ⟨a, b, hab, hbJ, hcost⟩ :=
    inherited_information_cut_bound p γ l D X J (I + ε) hγ hl hD hmono hp hpmono
      (by intro k hk; convert hX k hk using 1; ring)
  exact ⟨a, b, hab, hbJ, by linarith only [hcost]⟩

end Submission.Lib.BR3ChartProfileTools.Information
