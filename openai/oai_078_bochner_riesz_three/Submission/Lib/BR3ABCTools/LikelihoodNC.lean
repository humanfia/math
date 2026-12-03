/-
Adapted from: here:o088

Original-law likelihood truncation and conditional NC, session x0331.
-/

import Submission.Lib.BR3FiniteCore.Products
import Submission.Lib.BR3ABCTools.MixtureNC

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Two-sided likelihood control for an arbitrary retained sublaw. The upper
tail is charged to the ORIGINAL divergence, using the accepted likelihood
bound; the lower tail costs only the inverse cutoff. -/
theorem exists_retained_likelihood_cut {X : Type*} [DecidableEq X]
    (T : Finset X) (p q u : X → ℝ)
    (hp : ∀ x ∈ T, 0 ≤ p x) (hq : ∀ x ∈ T, 0 ≤ q x)
    (hu : ∀ x ∈ T, 0 ≤ u x) (hup : ∀ x ∈ T, u x ≤ p x)
    (hqmass : (∑ x ∈ T, q x) ≤ 1)
    (hac : ∀ x ∈ T, q x = 0 → p x = 0)
    {A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    ∃ F ⊆ T,
      (∑ x ∈ T, u x) -
        ((∑ x ∈ T, p x * (Real.log (p x) - Real.log (q x))) + 1) / v - 1 / A ≤
          ∑ x ∈ F, u x ∧
      ∀ x ∈ F, u x ≤ Real.exp v * q x ∧ q x ≤ A * u x := by
  classical
  let F := T.filter (fun x => u x ≤ Real.exp v * q x ∧ q x ≤ A * u x)
  have htail : (∑ x ∈ T.filter (fun x => Real.exp v * q x < p x), p x) ≤
      ((∑ x ∈ T, p x * (Real.log (p x) - Real.log (q x))) + 1) / v := by
    have hh := Submission.Lib.BR3FiniteCore.likelihood_tail
      (fun x : T => p x) (fun x : T => q x)
      (fun x => hp x x.property) (fun x => hq x x.property)
      (by simpa only [Finset.sum_coe_sort] using hqmass)
      (fun x => hac x x.property) hv
    rw [Finset.sum_filter] at hh
    rw [Finset.sum_coe_sort T
      (fun x : X => if Real.exp v * q x < p x then p x else 0),
      Finset.sum_coe_sort T
        (fun x : X => p x * (Real.log (p x) - Real.log (q x)))] at hh
    simpa only [Finset.sum_filter] using hh
  have hpoint (x : X) (hx : x ∈ T) :
      u x ≤ (if u x ≤ Real.exp v * q x ∧ q x ≤ A * u x then u x else 0) +
        (if Real.exp v * q x < p x then p x else 0) + q x / A := by
    have htailpos : 0 ≤ (if Real.exp v * q x < p x then p x else 0) := by
      split_ifs
      · exact hp x hx
      · rfl
    have hquotpos : 0 ≤ q x / A := div_nonneg (hq x hx) hA.le
    by_cases hgood : u x ≤ Real.exp v * q x ∧ q x ≤ A * u x
    · rw [if_pos hgood]
      linarith
    · rw [if_neg hgood]
      by_cases hupper : u x ≤ Real.exp v * q x
      · have hlower : ¬ q x ≤ A * u x := fun h => hgood ⟨hupper, h⟩
        have hsmall : u x ≤ q x / A := (le_div_iff₀ hA).mpr (by
          simpa only [mul_comm] using (lt_of_not_ge hlower).le)
        linarith
      · have hbig : Real.exp v * q x < p x :=
          (lt_of_not_ge hupper).trans_le (hup x hx)
        rw [if_pos hbig]
        linarith [hup x hx]
  have hsum := Finset.sum_le_sum hpoint
  have hformula : (∑ x ∈ T,
      ((if u x ≤ Real.exp v * q x ∧ q x ≤ A * u x then u x else 0) +
        (if Real.exp v * q x < p x then p x else 0) + q x / A)) =
      (∑ x ∈ F, u x) +
        (∑ x ∈ T.filter (fun x => Real.exp v * q x < p x), p x) +
          (∑ x ∈ T, q x) / A := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_div, F]
  rw [hformula] at hsum
  have hsmall := div_le_div_of_nonneg_right hqmass hA.le
  refine ⟨F, Finset.filter_subset _ _, by linarith, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- One retained event has controlled ORIGINAL joint mass, two-sided
likelihood bounds, and conditional NC for the ORIGINAL reference marginal.
The buffered sublaw's conditional bound is the only NC input. -/
theorem exists_retained_likelihood_cell_nc {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (T : Finset X) (p q u f : X → ℝ) (c : X → Y)
    (hp : ∀ x ∈ T, 0 ≤ p x) (hq : ∀ x ∈ T, 0 ≤ q x)
    (hu : ∀ x ∈ T, 0 ≤ u x) (hup : ∀ x ∈ T, u x ≤ p x)
    (hqmass : (∑ x ∈ T, q x) ≤ 1)
    (hac : ∀ x ∈ T, q x = 0 → p x = 0)
    {δ A v θ L b : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hv : 0 < v)
    (hθ : 0 < θ) (hL : 0 ≤ L)
    (hNC : ∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
      (∑ x ∈ T.filter (fun x => c x = i ∧ |f x - z| ≤ R), u x) ≤
        L * R ^ b * (∑ x ∈ T.filter (fun x => c x = i), u x)) :
    ∃ G ⊆ T,
      (∑ x ∈ T, u x) -
        ((∑ x ∈ T, p x * (Real.log (p x) - Real.log (q x))) + 1) / v -
          1 / A - Real.exp v * θ * (∑ x ∈ T, u x) ≤ ∑ x ∈ G, u x ∧
      (∀ x ∈ G, u x ≤ Real.exp v * q x ∧ q x ≤ A * u x) ∧
      ∀ (i : Y) (z R : ℝ), δ ≤ R → R ≤ 1 →
        (∑ x ∈ G.filter (fun x => c x = i ∧ |f x - z| ≤ R), q x) ≤
          (A * L / θ) * R ^ b * (∑ x ∈ G.filter (fun x => c x = i), q x) := by
  classical
  obtain ⟨F, hFT, hFmass, hlike⟩ :=
    exists_retained_likelihood_cut T p q u hp hq hu hup hqmass hac hA hv
  obtain ⟨G, hGF, hGmass, hGNC⟩ := exists_dominated_cell_interval_nc
    T F hFT q u f c hδ hA.le hL hθ hu (fun x hx => (hlike x hx).2) hNC
  have hqpart : (∑ x ∈ F \ G, q x) + (∑ x ∈ G, q x) = ∑ x ∈ F, q x :=
    Finset.sum_sdiff hGF
  have hdifference : (∑ x ∈ F \ G, q x) ≤ θ * (∑ x ∈ T, u x) := by
    linarith only [hqpart, hGmass]
  have hdeleted : (∑ x ∈ F \ G, u x) ≤
      Real.exp v * (θ * (∑ x ∈ T, u x)) := by
    calc
      _ ≤ ∑ x ∈ F \ G, Real.exp v * q x := Finset.sum_le_sum
        (fun x hx => (hlike x (Finset.mem_sdiff.mp hx).1).1)
      _ = Real.exp v * (∑ x ∈ F \ G, q x) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdifference (Real.exp_pos v).le
  have hupart : (∑ x ∈ F \ G, u x) + (∑ x ∈ G, u x) = ∑ x ∈ F, u x :=
    Finset.sum_sdiff hGF
  refine ⟨G, hGF.trans hFT, ?_, (fun x hx => hlike x (hGF hx)), hGNC⟩
  nlinarith only [hFmass, hupart, hdeleted]

end Submission.Lib.BR3ABCTools
