import Submission.SieveMoebiusLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace Submission.SieveMoebiusContinuation

open Complex Filter Set Topology
open Submission.SieveMoebiusLSeries

noncomputable def regularizedCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunctionTrivChar₁ modulus s)⁻¹

lemma LFunctionTrivChar₁_ne_zero_of_one_le_re
    (modulus : ℕ) [NeZero modulus] {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ modulus s ≠ 0 := by
  by_cases hsOne : s = 1
  · subst s
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero modulus
  · rw [DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hsOne, mul_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr hsOne,
      DirichletCharacter.LFunction_ne_zero_of_one_le_re
        (1 : DirichletCharacter ℂ modulus) (.inr hsOne) hs⟩

lemma regularizedCoprimeMoebius_eq_lSeries_div
    (modulus : ℕ) [NeZero modulus] {s : ℂ} (hs : 1 < s.re) :
    regularizedCoprimeMoebius modulus s =
      coprimeMoebiusLSeries modulus s / (s - 1) := by
  have hsOne : s ≠ 1 := by
    intro hsEqual
    subst s
    norm_num at hs
  rw [regularizedCoprimeMoebius,
    DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hsOne,
    coprimeMoebiusLSeries_eq_inv_trivialLFunction modulus hs]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

theorem continuousOn_regularizedCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] :
    ContinuousOn (regularizedCoprimeMoebius modulus)
      {s : ℂ | 1 ≤ s.re} := by
  apply ContinuousOn.inv₀
  · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus).continuous.continuousOn
  · intro s hs
    exact LFunctionTrivChar₁_ne_zero_of_one_le_re modulus hs

theorem differentiableOn_regularizedCoprimeMoebius
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (regularizedCoprimeMoebius modulus)
      {s : ℂ | 1 ≤ s.re} := by
  apply DifferentiableOn.inv
  · exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ modulus).differentiableOn
  · intro s hs
    exact LFunctionTrivChar₁_ne_zero_of_one_le_re modulus hs

theorem regularizedCoprimeMoebius_one
    (modulus : ℕ) [NeZero modulus] :
    regularizedCoprimeMoebius modulus 1 =
      (modulus : ℂ) / Nat.totient modulus := by
  have hModulus : modulus ≠ 0 := NeZero.ne modulus
  have hTotient : Nat.totient modulus ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hModulus)).ne'
  rw [regularizedCoprimeMoebius,
    DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  change (trivialCharacterResidue modulus)⁻¹ = _
  rw [trivialCharacterResidue_eq_totient_div hModulus]
  field_simp

theorem tendsto_regularizedCoprimeMoebius_right
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (regularizedCoprimeMoebius modulus)
      (nhdsWithin 1 {s : ℂ | 1 < s.re})
      (𝓝 ((modulus : ℂ) / Nat.totient modulus)) := by
  have hClosed : {s : ℂ | 1 < s.re} ⊆ {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    exact (Set.mem_setOf_eq.mp hs).le
  have hContinuous := continuousOn_regularizedCoprimeMoebius modulus
  rw [← regularizedCoprimeMoebius_one modulus]
  exact (hContinuous 1 (by norm_num)).mono_left
    (nhdsWithin_mono 1 hClosed)

lemma regularizedCoprimeMoebius_modulus_one_at_one :
    regularizedCoprimeMoebius 1 1 = 1 := by
  simpa using regularizedCoprimeMoebius_one 1

theorem tendsto_regularizedCoprimeMoebius_modulus_one_right :
    Tendsto (regularizedCoprimeMoebius 1)
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) (𝓝 1) := by
  simpa using tendsto_regularizedCoprimeMoebius_right 1

end Submission.SieveMoebiusContinuation
