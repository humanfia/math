import Submission.SieveLocalEstimate

open scoped BigOperators

namespace Submission.SieveWrapCells

open Finset
open Submission.LinearForms
open Submission.SieveWrap

def affineWrapPattern {arity forms modulus : ℕ}
    (family : Fin forms → AffineForm arity)
    (point : Fin arity → ZMod modulus) : Fin forms → ℤ :=
  fun index => affineWrapQuotient modulus (family index) point

noncomputable def affineWrapPatternSupport (arity forms coefficientBound : ℕ) :
    Finset (Fin forms → ℤ) :=
  Fintype.piFinset fun _ =>
    Finset.Ioo (-(affineWrapBound arity coefficientBound : ℤ))
      (affineWrapBound arity coefficientBound : ℤ)

lemma affineWrapBound_pos (arity coefficientBound : ℕ) :
    0 < affineWrapBound arity coefficientBound := by
  unfold affineWrapBound
  omega

lemma affineWrapPattern_mem_support
    {arity forms modulus coefficientBound : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (point : Fin arity → ZMod modulus) :
    affineWrapPattern family point ∈
      affineWrapPatternSupport arity forms coefficientBound := by
  rw [affineWrapPatternSupport, Fintype.mem_piFinset]
  intro index
  rw [Finset.mem_Ioo]
  have hWrap := affineWrapQuotient_natAbs_lt hModulus (hBounded index) point
  have hWrapInt :
      ((affineWrapQuotient modulus (family index) point).natAbs : ℤ) <
        affineWrapBound arity coefficientBound := by
    exact_mod_cast hWrap
  rw [Int.natCast_natAbs] at hWrapInt
  exact abs_lt.mp hWrapInt

theorem affineWrapPatternSupport_card (arity forms coefficientBound : ℕ) :
    (affineWrapPatternSupport arity forms coefficientBound).card =
      (2 * affineWrapBound arity coefficientBound - 1) ^ forms := by
  rw [affineWrapPatternSupport, Fintype.card_piFinset_const, Int.card_Ioo]
  have hBound := affineWrapBound_pos arity coefficientBound
  congr 1
  omega

noncomputable def affineWrapCell
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ) :
    Finset (Fin arity → ZMod modulus) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  exact Finset.univ.filter fun point => affineWrapPattern family point = pattern

lemma mem_affineWrapCell
    {arity forms modulus : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity) (pattern : Fin forms → ℤ)
    (point : Fin arity → ZMod modulus) :
    point ∈ affineWrapCell hModulus family pattern ↔
      affineWrapPattern family point = pattern := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simp [affineWrapCell]

lemma wrapPattern_indicator_sum
    {arity forms modulus coefficientBound : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family)
    (point : Fin arity → ZMod modulus) :
    (∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        if affineWrapPattern family point = pattern then 1 else 0) = 1 := by
  have hPattern := affineWrapPattern_mem_support hModulus family hBounded point
  rw [Finset.sum_ite_eq]
  simp [hPattern]

theorem affineWrapCell_card_sum
    {arity forms modulus coefficientBound : ℕ} (hModulus : 0 < modulus)
    (family : Fin forms → AffineForm arity)
    (hBounded : AffineForm.FamilyCoefficientsBounded coefficientBound family) :
    ∑ pattern ∈ affineWrapPatternSupport arity forms coefficientBound,
        (affineWrapCell hModulus family pattern).card = modulus ^ arity := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  simp_rw [affineWrapCell, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [wrapPattern_indicator_sum hModulus family hBounded]
  simp [ZMod.card]

end Submission.SieveWrapCells
