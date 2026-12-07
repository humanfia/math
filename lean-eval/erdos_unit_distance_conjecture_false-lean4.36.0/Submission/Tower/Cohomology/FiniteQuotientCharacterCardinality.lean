import Submission.Tower.Cohomology.CharacterFiniteQuotientRank
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.FieldTheory.Finiteness

/-!
# Character ranks and finite abelianization

For a finite group, rational-mod-integer characters inject into the complex
dual of the abelianization.  Finite abelian duality then bounds characters
modulo three by the logarithm of the abelianization cardinality.
-/

open Submission.Tower.RationalCoefficientSequence

namespace Submission.Tower.FiniteQuotientCharacterCardinality

noncomputable def ratModIntToUnitAddCircle :
    RatModInt →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom)
    (by
      rintro q ⟨z, rfl⟩
      rw [AddMonoidHom.mem_ker]
      simp)

@[simp]
theorem ratModIntToUnitAddCircle_mk (q : ℚ) :
    ratModIntToUnitAddCircle (ratToRatModInt q) =
      ((q : ℝ) : AddCircle (1 : ℝ)) := by
  rfl

theorem ratModIntToUnitAddCircle_injective :
    Function.Injective ratModIntToUnitAddCircle := by
  intro x y h
  induction x using QuotientAddGroup.induction_on
  induction y using QuotientAddGroup.induction_on
  apply (QuotientAddGroup.eq).mpr
  apply (QuotientAddGroup.eq).mp at h
  rcases h with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  norm_num at hz ⊢
  exact_mod_cast hz

noncomputable def ratModIntCircleChar : AddChar RatModInt Circle :=
  AddCircle.toCircle_addChar.compAddMonoidHom ratModIntToUnitAddCircle

theorem ratModIntCircleChar_injective :
    Function.Injective ratModIntCircleChar :=
  (AddCircle.injective_toCircle one_ne_zero).comp
    ratModIntToUnitAddCircle_injective

noncomputable def ratModIntComplexUnitsChar : AddChar RatModInt ℂˣ :=
  Circle.toUnits.compAddChar ratModIntCircleChar

theorem ratModIntComplexUnitsChar_injective :
    Function.Injective ratModIntComplexUnitsChar := by
  have htoUnits : Function.Injective Circle.toUnits := by
    intro x y h
    apply Subtype.ext
    exact congrArg Units.val h
  exact htoUnits.comp ratModIntCircleChar_injective

open Submission.Tower.LocallyConstantCochains
open Submission.Tower.LocallyConstantHOne

variable (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- A locally constant rational-mod-integer character gives a complex
character of the abelianization. -/
noncomputable def characterToAbelianComplexDual
    (χ : Character Q RatModInt) : Group.Abelianization Q →* ℂˣ :=
  Group.Abelianization.lift
    (ratModIntComplexUnitsChar.toMonoidHom.comp
      χ.toAddMonoidHom.toMultiplicativeRight)

theorem characterToAbelianComplexDual_injective :
    Function.Injective (characterToAbelianComplexDual Q) := by
  intro χ ψ h
  have hhom :
      ratModIntComplexUnitsChar.toMonoidHom.comp
          χ.toAddMonoidHom.toMultiplicativeRight =
        ratModIntComplexUnitsChar.toMonoidHom.comp
          ψ.toAddMonoidHom.toMultiplicativeRight :=
    Group.Abelianization.lift.injective h
  apply Subtype.ext
  apply Cochain.ext
  intro q
  rw [show q = ![q 0] by
    ext i
    fin_cases i
    rfl]
  have hq := DFunLike.congr_fun hhom (q 0)
  exact ratModIntComplexUnitsChar_injective hq

variable [Finite Q]

noncomputable local instance finiteAbelianComplexDual :
    Finite (Group.Abelianization Q →* ℂˣ) :=
  Finite.of_equiv (Group.Abelianization Q)
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (Group.Abelianization Q) ℂ).some.symm.toEquiv

theorem character_finite : Finite (Character Q RatModInt) :=
  Finite.of_injective (characterToAbelianComplexDual Q)
    (characterToAbelianComplexDual_injective Q)

theorem character_natCard_le_abelianization :
    Nat.card (Character Q RatModInt) ≤ Nat.card (Group.Abelianization Q) := by
  calc
    Nat.card (Character Q RatModInt) ≤
        Nat.card (Group.Abelianization Q →* ℂˣ) :=
      Nat.card_le_card_of_injective (characterToAbelianComplexDual Q)
        (characterToAbelianComplexDual_injective Q)
    _ = Nat.card (Group.Abelianization Q) :=
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity
        (Group.Abelianization Q) ℂ

theorem modThree_character_finite :
    Finite (ModN (Character Q RatModInt) 3) := by
  let _ : Finite (Character Q RatModInt) := character_finite Q
  exact Finite.of_surjective (ModN.mkQ 3)
    (Submodule.mkQ_surjective
      (LinearMap.range
        (LinearMap.lsmul ℤ (Character Q RatModInt) (3 : ℤ))))

theorem modThree_character_finrank_le_clog_abelianization :
    Module.finrank (ZMod 3) (ModN (Character Q RatModInt) 3) ≤
      Nat.clog 3 (Nat.card (Group.Abelianization Q)) := by
  let _ : Finite (Character Q RatModInt) := character_finite Q
  let _ : Finite (ModN (Character Q RatModInt) 3) :=
    modThree_character_finite Q
  let _ : FiniteDimensional (ZMod 3)
      (ModN (Character Q RatModInt) 3) := Module.Finite.of_finite
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp
  calc
    3 ^ Module.finrank (ZMod 3) (ModN (Character Q RatModInt) 3) =
        Nat.card (ModN (Character Q RatModInt) 3) := by
      have h := Module.natCard_eq_pow_finrank
        (K := ZMod 3) (V := ModN (Character Q RatModInt) 3)
      norm_num at h
      exact h.symm
    _ ≤ Nat.card (Character Q RatModInt) :=
      Nat.card_le_card_of_surjective (ModN.mkQ 3)
        (Submodule.mkQ_surjective
          (LinearMap.range
            (LinearMap.lsmul ℤ (Character Q RatModInt) (3 : ℤ))))
    _ ≤ Nat.card (Group.Abelianization Q) :=
      character_natCard_le_abelianization Q
    _ ≤ 3 ^ Nat.clog 3 (Nat.card (Group.Abelianization Q)) :=
      Nat.le_pow_clog (by omega) _

theorem modThree_character_rank_le_clog_abelianization :
    Module.rank (ZMod 3) (ModN (Character Q RatModInt) 3) ≤
      Nat.clog 3 (Nat.card (Group.Abelianization Q)) := by
  let _ : Finite (ModN (Character Q RatModInt) 3) :=
    modThree_character_finite Q
  let _ : FiniteDimensional (ZMod 3)
      (ModN (Character Q RatModInt) 3) := Module.Finite.of_finite
  rw [← Module.finrank_eq_rank]
  exact_mod_cast modThree_character_finrank_le_clog_abelianization Q

theorem modThree_character_rank_le_clog_of_abelianization_card_le
    {H : ℕ} (hcard : Nat.card (Group.Abelianization Q) ≤ H) :
    Module.rank (ZMod 3) (ModN (Character Q RatModInt) 3) ≤
      Nat.clog 3 H := by
  exact (modThree_character_rank_le_clog_abelianization Q).trans
    (by exact_mod_cast Nat.clog_mono_right 3 hcard)

end Submission.Tower.FiniteQuotientCharacterCardinality
