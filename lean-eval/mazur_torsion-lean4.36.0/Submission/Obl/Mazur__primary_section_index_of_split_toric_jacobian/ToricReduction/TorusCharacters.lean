-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, TorusCharacters.
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusCharacters
open CategoryTheory
universe u
noncomputable section
variable (k : Type u) [Field k]
variable {X Y : Type u} [CommGroup X] [CommGroup Y]
/-- Pullback of characters on lattice-valued exponents induces the
contravariant map on split-torus points. -/
def onPoints (f : X →* Y) : (Y →* kˣ) →* (X →* kˣ) where
  toFun a := a.comp f
  map_one' := rfl
  map_mul' _ _ := rfl
/-- The kernel is precisely the group of characters of the lattice cokernel. -/
def kernelEquiv (f : X →* Y) : (onPoints k f).ker ≃ ((Y ⧸ f.range) →* kˣ) where
  toFun a := QuotientGroup.lift f.range a.val (by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun (show a.val.comp f = 1 from a.prop) x)
  invFun b := ⟨b.comp (QuotientGroup.mk' f.range), MonoidHom.ext fun x => by
    change b (QuotientGroup.mk' f.range (f x)) = 1
    rw [QuotientGroup.mk'_apply, show QuotientGroup.mk (f x) = (1 : Y ⧸ f.range) from
      (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩,map_one]⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv _ := QuotientGroup.monoidHom_ext f.range (MonoidHom.ext fun _ => rfl)
/-- The prime-to-characteristic geometric kernel has order equal to the
index on the integral character lattice. -/
theorem card_kernel (f : X →* Y) [f.range.FiniteIndex]
    [HasEnoughRootsOfUnity k (Monoid.exponent (Y ⧸ f.range))] :
    Nat.card (onPoints k f).ker = f.range.index := by
  have := Subgroup.finiteIndex_iff_finite_quotient.mp (inferInstance : f.range.FiniteIndex)
  rw [Nat.card_congr (kernelEquiv k f), CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  rfl
/-- A lattice injection gives a surjection on the torus points of an
algebraically closed field, by divisibility of the field's units. -/
theorem surjective_of_injective [IsAlgClosed k] (f : X →* Y) (hf : Function.Injective f) :
    Function.Surjective (onPoints k f) := by
  let : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : k) (Nat.pos_of_ne_zero hn)
    have h₀ : z ≠ 0 := by
      rintro rfl
      exact a.toMul.ne_zero (hz.symm.trans (zero_pow hn))
    exact ⟨.ofMul (Units.mk0 z h₀), congrArg Additive.ofMul (Units.ext hz)⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  intro a
  let g := AddCommGrpCat.ofHom (MonoidHom.toAdditive f)
  have : Mono g := (AddCommGrpCat.mono_iff_injective _).mpr hf
  let b := AddCommGrpCat.ofHom (MonoidHom.toAdditive a)
  let y := Injective.factorThru b g
  refine ⟨MonoidHom.toAdditive.symm y.hom, MonoidHom.ext fun x => ?_⟩
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (Injective.comp_factorThru b g)) x
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusCharacters
