import Submission.External.CFT.CyclicCohomology.InducedModule
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

/-!
# Cohomology of multiplicative induced modules

The multiplicative equivariant-function model used by the idèle
decomposition becomes Mathlib's coinduced representation after passing to
additive notation.  Shapiro's lemma therefore transfers cohomological
vanishing from a decomposition subgroup to its induced global block.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open CyclicCohomology

variable {G B : Type} [Group G] (H : Subgroup G) [CommGroup B]
  [MulDistribMulAction H B]

/-- Additive identification of the multiplicative induced module with the
underlying module of Mathlib's coinduced representation. -/
noncomputable def inducedAddEquivCoindV :
    Additive (InducedModule (B := B) H) ≃+
      (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).V where
  toFun f := ⟨fun x ↦ Additive.ofMul (f.toMul.1 x), by
    intro h x
    exact congrArg Additive.ofMul (f.toMul.2 h x)⟩
  invFun f := Additive.ofMul ⟨fun x ↦ (f.1 x).toMul, by
    intro h x
    exact congrArg Additive.toMul (f.2 h x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Linear form of `inducedAddEquivCoindV`. -/
noncomputable def inducedLinearEquivCoindV :
    Additive (InducedModule (B := B) H) ≃ₗ[ℤ]
      (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).V := by
  letI : Module ℤ (Additive (InducedModule (B := B) H)) :=
    (Rep.ofMulDistribMulAction G
      (InducedModule (B := B) H)).hV2
  letI : Module ℤ
      (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).V :=
    (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).hV2
  exact (inducedAddEquivCoindV H).toIntLinearEquiv

/-- The multiplicative induced representation is Mathlib's coinduced
representation. -/
noncomputable def inducedRepresentationEquivCoind :
    (Rep.ofMulDistribMulAction G
      (InducedModule (B := B) H)).ρ.Equiv
      (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).ρ := by
  letI : Module ℤ (Additive (InducedModule (B := B) H)) :=
    (Rep.ofMulDistribMulAction G
      (InducedModule (B := B) H)).hV2
  letI : Module ℤ
      (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).V :=
    (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)).hV2
  apply Representation.Equiv.mk (inducedLinearEquivCoindV H)
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  rfl

/-- Isomorphism in `Rep` between the two induced-module models. -/
noncomputable def inducedRepIsoCoind :
    Rep.ofMulDistribMulAction G (InducedModule (B := B) H) ≅
      Rep.coind H.subtype (Rep.ofMulDistribMulAction H B) :=
  Rep.mkIso (inducedRepresentationEquivCoind H)

universe u

/-- Group cohomology respects an isomorphism of representations. -/
noncomputable def groupCohomologyIsoOfRepIso
    {k G₁ : Type u} [CommRing k] [Group G₁]
    {A C : Rep k G₁} (e : A ≅ C) (n : ℕ) :
    groupCohomology A n ≅ groupCohomology C n :=
  groupCohomologyIsoExt A n ≪≫
    (((Ext k (Rep k G₁) n).obj
      (Opposite.op (Rep.trivial k G₁ k))).mapIso e) ≪≫
    (groupCohomologyIsoExt C n).symm

/-- Shapiro transfer of vanishing from a subgroup module to its
multiplicative induced module. -/
theorem induced_groupCohomology_isZero (n : ℕ)
    (hzero : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction H B) n)) :
    IsZero
      (groupCohomology
        (Rep.ofMulDistribMulAction G
          (InducedModule (B := B) H)) n) := by
  have hcoind : IsZero
      (groupCohomology
        (Rep.coind H.subtype (Rep.ofMulDistribMulAction H B)) n) :=
    hzero.of_iso (groupCohomology.coindIso
      (Rep.ofMulDistribMulAction H B) n)
  exact hcoind.of_iso
    (groupCohomologyIsoOfRepIso (inducedRepIsoCoind H) n)

/-- Degree-two specialization used for local idèle blocks. -/
theorem induced_hTwo_isZero
    (hzero : IsZero
      (groupCohomology (Rep.ofMulDistribMulAction H B) 2)) :
    IsZero
      (groupCohomology
        (Rep.ofMulDistribMulAction G
          (InducedModule (B := B) H)) 2) :=
  induced_groupCohomology_isZero H 2 hzero

end Submission.Tower.Cohomology
