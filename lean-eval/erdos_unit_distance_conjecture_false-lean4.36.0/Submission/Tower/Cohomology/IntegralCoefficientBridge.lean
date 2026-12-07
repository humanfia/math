import Submission.Tower.Cohomology.IntegralCoefficientSequence
import Submission.Tower.Cohomology.InhomogeneousHomogeneousIsoInternal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Comparison of the integral coefficient sequence with continuous cohomology

`IntegralCoefficientSequence` constructs the mod-three term of the Bockstein
sequence as a complex of `ℤ`-modules.  The existing continuous-cohomology API
instead takes homology before restricting scalars from `ZMod 3` to `ℤ`.
Restriction of scalars is exact, so the two constructions agree.  This file
makes that comparison explicit and then composes it with the checked
inhomogeneous/homogeneous cohomology comparison.
-/

namespace Submission.Tower.IntegralCoefficientSequence

open CategoryTheory

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Restriction of scalars along `ℤ → ZMod 3`. -/
noncomputable abbrev modThreeRestriction :
    ModuleCat (ZMod 3) ⥤ ModuleCat ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod 3))

/-- The standard inhomogeneous mod-three cochain complex, regarded as a
complex of `ℤ`-modules by restriction of scalars. -/
noncomputable abbrev restrictedModThreeComplex :
    CochainComplex (ModuleCat ℤ) ℕ :=
  ((modThreeRestriction).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (InhomogeneousCochains.complex 3 G)

/-- The pointwise `ℤ`-linear mod-three complex used in the coefficient
sequence is isomorphic to scalar restriction of the standard `ZMod 3`-linear
inhomogeneous complex. -/
noncomputable def modThreeComplexRestrictionIso :
    modThreeComplex G ≅ restrictedModThreeComplex G := by
  let KZ := modThreeComplex G
  let KR := restrictedModThreeComplex G
  let ecomp : ∀ i, KZ.X i ≅ KR.X i := fun i =>
    let eadd :
        ((CategoryTheory.forget₂ (ModuleCat ℤ) AddCommGrpCat).obj
              (KZ.X i)) ≅
          ((CategoryTheory.forget₂ (ModuleCat ℤ) AddCommGrpCat).obj
              (KR.X i)) :=
      { hom := ConcreteCategory.ofHom (C := AddCommGrpCat)
          { toFun := fun x : KZ.X i => (show KR.X i from x)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        inv := ConcreteCategory.ofHom (C := AddCommGrpCat)
          { toFun := fun x : KR.X i => (show KZ.X i from x)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl }
    ModuleCat.isoMk eadd (by
      intro z
      apply AddCommGrpCat.ext
      intro x
      rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
      have ht := @Int.cast_smul_eq_zsmul ℤ (KR.X i) _ _
        (ModuleCat.isModule (KR.X i)) z (show KR.X i from x)
      have hs := @Int.cast_smul_eq_zsmul ℤ (KZ.X i) _ _
        (ModuleCat.isModule (KZ.X i)) z x
      exact ht.trans hs.symm)
  exact HomologicalComplex.Hom.isoOfComponents ecomp (by
    intro i j hij
    obtain rfl : i + 1 = j := by simpa using hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply InhomogeneousCochains.Cochain.ext 3 G
    intro x
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    dsimp only [ecomp, ModuleCat.isoMk_hom, ModuleCat.homMk]
    change (show InhomogeneousCochains.Cochain 3 G (i + 1) from
        (restrictedModThreeComplex G).d i (i + 1) f) x =
      (show InhomogeneousCochains.Cochain 3 G (i + 1) from
        (modThreeComplex G).d i (i + 1) f) x
    dsimp only [restrictedModThreeComplex, modThreeRestriction,
      CategoryTheory.Functor.mapHomologicalComplex,
      ModuleCat.restrictScalars, ModuleCat.RestrictScalars.map']
    dsimp only [modThreeComplex, CochainComplex.of_d]
    dsimp only [InhomogeneousCochains.complex]
    simp only [CochainComplex.of_d, ModuleCat.hom_ofHom]
    change InhomogeneousCochains.d 3 G i f x =
      InhomogeneousCochains.d 3 G i f x
    rfl)

/-- Taking cohomology commutes with restriction of scalars for the mod-three
inhomogeneous complex. -/
noncomputable def modThreeCohomologyRestrictionIso (n : ℕ) :
    ModThreeCohomology G n ≅
      (modThreeRestriction).obj
        ((InhomogeneousCochains.complex 3 G).homology n) :=
  HomologicalComplex.homologyMapIso
      (modThreeComplexRestrictionIso G) n ≪≫
    (HomologicalComplex.sc
      (K := InhomogeneousCochains.complex 3 G) n).mapHomologyIso
        modThreeRestriction

/-- The mod-three term of the integral Bockstein sequence has the same
underlying additive group as Mathlib's continuous cohomology. -/
noncomputable def modThreeCohomologyContinuousAddEquiv
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    (ModThreeCohomology G n : Type) ≃+
      (continuousCohomology n (trivialZModpRep 3 G) : Type) :=
  (modThreeCohomologyRestrictionIso G n).toLinearEquiv.toAddEquiv.trans
    (_root_.Submission.Tower.InhomogeneousHomogeneousIsoInternal.inhomogComplexHomology_cohomologyIso
      3 G n).toAddEquiv

/-- Cardinality form of the comparison, useful for finite-dimensional rank
arguments. -/
theorem natCard_modThreeCohomology_eq_continuous
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    Nat.card (ModThreeCohomology G n) =
      Nat.card (continuousCohomology n (trivialZModpRep 3 G)) :=
  Nat.card_congr (modThreeCohomologyContinuousAddEquiv G n).toEquiv

end Submission.Tower.IntegralCoefficientSequence
