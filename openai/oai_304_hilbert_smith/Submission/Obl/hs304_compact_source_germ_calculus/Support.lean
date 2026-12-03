import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Stalkwise support of actual derived sheaves

`StalkZero Z A z r` says that the stalk at `z` of the `r`-th cohomology sheaf of
`A : Ambient Z` vanishes; this is the condition used by
`HS304SphereWittInputs.openSupport`. We record its invariance under isomorphisms
and shifts, its behaviour along distinguished triangles, the vanishing criteria
for derived objects and sheaves, and the comparison of cohomology with an exact
functor.

The triangle lemma `stalkZero_of_distinguished₂` and the shift lemma are adapted
from session x0614 (o166, commit 4ad1f2c,
`Submission/Obl/hs304_concrete_character_measures/SupportTriangulated.lean`).
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

noncomputable section

local instance supportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- Vanishing of one stalk of one cohomology sheaf. -/
def StalkZero (Z : TopCat.{0}) (A : Ambient Z) (z : Z) (r : ℤ) : Prop :=
  IsZero (sheafStalk Z (cohomologySheaf Z A r) z)

/-- All cohomology stalks vanish outside `S`. -/
def SupportedIn (Z : TopCat.{0}) (A : Ambient Z) (S : Set Z) : Prop :=
  ∀ z : Z, z ∉ S → ∀ r : ℤ, StalkZero Z A z r

theorem StalkZero.of_iso {Z : TopCat.{0}} {A B : Ambient Z} (e : A ≅ B) {z : Z} {r : ℤ}
    (h : StalkZero Z A z r) : StalkZero Z B z r :=
  IsZero.of_iso h ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) Z).mapIso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf Z) r).mapIso e.symm)))

theorem stalkZero_of_isZero {Z : TopCat.{0}} {A : Ambient Z} (hA : IsZero A) (z : Z) (r : ℤ) :
    StalkZero Z A z r :=
  (TopCat.Sheaf.forget (ModuleCat ℝ) Z ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map_isZero
    ((DerivedCategory.Plus.homologyFunctor (RealSheaf Z) r).map_isZero hA)

theorem SupportedIn.of_iso {Z : TopCat.{0}} {A B : Ambient Z} (e : A ≅ B) {S : Set Z}
    (h : SupportedIn Z A S) : SupportedIn Z B S :=
  fun z hz r => (h z hz r).of_iso e

theorem SupportedIn.mono {Z : TopCat.{0}} {A : Ambient Z} {S S' : Set Z} (h : SupportedIn Z A S)
    (hS : S ⊆ S') : SupportedIn Z A S' :=
  fun z hz r => h z (fun h' => hz (hS h')) r

/-- In a distinguished triangle, a cohomology stalk of the middle object vanishes
when those of the outer objects do. -/
theorem stalkZero_of_distinguished₂ {Z : TopCat.{0}} (T : Triangle (Ambient Z))
    (hT : T ∈ distTriang (Ambient Z)) (z : Z) (r : ℤ)
    (h₁ : StalkZero Z T.obj₁ z r) (h₃ : StalkZero Z T.obj₃ z r) :
    StalkZero Z T.obj₂ z r := by
  have hex := (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) r).map_distinguished_exact
    T hT
  have hst := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1 hex z
  exact hst.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Cohomology sheaves of a shift are shifted cohomology sheaves. -/
def cohomologyShiftIso {Z : TopCat.{0}} (A : Ambient Z) (n r : ℤ) :
    cohomologySheaf Z (A⟦n⟧) r ≅ cohomologySheaf Z A (n + r) :=
  ((DerivedCategory.Plus.homologyFunctor (RealSheaf Z) 0).shiftIso n r (n + r) rfl).app A

theorem stalkZero_shift_iff {Z : TopCat.{0}} (A : Ambient Z) (n r : ℤ) (z : Z) :
    StalkZero Z (A⟦n⟧) z r ↔ StalkZero Z A z (n + r) := by
  have e := (TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).mapIso
    ((TopCat.Sheaf.forget (ModuleCat ℝ) Z).mapIso (cohomologyShiftIso A n r))
  exact ⟨fun h => IsZero.of_iso h e.symm, fun h => IsZero.of_iso h e⟩

theorem stalkZero_of_distinguished₃ {Z : TopCat.{0}} (T : Triangle (Ambient Z))
    (hT : T ∈ distTriang (Ambient Z)) (z : Z) (r : ℤ)
    (h₁ : StalkZero Z T.obj₁ z (1 + r)) (h₂ : StalkZero Z T.obj₂ z r) :
    StalkZero Z T.obj₃ z r :=
  stalkZero_of_distinguished₂ T.rotate (rot_of_distTriang _ hT) z r h₂
    ((stalkZero_shift_iff _ 1 r z).2 h₁)

theorem stalkZero_of_distinguished₁ {Z : TopCat.{0}} (T : Triangle (Ambient Z))
    (hT : T ∈ distTriang (Ambient Z)) (z : Z) (r : ℤ)
    (h₂ : StalkZero Z T.obj₂ z r) (h₃ : StalkZero Z T.obj₃ z (-1 + r)) :
    StalkZero Z T.obj₁ z r :=
  stalkZero_of_distinguished₂ T.invRotate (inv_rot_of_distTriang _ hT) z r
    ((stalkZero_shift_iff _ (-1) r z).2 h₃) h₂

theorem SupportedIn.shift {Z : TopCat.{0}} {A : Ambient Z} {S : Set Z} (h : SupportedIn Z A S)
    (n : ℤ) : SupportedIn Z (A⟦n⟧) S :=
  fun z hz r => (stalkZero_shift_iff A n r z).2 (h z hz (n + r))

theorem SupportedIn.of_distinguished₂ {Z : TopCat.{0}} (T : Triangle (Ambient Z))
    (hT : T ∈ distTriang (Ambient Z)) {S₁ S₃ : Set Z} (h₁ : SupportedIn Z T.obj₁ S₁)
    (h₃ : SupportedIn Z T.obj₃ S₃) : SupportedIn Z T.obj₂ (S₁ ∪ S₃) :=
  fun z hz r => stalkZero_of_distinguished₂ T hT z r (h₁ z (fun h => hz (Or.inl h)) r)
    (h₃ z (fun h => hz (Or.inr h)) r)

theorem SupportedIn.of_distinguished₃ {Z : TopCat.{0}} (T : Triangle (Ambient Z))
    (hT : T ∈ distTriang (Ambient Z)) {S₁ S₂ : Set Z} (h₁ : SupportedIn Z T.obj₁ S₁)
    (h₂ : SupportedIn Z T.obj₂ S₂) : SupportedIn Z T.obj₃ (S₁ ∪ S₂) :=
  fun z hz r => stalkZero_of_distinguished₃ T hT z r (h₁ z (fun h => hz (Or.inl h)) (1 + r))
    (h₂ z (fun h => hz (Or.inr h)) r)

/-- An object of the bounded-below derived category is zero when all its
cohomology objects vanish. -/
theorem plus_isZero_iff {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (A : DerivedCategory.Plus C) :
    IsZero A ↔ ∀ r : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj A) := by
  constructor
  · intro h r
    exact (DerivedCategory.Plus.homologyFunctor C r).map_isZero h
  · intro h
    have : IsIso (0 : A ⟶ 0) := by
      rw [DerivedCategory.Plus.isIso_iff]
      intro r
      exact ⟨⟨0, (h r).eq_of_src _ _, ((DerivedCategory.Plus.homologyFunctor C r).map_isZero
        (isZero_zero _)).eq_of_src _ _⟩⟩
    exact (isZero_zero _).of_iso (asIso (0 : A ⟶ 0))

/-- A sheaf of real vector spaces is zero when all its stalks vanish. -/
theorem sheaf_isZero_iff {Z : TopCat.{0}} (G : RealSheaf Z) :
    IsZero G ↔ ∀ z : Z, IsZero (sheafStalk Z G z) := by
  constructor
  · intro h z
    exact (TopCat.Sheaf.forget (ModuleCat ℝ) Z ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map_isZero h
  · intro h
    have : ∀ z : Z, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map
        ((TopCat.Sheaf.forget (ModuleCat ℝ) Z).map (0 : G ⟶ 0))) := by
      intro z
      exact ⟨⟨0, (h z).eq_of_src _ _, ((TopCat.Sheaf.forget (ModuleCat ℝ) Z ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩
    have : ∀ z : Z, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z).map
        (InducedCategory.Hom.hom (0 : G ⟶ 0))) := this
    have : IsIso (0 : G ⟶ 0) := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _
    exact (isZero_zero _).of_iso (asIso (0 : G ⟶ 0))

/-- A derived sheaf is zero exactly when all its cohomology stalks vanish. -/
theorem ambient_isZero_iff {Z : TopCat.{0}} (A : Ambient Z) :
    IsZero A ↔ ∀ (z : Z) (r : ℤ), StalkZero Z A z r := by
  rw [plus_isZero_iff]
  constructor
  · intro h z r
    exact (sheaf_isZero_iff _).1 (h r) z
  · intro h r
    exact (sheaf_isZero_iff _).2 (fun z => h z r)

section general

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Cohomology of the image of an actual bounded-below complex. -/
def plusHomologyQIso (L : CochainComplex.Plus C) (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor C r).obj (DerivedCategory.Plus.Q.obj L) ≅
      L.obj.homology r :=
  (DerivedCategory.homologyFunctor C r).mapIso ((DerivedCategory.Plus.QCompιIso C).app L) ≪≫
    (DerivedCategory.homologyFunctorFactors C r).app L.obj

/-- The chosen derived functor of an exact functor commutes with cohomology,
object by object. -/
def exactDerivedHomologyIso (A : DerivedCategory.Plus C) (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D r).obj (F.rightDerivedFunctorPlus.obj A) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C r).obj A) := by
  have : (DerivedCategory.Plus.Q (C := C)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso C)
  let K := (DerivedCategory.Plus.Q (C := C)).objPreimage A
  let e : DerivedCategory.Plus.Q.obj K ≅ A := (DerivedCategory.Plus.Q (C := C)).objObjPreimageIso A
  exact (DerivedCategory.Plus.homologyFunctor D r).mapIso (F.rightDerivedFunctorPlus.mapIso e.symm ≪≫
      ((Submission.Lib.HS304DerivedSheaves.exactDerivedFactors F).app K).symm) ≪≫
    plusHomologyQIso (F.mapCochainComplexPlus.obj K) r ≪≫
    (K.obj.sc r).mapHomologyIso F ≪≫
    F.mapIso ((plusHomologyQIso K r).symm ≪≫ (DerivedCategory.Plus.homologyFunctor C r).mapIso e)

end general

end

end Submission.Obl.hs304_compact_source_germ_calculus
