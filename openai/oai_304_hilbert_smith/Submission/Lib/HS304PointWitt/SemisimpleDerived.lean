-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Mathlib

/-!
# Derived categories in which every object is injective

Let `C` be an abelian category in which every object is injective (for instance
sheaves of real vector spaces on a point). Then there are no nonzero morphisms
from an object `≥ a` to a bounded below object `≤ b` when `b < a`. If moreover an
object `P` admits a nonzero morphism to every nonzero object, then morphisms from
the shifted single complex `P[-m]` detect the `m`-th cohomology of every bounded
below object.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PointWitt

namespace SemisimpleDerived

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- No morphisms from `≥ a` to a bounded below `≤ b` object when `b < a`. -/
theorem hom_eq_zero_of_isGE_of_isLE (hinj : ∀ X : C, Injective X) {X Y : DerivedCategory C}
    (a b c : ℤ) (hab : b < a) [X.IsGE a] [Y.IsGE c] [Y.IsLE b] (f : X ⟶ Y) : f = 0 := by
  obtain ⟨L, _, _, ⟨eY⟩⟩ := Y.exists_iso_Q_obj_of_isGE_of_isLE c b
  obtain ⟨K, _, ⟨eX⟩⟩ := X.exists_iso_Q_obj_of_isGE a
  have : ∀ n, Injective (L.X n) := fun n => hinj _
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L c
  suffices h : ∀ g : Q.obj K ⟶ Q.obj L, g = 0 by
    have h' := h (eX.inv ≫ f ≫ eY.hom)
    rw [← cancel_epi eX.inv, ← cancel_mono eY.hom]
    simpa only [comp_zero, zero_comp, Category.assoc] using h'
  intro g
  let e := quotientCompQhIso C
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj K) L).2 (e.hom.app K ≫ g ≫ e.inv.app L)
  obtain ⟨g'', rfl⟩ := (HomotopyCategory.quotient C _).map_surjective g'
  have hz : g'' = 0 := by
    ext n
    by_cases hn : n < a
    · exact (K.isZero_of_isStrictlyGE a n hn).eq_of_src _ _
    · exact (L.isZero_of_isStrictlyLE b n (by omega)).eq_of_tgt _ _
  subst hz
  rw [Functor.map_zero, Functor.map_zero] at hg'
  rw [← cancel_epi (e.hom.app K), ← cancel_mono (e.inv.app L)]
  simpa only [Category.assoc, comp_zero, zero_comp] using hg'.symm

/-- Morphisms from `P[-m]` detect the `m`-th cohomology of a bounded below object. -/
theorem isZero_homology_of_hom_eq_zero (hinj : ∀ X : C, Injective X) (P : C)
    (hP : ∀ H : C, ¬ IsZero H → ∃ φ : P ⟶ H, φ ≠ 0)
    (X : DerivedCategory C) (c m : ℤ) [X.IsGE c]
    (h : ∀ f : (singleFunctor C m).obj P ⟶ X, f = 0) :
    IsZero ((homologyFunctor C m).obj X) := by
  by_contra hne
  let t := DerivedCategory.TStructure.t (C := C)
  let T1 := (t.triangleLTGE (m + 1)).obj X
  have hT1 : T1 ∈ distTriang _ := t.triangleLTGE_distinguished (m + 1) X
  let X' := (t.truncLT (m + 1)).obj X
  let T2 := (t.triangleLTGE m).obj X'
  have hT2 : T2 ∈ distTriang _ := t.triangleLTGE_distinguished m X'
  let Z := (t.truncGE m).obj X'
  have hX'le : t.IsLE X' m := by dsimp [X']; infer_instance
  have hZle : t.IsLE Z m := by dsimp [Z]; infer_instance
  have hZge : t.IsGE Z m := by dsimp [Z]; infer_instance
  -- the cohomology of `X'` in degree `m` is nonzero
  have h1 : ¬ IsZero ((homologyFunctor C m).obj X') := by
    intro hz
    apply hne
    have hex := (homologyFunctor C m).map_distinguished_exact T1 hT1
    have h3 : IsZero ((homologyFunctor C m).obj T1.obj₃) := by
      have : t.IsGE T1.obj₃ (m + 1) := by dsimp [T1]; infer_instance
      exact DerivedCategory.isZero_of_isGE T1.obj₃ (m + 1) m (by omega)
    exact @IsZero.of_epi _ _ _ _ _ ((homologyFunctor C m).map T1.mor₁)
      (hex.epi_f (h3.eq_of_tgt _ _)) hz
  -- hence so is the cohomology of `Z` in degree `m`
  have h2 : ¬ IsZero ((homologyFunctor C m).obj Z) := by
    intro hz
    apply h1
    have hex := (homologyFunctor C m).map_distinguished_exact T2 hT2
    have h0 : IsZero ((homologyFunctor C m).obj T2.obj₁) := by
      have : t.IsLE T2.obj₁ (m - 1) := by dsimp [T2]; infer_instance
      exact DerivedCategory.isZero_of_isLE T2.obj₁ (m - 1) m (by omega)
    exact @IsZero.of_mono _ _ _ _ _ ((homologyFunctor C m).map T2.mor₂)
      (hex.mono_g (h0.eq_of_src _ _)) hz
  obtain ⟨H', ⟨eZ⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Z m
  have hH' : ¬ IsZero H' := fun hz => h2 (hz.of_iso
    ((homologyFunctor C m).mapIso eZ ≪≫ (singleFunctorCompHomologyFunctorIso C m).app H'))
  obtain ⟨φ, hφ⟩ := hP H' hH'
  let s : (singleFunctor C m).obj P ⟶ Z := (singleFunctor C m).map φ ≫ eZ.inv
  have hs : s ≠ 0 := by
    intro h0
    apply hφ
    apply (singleFunctor C m).map_injective
    rw [Functor.map_zero]
    simpa [s] using congrArg (· ≫ eZ.hom) h0
  -- lift `s` along `X' ⟶ Z`
  have hX'ge : t.IsGE X' c := by dsimp [X']; infer_instance
  have hlift : s ≫ T2.mor₃ = 0 := by
    have : t.IsLE (T2.obj₁⟦(1 : ℤ)⟧) (m - 2) := t.isLE_shift T2.obj₁ (m - 1) 1 (m - 2) (by omega)
    have : t.IsGE T2.obj₁ c := by
      change t.IsGE ((t.truncLT m).obj X') c
      infer_instance
    have : t.IsGE (T2.obj₁⟦(1 : ℤ)⟧) (c - 1) := t.isGE_shift T2.obj₁ c 1 (c - 1) (by omega)
    exact hom_eq_zero_of_isGE_of_isLE hinj m (m - 2) (c - 1) (by omega) _
  obtain ⟨s', hs'⟩ := Triangle.coyoneda_exact₃ T2 hT2 s hlift
  -- the composite to `X` is nonzero
  have hcomp := h (s' ≫ T1.mor₁)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT1) s' hcomp
  have hg0 : g = 0 := by
    have : t.IsGE T1.obj₃ (m + 1) := by dsimp [T1]; infer_instance
    have : t.IsGE T1.invRotate.obj₁ (m + 2) := by
      change t.IsGE (T1.obj₃⟦(-1 : ℤ)⟧) (m + 2)
      exact t.isGE_shift T1.obj₃ (m + 1) (-1) (m + 2) (by omega)
    exact t.zero g m (m + 2) (by omega)
  have hs'0 : s' = 0 := by rw [hg, hg0, zero_comp]; rfl
  apply hs
  rw [hs', hs'0, zero_comp]
  rfl

end SemisimpleDerived

end Submission.Lib.HS304PointWitt
