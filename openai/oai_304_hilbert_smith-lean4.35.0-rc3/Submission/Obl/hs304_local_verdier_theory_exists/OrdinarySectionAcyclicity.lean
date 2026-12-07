-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/OrdinarySectionAcyclicity.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.GlobalPrimitives
import Mathlib.CategoryTheory.Abelian.Exact
import Submission.Lib.HS304SheafCharacters.QuasiIsoExtensionClass
import Submission.Lib.HS304SheafCharacters.SheafProductSections

/-! Unbounded flabby acyclicity for ordinary sections and actual direct image. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The actual sections of a real sheaf on an open set. -/
abbrev ordinarySectionsFunctor (X : TopCat.{0}) (U : Opens X) :
    RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op U)

local instance ordinarySectionsAdditive (X : TopCat.{0}) (U : Opens X) :
    (ordinarySectionsFunctor X U).Additive where
  map_add := rfl

local instance ordinaryPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

local instance ordinaryPresheafForgetAdditive (X : TopCat.{0}) :
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).Additive where
  map_add := rfl

variable {X : TopCat.{0}} [LocallyCompactSpace X] [SecondCountableTopology X]

/-- The global primitive theorem is exactness of the actual ordinary
section complex above the finite-dimensional bound. -/
theorem ordinarySections_complex_exactAt
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (q : ℤ) (hq : (N : ℤ) + 1 < q) (U : Opens X) :
    (((ordinarySectionsFunctor X U).mapHomologicalComplex (.up ℤ)).obj I).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff' _ (q - 1) q (q + 1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  exact fun s hs => global_primitive_finiteDimension I N φ hφ hinj hfl hex q hq U s hs

/-- Ordinary sections preserve acyclicity of ANY Z-indexed flabby
complex. Shifting the finite-dimensional primitive bound removes all degree bounds.
This is the ordinary-section version of x0609's 09:12 shift observation. -/
theorem ordinarySections_map_acyclic
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (hI : I.Acyclic) (U : Opens X) :
    (((ordinarySectionsFunctor X U).mapHomologicalComplex (.up ℤ)).obj I).Acyclic := by
  let F := (ordinarySectionsFunctor X U).mapHomologicalComplex (.up ℤ)
  intro r
  let q : ℤ := (N : ℤ) + 2
  let a : ℤ := r - q
  have hfl' : ∀ i : ℤ, ((I⟦a⟧).X i).IsFlasque := by
    intro i
    change (I.X (i + a)).IsFlasque
    exact hfl (i + a)
  have hI' : (I⟦a⟧).Acyclic := by
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hI (a + i)).isZero_homology.of_iso
      (((HomologicalComplex.homologyFunctor (RealSheaf X) (.up ℤ) 0).shiftIso
        a i (a + i) rfl).app I)
  have hq : (F.obj (I⟦a⟧)).ExactAt q :=
    ordinarySections_complex_exactAt N φ hφ hinj (I⟦a⟧) hfl'
      (fun i _ => hI' i) q (by dsimp [q]; omega) U
  let e₁ := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) q).mapIso
    ((F.commShiftIso a).app I)
  let e₂ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (.up ℤ) 0).shiftIso
    a q r (by dsimp [a]; omega)).app (F.obj I)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (hq.isZero_homology.of_iso (e₁ ≪≫ e₂).symm)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Exactness on actual sections of every open implies sheaf-complex exactness. -/
theorem sheafComplex_exactAt_of_sections
    (I : CochainComplex (RealSheaf X) ℤ) (r : ℤ)
    (h : ∀ U : Opens X,
      (((ordinarySectionsFunctor X U).mapHomologicalComplex (.up ℤ)).obj I).ExactAt r) :
    I.ExactAt r := by
  let S := I.sc' (r - 1) r (r + 1)
  rw [HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)]
  let F := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  letI : F.Additive := ordinaryPresheafForgetAdditive X
  apply F.reflects_exact_of_faithful S
  rw [ShortComplex.exact_iff_isZero_homology]
  apply Functor.isZero
  intro U
  let E := (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℝ)).obj U
  have hU : ((S.map F).map E).Exact :=
    (HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)).mp (h U.unop)
  exact ((ShortComplex.exact_iff_isZero_homology _).mp hU).of_iso
    ((S.map F).mapHomologyIso E).symm

/-- Ordinary direct image along any continuous map preserves acyclicity
of arbitrary flabby complexes on the finite-dimensional source. -/
theorem pushforward_complex_acyclic
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    {Y : TopCat.{0}} (f : X ⟶ Y)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (hI : I.Acyclic) :
    ((((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapHomologicalComplex
      (.up ℤ)).obj I)).Acyclic := by
  intro r
  apply sheafComplex_exactAt_of_sections
  intro U
  exact ordinarySections_map_acyclic N φ hφ hinj I hfl hI ((Opens.map f).obj U) r

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
-- Adapted from this LOT tree, o164, session x0609, d26ea03f58e5c0d6100ef0096b3420323e028436,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/FlabbyComplex.lean.
theorem ordinary_flabby_biprod (F G : RealSheaf X)
    [F.IsFlasque] [G.IsFlasque] : (F ⊞ G).IsFlasque := by
  let H : Bool → RealSheaf X := fun b => if b then G else F
  letI : TopCat.Sheaf.IsFlasque (∏ᶜ H) :=
    Submission.Lib.HS304SheafCharacters.sheafProduct_isFlasque H (by
      intro b
      cases b <;> dsimp [H] <;> infer_instance)
  let i : F ⊞ G ⟶ ∏ᶜ H := Pi.lift (fun b => match b with
    | false => biprod.fst
    | true => biprod.snd)
  let r : ∏ᶜ H ⟶ F ⊞ G := biprod.lift (Pi.π H false) (Pi.π H true)
  exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
    ⟨i, r, by apply biprod.hom_ext <;> simp [i, r]⟩

/-- Actual ordinary direct image preserves all quasi-isomorphisms between
flabby complexes on a finite-dimensional source, with no term bounds. -/
theorem pushforward_complex_map_quasiIso
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    {Y : TopCat.{0}} (f : X ⟶ Y)
    {L M : CochainComplex (RealSheaf X) ℤ} (g : L ⟶ M) [QuasiIso g]
    (hL : ∀ n : ℤ, (L.X n).IsFlasque) (hM : ∀ n : ℤ, (M.X n).IsFlasque) :
    QuasiIso (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapHomologicalComplex
      (.up ℤ)).map g) := by
  have hfl := Submission.Lib.HS304SheafCharacters.mappingCone_terms_property
    TopCat.Sheaf.IsFlasque
    (fun e h => by
      letI := h
      exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
        ⟨e.inv, e.hom, e.inv_hom_id⟩)
    (fun A B hA hB => by
      letI := hA
      letI := hB
      exact ordinary_flabby_biprod A B) g hL hM
  have hc := pushforward_complex_acyclic N φ hφ hinj f (CochainComplex.mappingCone g) hfl
    ((Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic g).mp inferInstance)
  apply (Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic _).mpr
  intro n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((hc n).isZero_homology.of_iso
      ((HomologicalComplex.homologyFunctor (RealSheaf Y) (.up ℤ) n).mapIso
        (CochainComplex.mappingCone.mapHomologicalComplexIso g
          (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f))).symm)

end
end Submission.Obl.hs304_local_verdier_theory_exists
