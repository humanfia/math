-- Adapted from the author’s own work on o008, commit 0f91894.
import Mathlib
import ChallengeDeps
import Submission.Lib.SequentialTelescope
import Submission.Lib.ExactColimitHomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe v u r

namespace Submission.Obl.dsol_gen_from_bounded_above

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

local instance (n : ℤ) : Mono (K.ιTruncLE n) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE n)))

/-- Inclusion of one good upper truncation in a later one. -/
def goodTruncationMap {n m : ℤ} (h : n ≤ m) : K.truncLE n ⟶ K.truncLE m := by
  have := (K.truncLE n).isStrictlyLE_of_le n m h
  exact inv ((K.truncLE n).ιTruncLE m) ≫ CochainComplex.truncLEMap (K.ιTruncLE n) m

@[reassoc (attr := simp)]
lemma goodTruncationMap_ι {n m : ℤ} (h : n ≤ m) :
    goodTruncationMap K h ≫ K.ιTruncLE m = K.ιTruncLE n := by
  have := (K.truncLE n).isStrictlyLE_of_le n m h
  simp only [goodTruncationMap, assoc, CochainComplex.ιTruncLE_naturality,
    IsIso.inv_hom_id_assoc]

/-- The sequence of good upper truncations. -/
def goodTruncationSequence : ℕ ⥤ CochainComplex C ℤ where
  obj n := K.truncLE n
  map f := goodTruncationMap K (by exact_mod_cast leOfHom f)
  map_id n := by
    apply (cancel_mono (K.ιTruncLE n)).1
    simp
  map_comp {n m p} f g := by
    apply (cancel_mono (K.ιTruncLE (p : ℤ))).1
    simp

/-- The canonical cocone of good upper truncations. -/
def goodTruncationCocone : Cocone (goodTruncationSequence K) where
  pt := K
  ι :=
    { app n := K.ιTruncLE n
      naturality n m f := by
        exact (goodTruncationMap_ι K (show (n : ℤ) ≤ m by exact_mod_cast leOfHom f)).trans
          (comp_id (K.ιTruncLE n)).symm }

variable [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]

/-- Good upper truncations converge on homology, including their canonical maps. -/
def goodTruncationHomologyIsColimit (q : ℤ) :
    IsColimit ((HomologicalComplex.homologyFunctor C (.up ℤ) q).mapCocone
      (goodTruncationCocone K)) := by
  let F := goodTruncationSequence K ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) q
  let n := q.toNat + 1
  have hn : q ≤ (n : ℤ) := by dsimp [n]; omega
  have hι (m : ℕ) (hm : n ≤ m) :
      IsIso (HomologicalComplex.homologyMap (K.ιTruncLE m) q) := by
    have := K.quasiIsoAt_ιTruncLE m q (by omega)
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  have hF : F.IsEventuallyConstantFrom n := by
    intro m f
    have hm : n ≤ m := leOfHom f
    have hi := hι n le_rfl
    have hj := hι m hm
    have he : F.map f ≫ HomologicalComplex.homologyMap (K.ιTruncLE m) q =
        HomologicalComplex.homologyMap (K.ιTruncLE n) q := by
      change HomologicalComplex.homologyMap
        (goodTruncationMap K (show (n : ℤ) ≤ m by exact_mod_cast hm)) q ≫ _ = _
      rw [← HomologicalComplex.homologyMap_comp, goodTruncationMap_ι]
    have : IsIso (F.map f ≫ HomologicalComplex.homologyMap (K.ιTruncLE m) q) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_right (F.map f)
      (HomologicalComplex.homologyMap (K.ιTruncLE m) q)
  have : IsIso (((HomologicalComplex.homologyFunctor C (.up ℤ) q).mapCocone
      (goodTruncationCocone K)).ι.app n) := by
    change IsIso (HomologicalComplex.homologyMap (K.ιTruncLE n) q)
    exact hι n le_rfl
  exact hF.isColimitOfIsIso _

/-- The comparison from the colimit of good upper truncations is a quasi-isomorphism. -/
lemma goodTruncationComparison_quasiIso :
    QuasiIso (colimit.desc (goodTruncationSequence K) (goodTruncationCocone K)) := by
  constructor
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) q
  let h₁ := Submission.Lib.ExactColimitHomology.isColimitHomologyMapCocone
    (colimit.isColimit (goodTruncationSequence K)) q
  let h₂ := goodTruncationHomologyIsColimit K q
  have he : H.map (colimit.desc (goodTruncationSequence K) (goodTruncationCocone K)) =
      (h₁.coconePointUniqueUpToIso h₂).hom := by
    apply h₁.hom_ext
    intro n
    change H.map (colimit.ι (goodTruncationSequence K) n) ≫
      H.map (colimit.desc (goodTruncationSequence K) (goodTruncationCocone K)) =
      H.map (colimit.ι (goodTruncationSequence K) n) ≫ (h₁.coconePointUniqueUpToIso h₂).hom
    calc
      _ = H.map ((goodTruncationCocone K).ι.app n) := by
        rw [← H.map_comp, colimit.ι_desc]
      _ = _ := (IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ n).symm
  change IsIso (H.map (colimit.desc (goodTruncationSequence K) (goodTruncationCocone K)))
  rw [he]
  infer_instance

/-- A localizing property containing all bounded-above complexes contains the entire
unbounded derived category of a Grothendieck abelian category. -/
lemma derivedGeneration_of_boundedAbove [HasDerivedCategory.{r} C]
    [IsGrothendieckAbelian.{0} C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (hP : ∀ (K : CochainComplex C ℤ) (b : ℤ), K.IsStrictlyLE b →
      P (DerivedCategory.Q.obj K)) : P = ⊤ := by
  have : HasColimitsOfSize.{0, 0} C := IsGrothendieckAbelian.hasColimits C
  have : HasCoproducts.{0} C := fun I => HasColimitsOfSize.has_colimits_of_shape (Discrete I)
  have : HasCoproductsOfShape ℕ C := HasColimitsOfSize.has_colimits_of_shape (Discrete ℕ)
  have : AB4OfSize.{0} C := IsGrothendieckAbelian.ab4OfSize C
  rw [eq_top_iff]
  intro X _
  let K := DerivedCategory.Q.objPreimage X
  have hseq : P (DerivedCategory.Q.obj (colimit (goodTruncationSequence K))) :=
    Submission.Lib.SequentialTelescope.prop_derived_sequential_colimit P
      (goodTruncationSequence K) (colimit.isColimit _)
      (fun n => hP (K.truncLE n) n inferInstance)
  have := goodTruncationComparison_quasiIso K
  exact P.prop_of_iso
    (asIso (DerivedCategory.Q.map
      (colimit.desc (goodTruncationSequence K) (goodTruncationCocone K))) ≪≫
      DerivedCategory.Q.objObjPreimageIso X) hseq

end Submission.Obl.dsol_gen_from_bounded_above


theorem Submission.dsol_gen_from_bounded_above :
    ∀ P : CategoryTheory.ObjectProperty LightCondensed.Solid.DLightCondAb,
      CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms P →
      CategoryTheory.ObjectProperty.IsTriangulated P →
      (∀ J : Type, CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape P
        (CategoryTheory.Discrete J)) →
      (∀ (K : CochainComplex LightCondAb ℤ) (b : ℤ),
        CochainComplex.IsStrictlyLE K b → P (DerivedCategory.Q.obj K)) → P = ⊤ := by
  intro P hIso hTri hCoprod hBounded
  have := hCoprod ℕ
  exact Submission.Obl.dsol_gen_from_bounded_above.derivedGeneration_of_boundedAbove P hBounded
