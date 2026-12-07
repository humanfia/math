-- Adapted from the author’s own work on o008, commit c214f8d.
import Mathlib
import ChallengeDeps
import Submission.Lib.SequentialTelescope

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe v u r

namespace Submission.Obl.dsol_gen_bounded_above

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- Terms of the brutal lower truncation. -/
def brutalLowerX (a i : ℤ) : C := if a ≤ i then K.X i else 0

/-- Differentials of the brutal lower truncation. -/
def brutalLowerD (a i j : ℤ) : brutalLowerX K a i ⟶ brutalLowerX K a j := by
  dsimp [brutalLowerX]
  split_ifs <;> first | exact K.d i j | exact 0

/-- The brutal lower truncation. -/
def brutalLower (a : ℤ) : CochainComplex C ℤ where
  X := brutalLowerX K a
  d := brutalLowerD K a
  shape i j h := by
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;>
      simp [brutalLowerD, brutalLowerX, hi, hj, K.shape i j h]
  d_comp_d' i j k _ _ := by
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;> by_cases hk : a ≤ k <;>
      simp [brutalLowerD, brutalLowerX, hi, hj, hk]

/-- The inclusion of the brutal lower truncation. -/
def brutalLowerInclusion (a : ℤ) : brutalLower K a ⟶ K where
  f i := by
    change brutalLowerX K a i ⟶ K.X i
    dsimp [brutalLowerX]
    split_ifs
    · exact 𝟙 _
    · exact 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j
    · simp [brutalLower, brutalLowerD, brutalLowerX, hi, hj]
    · omega
    · simp [brutalLower, brutalLowerD, brutalLowerX, hi, hj]
    · simp [brutalLower, brutalLowerD, brutalLowerX, hi, hj]

lemma brutalLowerInclusion_mono (a : ℤ) : Mono (brutalLowerInclusion K a) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : a ≤ i
  · simp [brutalLowerInclusion, brutalLower, brutalLowerX, hi]; infer_instance
  · have hz : IsZero ((brutalLower K a).X i) := by
      simpa [brutalLower, brutalLowerX, hi] using isZero_zero C
    exact hz.mono _

/-- The termwise identity between nested brutal lower truncations. -/
def brutalLowerMap {a b : ℤ} (h : b ≤ a) : brutalLower K a ⟶ brutalLower K b where
  f i := by
    change brutalLowerX K a i ⟶ brutalLowerX K b i
    dsimp [brutalLowerX]
    split_ifs <;> first | exact 𝟙 _ | exact 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hai : a ≤ i <;> by_cases haj : a ≤ j <;>
      by_cases hbi : b ≤ i <;> by_cases hbj : b ≤ j <;>
        first | omega | simp [brutalLower, brutalLowerD, brutalLowerX, hai, haj, hbi, hbj]

@[reassoc (attr := simp)]
lemma brutalLowerMap_inclusion {a b : ℤ} (h : b ≤ a) :
    brutalLowerMap K h ≫ brutalLowerInclusion K b = brutalLowerInclusion K a := by
  ext i
  by_cases hai : a ≤ i <;> by_cases hbi : b ≤ i
  · simp [brutalLowerMap, brutalLowerInclusion, brutalLower, brutalLowerX, hai, hbi]
  · omega
  · simp [brutalLowerMap, brutalLowerInclusion, brutalLower, brutalLowerX, hai, hbi]
  · simp [brutalLowerMap, brutalLowerInclusion, brutalLower, brutalLowerX, hai, hbi]

lemma brutalLowerMap_mono {a b : ℤ} (h : b ≤ a) : Mono (brutalLowerMap K h) := by
  have := brutalLowerInclusion_mono K a
  rw [← brutalLowerMap_inclusion K h] at this
  exact mono_of_mono _ (brutalLowerInclusion K b)

local instance (a : ℤ) : Mono (brutalLowerInclusion K a) := brutalLowerInclusion_mono K a

lemma brutalLowerInclusion_isIso_f (a i : ℤ) (hi : a ≤ i) :
    IsIso ((brutalLowerInclusion K a).f i) := by
  simp [brutalLowerInclusion, brutalLower, brutalLowerX, hi]; infer_instance

/-- The increasing sequence of brutal lower truncations. -/
def brutalLowerSequence : ℕ ⥤ CochainComplex C ℤ where
  obj n := brutalLower K (-(n : ℤ))
  map f := brutalLowerMap K (by have := leOfHom f; omega)
  map_id n := by
    apply (cancel_mono (brutalLowerInclusion K (-(n : ℤ)))).1
    simp
  map_comp {n m p} f g := by
    apply (cancel_mono (brutalLowerInclusion K (-(p : ℤ)))).1
    simp

/-- The canonical cocone of brutal lower truncations. -/
def brutalLowerCocone : Cocone (brutalLowerSequence K) where
  pt := K
  ι :=
    { app n := brutalLowerInclusion K (-(n : ℤ))
      naturality n m f := by
        exact (brutalLowerMap_inclusion K
          (show -(m : ℤ) ≤ -(n : ℤ) by have := leOfHom f; omega)).trans
            (comp_id _).symm }

/-- Brutal lower truncations have the original complex as their degreewise colimit. -/
def brutalLowerIsColimit : IsColimit (brutalLowerCocone K) := by
  apply HomologicalComplex.isColimitOfEval
  intro i
  let E := HomologicalComplex.eval C (.up ℤ) i
  let F := brutalLowerSequence K ⋙ E
  let n := (-i).toNat + 1
  have hn : -(n : ℤ) ≤ i := by dsimp [n]; omega
  have hι (m : ℕ) (hm : n ≤ m) :
      IsIso ((brutalLowerInclusion K (-(m : ℤ))).f i) :=
    brutalLowerInclusion_isIso_f K _ i (by omega)
  have hF : F.IsEventuallyConstantFrom n := by
    intro m f
    have hm : n ≤ m := leOfHom f
    have hi := hι n le_rfl
    have hj := hι m hm
    have he : F.map f ≫ (brutalLowerInclusion K (-(m : ℤ))).f i =
        (brutalLowerInclusion K (-(n : ℤ))).f i := by
      change (brutalLowerMap K (show -(m : ℤ) ≤ -(n : ℤ) by omega)).f i ≫ _ = _
      exact congrArg (fun f => f.f i) (brutalLowerMap_inclusion K
        (show -(m : ℤ) ≤ -(n : ℤ) by omega))
    have : IsIso (F.map f ≫ (brutalLowerInclusion K (-(m : ℤ))).f i) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_right (F.map f) ((brutalLowerInclusion K (-(m : ℤ))).f i)
  have : IsIso ((E.mapCocone (brutalLowerCocone K)).ι.app n) := hι n le_rfl
  exact hF.isColimitOfIsIso _

/-- A localizing property containing all brutal lower truncations contains the complex. -/
lemma prop_of_brutalLower [HasDerivedCategory.{r} C]
    [IsGrothendieckAbelian.{0} C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (hP : ∀ n : ℕ, P (DerivedCategory.Q.obj (brutalLower K (-(n : ℤ))))) :
    P (DerivedCategory.Q.obj K) := by
  have : HasColimitsOfSize.{0, 0} C := IsGrothendieckAbelian.hasColimits C
  have : HasCoproducts.{0} C := fun I => HasColimitsOfSize.has_colimits_of_shape (Discrete I)
  have : HasCoproductsOfShape ℕ C := HasColimitsOfSize.has_colimits_of_shape (Discrete ℕ)
  have : AB4OfSize.{0} C := IsGrothendieckAbelian.ab4OfSize C
  exact Submission.Lib.SequentialTelescope.prop_derived_sequential_colimit P
    (brutalLowerSequence K) (brutalLowerIsColimit K) hP

/-- The projection of a brutal lower truncation onto its first term. -/
def brutalLowerProjection (a : ℤ) :
    brutalLower K a ⟶ (HomologicalComplex.single C (.up ℤ) a).obj (K.X a) :=
  HomologicalComplex.mkHomToSingle ((brutalLowerInclusion K a).f a) (fun i hi => by
    have hi' : ¬ a ≤ i := by change i + 1 = a at hi; omega
    have hz : IsZero ((brutalLower K a).X i) := by
      simpa [brutalLower, brutalLowerX, hi'] using isZero_zero C
    exact hz.eq_of_src _ _)

lemma brutalLowerProjection_isIso_f (a : ℤ) :
    IsIso ((brutalLowerProjection K a).f a) := by
  dsimp only [brutalLowerProjection]
  rw [HomologicalComplex.mkHomToSingle_f]
  have := brutalLowerInclusion_isIso_f K a a le_rfl
  infer_instance

lemma brutalLowerMap_isIso_f {a b : ℤ} (h : b ≤ a) (i : ℤ)
    (hi : a ≤ i ↔ b ≤ i) : IsIso ((brutalLowerMap K h).f i) := by
  by_cases ha : a ≤ i
  · have hb := hi.mp ha
    simp [brutalLowerMap, brutalLower, brutalLowerX, ha, hb]; infer_instance
  · have hb : ¬ b ≤ i := fun hbi => ha (hi.mpr hbi)
    have hs : IsZero ((brutalLower K a).X i) := by
      simpa [brutalLower, brutalLowerX, ha] using isZero_zero C
    have ht : IsZero ((brutalLower K b).X i) := by
      simpa [brutalLower, brutalLowerX, hb] using isZero_zero C
    exact isIso_of_source_target_iso_zero _ (hs.iso (isZero_zero C)) (ht.iso (isZero_zero C))

/-- The finite filtration step of brutal truncations. -/
def brutalLowerSES (a : ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (brutalLowerMap K (show a ≤ a + 1 by omega)) (brutalLowerProjection K a)
    (by
      apply HomologicalComplex.Hom.ext
      funext i
      by_cases hi : i = a
      · subst i
        have hz : IsZero ((brutalLower K (a + 1)).X a) := by
          simp only [brutalLower, brutalLowerX, show ¬a + 1 ≤ a by omega, ite_false]
          exact isZero_zero C
        exact hz.eq_of_src _ _
      · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) a (K.X a) i hi).eq_of_tgt _ _)

lemma brutalLowerSES_shortExact (a : ℤ) : (brutalLowerSES K a).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  let S := (brutalLowerSES K a).map (HomologicalComplex.eval C (.up ℤ) i)
  change S.ShortExact
  by_cases hi : i = a
  · subst i
    have hz : IsZero S.X₁ := by
      change IsZero ((brutalLower K (a + 1)).X a)
      simp only [brutalLower, brutalLowerX, show ¬a + 1 ≤ a by omega, ite_false]
      exact isZero_zero C
    have : Mono S.f := hz.mono _
    have : IsIso S.g := brutalLowerProjection_isIso_f K a
    exact { exact := (S.exact_iff_mono (hz.eq_of_src _ _)).2 inferInstance }
  · have hz : IsZero S.X₃ :=
      HomologicalComplex.isZero_single_obj_X (.up ℤ) a (K.X a) i hi
    have : IsIso S.f := brutalLowerMap_isIso_f K (show a ≤ a + 1 by omega) i (by omega)
    have : Epi S.g := hz.epi _
    exact { exact := (S.exact_iff_epi (hz.eq_of_tgt _ _)).2 inferInstance }

lemma brutalLower_isStrictlyGE (a : ℤ) : (brutalLower K a).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  simpa [brutalLower, brutalLowerX, show ¬ a ≤ i by omega] using isZero_zero C

lemma brutalLower_isStrictlyLE (a b : ℤ) [K.IsStrictlyLE b] :
    (brutalLower K a).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases hai : a ≤ i
  · simpa [brutalLower, brutalLowerX, hai] using K.isZero_of_isStrictlyLE b i hi
  · simpa [brutalLower, brutalLowerX, hai] using isZero_zero C

lemma brutalLower_isZero (a b : ℤ) [K.IsStrictlyLE b] (h : b < a) :
    IsZero (brutalLower K a) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext i
  have hz : IsZero ((brutalLower K a).X i) := by
    by_cases hi : a ≤ i
    · simpa [brutalLower, brutalLowerX, hi] using K.isZero_of_isStrictlyLE b i (by omega)
    · simpa [brutalLower, brutalLowerX, hi] using isZero_zero C
  exact hz.eq_of_src _ _

/-- A triangulated property containing the terms of a bounded-above complex contains all
of its finite brutal lower truncations. -/
lemma prop_brutalLower [HasDerivedCategory.{r} C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (b : ℤ) [K.IsStrictlyLE b]
    (hTerms : ∀ i, P ((DerivedCategory.singleFunctor C 0).obj (K.X i))) (a : ℤ) :
    P (DerivedCategory.Q.obj (brutalLower K a)) := by
  have hZero (a : ℤ) (ha : b < a) : P (DerivedCategory.Q.obj (brutalLower K a)) :=
    P.prop_of_isZero (DerivedCategory.Q.map_isZero (brutalLower_isZero K a b ha))
  have hSingle (i : ℤ) : P ((DerivedCategory.singleFunctor C i).obj (K.X i)) :=
    P.prop_of_iso (((DerivedCategory.singleFunctors C).shiftIso (-i) i 0 (by omega)).app (K.X i))
      (P.le_shift (-i) _ (hTerms i))
  have hWidth (n : ℕ) : P (DerivedCategory.Q.obj (brutalLower K (b + 1 - (n : ℤ)))) := by
    induction n with
    | zero => simpa using hZero (b + 1) (by omega)
    | succ n ih =>
      let a : ℤ := b + 1 - ((n + 1 : ℕ) : ℤ)
      have he : a + 1 = b + 1 - (n : ℤ) := by dsimp [a]; omega
      rw [← he] at ih
      exact P.ext_of_isTriangulatedClosed₂ _
        (DerivedCategory.triangleOfSES_distinguished (brutalLowerSES_shortExact K a)) ih (hSingle a)
  by_cases ha : a ≤ b + 1
  · have he : b + 1 - (((b + 1 - a).toNat : ℕ) : ℤ) = a := by omega
    simpa only [he] using hWidth (b + 1 - a).toNat
  · exact hZero a (by omega)

/-- Termwise bounded-above generation in the derived category of any Grothendieck abelian
category. -/
lemma boundedAbove_generation [HasDerivedCategory.{r} C] [IsGrothendieckAbelian.{0} C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] (b : ℤ) [K.IsStrictlyLE b]
    (hTerms : ∀ i, P ((DerivedCategory.singleFunctor C 0).obj (K.X i))) :
    P (DerivedCategory.Q.obj K) :=
  prop_of_brutalLower K P (fun _n => prop_brutalLower K P b hTerms _)

end Submission.Obl.dsol_gen_bounded_above


theorem Submission.dsol_gen_bounded_above :
    ∀ P : CategoryTheory.ObjectProperty LightCondensed.Solid.DLightCondAb,
      CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms P →
      CategoryTheory.ObjectProperty.IsTriangulated P →
      (∀ J : Type, CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape P
        (CategoryTheory.Discrete J)) →
      ∀ (K : CochainComplex LightCondAb ℤ) (b : ℤ), CochainComplex.IsStrictlyLE K b →
        (∀ n : ℤ, P ((DerivedCategory.singleFunctor LightCondAb 0).obj (K.X n))) →
          P (DerivedCategory.Q.obj K) := by
  intro P hIso hTri hCoprod K b hK hTerms
  have := hCoprod ℕ
  have := hK
  exact Submission.Obl.dsol_gen_bounded_above.boundedAbove_generation K P b hTerms
