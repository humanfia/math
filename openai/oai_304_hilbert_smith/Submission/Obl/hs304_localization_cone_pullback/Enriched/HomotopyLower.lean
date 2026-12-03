-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/HomotopyLower.lean. Earlier source credits follow.
-- Written for o242 by session x1292 (= x1195, branch x1085).
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Homotopy
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Lower

/-!
# The lower square of the standard octahedron of complexes

For chain maps `f : X₁ ⟶ X₂`, `g : X₂ ⟶ X₃`, the sequence
`mappingCone (f ≫ g) ⟶ mappingCone g ⊞ X₁⟦1⟧ ⟶ X₂⟦1⟧` is degreewise split exact
with connecting map `-(g ≫ inr (f ≫ g))⟦1⟧'`. Hence the standard octahedron of the
homotopy category is bi-enriched: both of its squares are homotopy cartesian.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback.Enriched

open CategoryTheory Category Limits Pretriangulated Triangulated
open CochainComplex HomComplex mappingCone

namespace Chain

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {X₁ X₂ X₃ : CochainComplex C ℤ} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)

/-- The connecting morphism of the standard mapping cone triangle, with its
explicit source and target. -/
noncomputable def δc {K L : CochainComplex C ℤ} (φ : K ⟶ L) : mappingCone φ ⟶ K⟦(1 : ℤ)⟧ :=
  (triangle φ).mor₃

lemma triangle_mor₃_eq {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (triangle φ).mor₃ = δc φ := rfl

@[reassoc (attr := simp)]
lemma inl_v_δc_f {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + (-1) = q) :
    (inl φ).v p q hpq ≫ (δc φ).f q =
      -(K.shiftFunctorObjXIso 1 q p (by rw [← hpq, neg_add_cancel_right])).inv :=
  inl_v_triangle_mor₃_f φ p q hpq

@[reassoc (attr := simp)]
lemma inr_f_δc_f {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p : ℤ) :
    (inr φ).f p ≫ (δc φ).f p = 0 :=
  inr_f_triangle_mor₃_f φ p

/-- The map `mappingCone (f ≫ g) ⟶ mappingCone g` of the standard octahedron. -/
noncomputable abbrev coneMap₂ : mappingCone (f ≫ g) ⟶ mappingCone g :=
  map (f ≫ g) g f (𝟙 X₃) (by rw [comp_id])

@[reassoc (attr := simp)]
lemma inr_f_coneMap₂_f (n : ℤ) :
    (inr (f ≫ g)).f n ≫ (coneMap₂ f g).f n = (inr g).f n := by
  simp [coneMap₂, map]

@[reassoc (attr := simp)]
lemma inl_v_coneMap₂_f (p q : ℤ) (hpq : p + (-1) = q) :
    (inl (f ≫ g)).v p q hpq ≫ (coneMap₂ f g).f q = f.f p ≫ (inl g).v p q hpq := by
  simp [coneMap₂, map]

lemma coneMap₂_δc :
    coneMap₂ f g ≫ δc g = δc (f ≫ g) ≫ f⟦(1 : ℤ)⟧' :=
  ((triangleMap (f ≫ g) g f (𝟙 X₃) (by rw [comp_id])).comm₃).symm

/-- The short complex `mappingCone (f ≫ g) ⟶ mappingCone g ⊞ X₁⟦1⟧ ⟶ X₂⟦1⟧`. -/
noncomputable abbrev shortComplex₂ : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (biprod.lift (coneMap₂ f g) (δc (f ≫ g)))
    (biprod.desc (δc g) (-f⟦(1 : ℤ)⟧')) (by
      rw [biprod.lift_desc, Preadditive.comp_neg, coneMap₂_δc, add_neg_cancel])

lemma lift₂_f (n : ℤ) :
    (biprod.lift (coneMap₂ f g) (δc (f ≫ g)) :
        mappingCone (f ≫ g) ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n =
      (coneMap₂ f g).f n ≫ (biprod.inl : mappingCone g ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n +
        (δc (f ≫ g)).f n ≫
          (biprod.inr : X₁⟦(1 : ℤ)⟧ ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n := by
  rw [biprod.lift_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]

@[reassoc (attr := simp)]
lemma inl_desc₂_f (n : ℤ) :
    (biprod.inl : mappingCone g ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n ≫
      (biprod.desc (δc g) (-f⟦(1 : ℤ)⟧')).f n = (δc g).f n := by
  rw [← HomologicalComplex.comp_f, biprod.inl_desc]

@[reassoc (attr := simp)]
lemma inr_desc₂_f (n : ℤ) :
    (biprod.inr : X₁⟦(1 : ℤ)⟧ ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n ≫
      (biprod.desc (δc g) (-f⟦(1 : ℤ)⟧')).f n = -(f⟦(1 : ℤ)⟧').f n := by
  rw [← HomologicalComplex.comp_f, biprod.inr_desc, HomologicalComplex.neg_f_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The degreewise splitting of the lower square. -/
noncomputable def splitting₂ (n : ℤ) :
    ((shortComplex₂ f g).map (HomologicalComplex.eval C _ n)).Splitting where
  r := (biprod.fst : mappingCone g ⊞ X₁⟦(1 : ℤ)⟧ ⟶ _).f n ≫ (snd g).v n n (add_zero n) ≫
      (inr (f ≫ g)).f n -
    (biprod.snd : mappingCone g ⊞ X₁⟦(1 : ℤ)⟧ ⟶ _).f n ≫ (inl (f ≫ g)).v (n + 1) n (by omega)
  s := -(inl g).v (n + 1) n (by omega) ≫
    (biprod.inl : mappingCone g ⟶ mappingCone g ⊞ X₁⟦(1 : ℤ)⟧).f n
  f_r := by
    dsimp
    rw [lift₂_f]
    rw [ext_from_iff _ (n + 1) n rfl]
    constructor
    · simp
    · simp
  s_g := by
    dsimp
    simp
  id := by
    dsimp
    rw [HomologicalComplex.biprodX_ext_from_iff]
    constructor
    · rw [ext_from_iff _ (n + 1) n rfl]
      constructor
      · simp [lift₂_f]
      · simp [lift₂_f]
    · simp [lift₂_f]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The connecting map of the lower degreewise split sequence. -/
lemma homOfDegreewiseSplit₂_eq :
    homOfDegreewiseSplit (shortComplex₂ f g) (splitting₂ f g) =
      -(g ≫ inr (f ≫ g))⟦(1 : ℤ)⟧' := by
  ext n
  rw [homOfDegreewiseSplit_f]
  dsimp [cocycleOfDegreewiseSplit, splitting₂]
  simp [inl_v_d_assoc _ (n + 1) n (n + 2) (by omega) (by omega)]

end Chain

section Homotopy

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {X₁ X₂ X₃ : CochainComplex C ℤ} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)

lemma standardOctahedron_m₃ :
    (standardOctahedron f g).m₃ =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Chain.coneMap₂ f g) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lower square of the standard octahedron is homotopy cartesian. -/
theorem standardOctahedron_isEnriched₂ : IsEnriched₂ (standardOctahedron f g) := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  haveI : PreservesBinaryBiproducts Q := preservesBinaryBiproducts_of_preservesBinaryProducts _
  have nat₁ : (Q.map f)⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app X₂ =
      (Q.commShiftIso (1 : ℤ)).inv.app X₁ ≫ Q.map (f⟦(1 : ℤ)⟧') :=
    Q.commShiftIso_inv_naturality f (1 : ℤ)
  have nat₂ : Q.map ((g ≫ inr (f ≫ g))⟦(1 : ℤ)⟧') ≫
      (Q.commShiftIso (1 : ℤ)).hom.app (mappingCone (f ≫ g)) =
      (Q.commShiftIso (1 : ℤ)).hom.app X₂ ≫ (Q.map (g ≫ inr (f ≫ g)))⟦(1 : ℤ)⟧' :=
    Q.commShiftIso_hom_naturality (g ≫ inr (f ≫ g)) (1 : ℤ)
  refine isomorphic_distinguished _ (CochainComplex.trianglehOfDegreewiseSplit_distinguished
    (Chain.shortComplex₂ f g) (Chain.splitting₂ f g)) _ ?_
  let E : Q.obj (mappingCone g) ⊞ (Q.obj X₁)⟦(1 : ℤ)⟧ ≅ Q.obj (mappingCone g ⊞ X₁⟦(1 : ℤ)⟧) :=
    biprod.mapIso (Iso.refl _) ((Q.commShiftIso (1 : ℤ)).app X₁).symm ≪≫
      (Q.mapBiprod (mappingCone g) (X₁⟦(1 : ℤ)⟧)).symm
  refine Triangle.isoMk _ _ (Iso.refl _) E ((Q.commShiftIso (1 : ℤ)).app X₂).symm ?_ ?_ ?_
  · change biprod.lift (Q.map (Chain.coneMap₂ f g))
        (Q.map (Chain.δc (f ≫ g)) ≫ (Q.commShiftIso (1 : ℤ)).hom.app X₁) ≫
        (biprod.map (𝟙 _) ((Q.commShiftIso (1 : ℤ)).inv.app X₁) ≫
          (Q.mapBiprod (mappingCone g) (X₁⟦(1 : ℤ)⟧)).inv) =
      𝟙 _ ≫ Q.map (biprod.lift (Chain.coneMap₂ f g) (Chain.δc (f ≫ g)))
    rw [Category.id_comp, ← cancel_mono (Q.mapBiprod (mappingCone g) (X₁⟦(1 : ℤ)⟧)).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapBiprod_hom]
    apply biprod.hom_ext
    · simp [← Q.map_comp]
    · simp [← Q.map_comp]
  · change biprod.desc (Q.map (Chain.δc g) ≫ (Q.commShiftIso (1 : ℤ)).hom.app X₂)
        (-((Q.map f)⟦(1 : ℤ)⟧')) ≫ (Q.commShiftIso (1 : ℤ)).inv.app X₂ =
      (biprod.map (𝟙 _) ((Q.commShiftIso (1 : ℤ)).inv.app X₁) ≫
          (Q.mapBiprod (mappingCone g) (X₁⟦(1 : ℤ)⟧)).inv) ≫
        Q.map (biprod.desc (Chain.δc g) (-(f⟦(1 : ℤ)⟧')))
    rw [Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · simp [← Q.map_comp]
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, Category.assoc,
        biprod.inr_desc, ← Q.map_comp, Q.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        nat₁]
  · change (-((Q.map g ≫ Q.map (inr (f ≫ g)))⟦(1 : ℤ)⟧')) ≫ (𝟙 _)⟦(1 : ℤ)⟧' =
      (Q.commShiftIso (1 : ℤ)).inv.app X₂ ≫
        (Q.map (homOfDegreewiseSplit (Chain.shortComplex₂ f g) (Chain.splitting₂ f g)) ≫
          (Q.commShiftIso (1 : ℤ)).hom.app (mappingCone (f ≫ g)))
    rw [Chain.homOfDegreewiseSplit₂_eq]
    simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
      nat₂, Iso.inv_hom_id_app_assoc]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.comp_id, Q.map_comp]

/-- **TR4+ with both squares for the homotopy category.** -/
theorem homotopyCategory_biEnrichedOctahedra :
    BiEnrichedOctahedra (HomotopyCategory C (ComplexShape.up ℤ)) := by
  apply biEnrichedOctahedra_mk'
  rintro ⟨X₁ : CochainComplex C ℤ⟩ ⟨X₂ : CochainComplex C ℤ⟩ ⟨X₃ : CochainComplex C ℤ⟩ u₁₂' u₂₃'
  obtain ⟨u₁₂, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective u₁₂'
  obtain ⟨u₂₃, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective u₂₃'
  exact ⟨_, _, _, _, _, _, _, _, Iso.refl _, Iso.refl _, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished u₁₂,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished u₂₃,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished (u₁₂ ≫ u₂₃),
    standardOctahedron u₁₂ u₂₃,
    standardOctahedron_isEnriched u₁₂ u₂₃, standardOctahedron_isEnriched₂ u₁₂ u₂₃⟩

end Homotopy

end Submission.Obl.hs304_localization_cone_pullback.Enriched
