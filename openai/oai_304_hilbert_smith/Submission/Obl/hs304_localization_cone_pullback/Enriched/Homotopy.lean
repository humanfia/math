-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/Homotopy.lean. Earlier source credits follow.
-- Written for o242 by session x1195 (branch x1085).
-- The standard octahedron in the homotopy category is the one Mathlib uses for
-- `HomotopyCategory.instIsTriangulated` (pinned Mathlib,
-- Algebra/Homology/HomotopyCategory/Triangulated.lean), rebuilt here so that its
-- maps are explicit; its enrichment is new.
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Basic

/-!
# Enriched octahedra in the homotopy category of complexes

For chain maps `f : X₁ ⟶ X₂`, `g : X₂ ⟶ X₃`, the sequence
`X₂ ⟶ X₃ ⊞ mappingCone f ⟶ mappingCone (f ≫ g)` is degreewise split exact, and the
connecting map of the resulting triangle is `w₁₃ ≫ f⟦1⟧'`. Hence the standard
octahedron of the homotopy category is enriched (Balmer's TR4+), and so the
homotopy category has enriched octahedra.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback.Enriched

open CategoryTheory Category Limits Pretriangulated Triangulated
open CochainComplex HomComplex mappingCone

namespace Chain

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {X₁ X₂ X₃ : CochainComplex C ℤ} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)

/-- The map `mappingCone f ⟶ mappingCone (f ≫ g)` of the standard octahedron. -/
noncomputable abbrev coneMap : mappingCone f ⟶ mappingCone (f ≫ g) :=
  map f (f ≫ g) (𝟙 X₁) g (by rw [id_comp])

@[reassoc (attr := simp)]
lemma inr_coneMap : inr f ≫ coneMap f g = g ≫ inr (f ≫ g) := by
  simp [coneMap, map]

@[reassoc (attr := simp)]
lemma inr_f_coneMap_f (n : ℤ) : (inr f).f n ≫ (coneMap f g).f n = g.f n ≫ (inr (f ≫ g)).f n := by
  simp [coneMap, map]

@[reassoc (attr := simp)]
lemma inl_v_coneMap_f (p q : ℤ) (hpq : p + (-1) = q) :
    (inl f).v p q hpq ≫ (coneMap f g).f q = (inl (f ≫ g)).v p q hpq := by
  simp [coneMap, map]

/-- The short complex `X₂ ⟶ X₃ ⊞ mappingCone f ⟶ mappingCone (f ≫ g)`. -/
noncomputable abbrev shortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (biprod.lift g (inr f)) (biprod.desc (inr (f ≫ g)) (-coneMap f g)) (by
    simp)

lemma lift_f (n : ℤ) : (biprod.lift g (inr f) : X₂ ⟶ X₃ ⊞ mappingCone f).f n =
    g.f n ≫ (biprod.inl : X₃ ⟶ X₃ ⊞ mappingCone f).f n +
      (inr f).f n ≫ (biprod.inr : mappingCone f ⟶ X₃ ⊞ mappingCone f).f n := by
  rw [biprod.lift_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f]

@[reassoc (attr := simp)]
lemma inl_desc_f (n : ℤ) : (biprod.inl : X₃ ⟶ X₃ ⊞ mappingCone f).f n ≫
    (biprod.desc (inr (f ≫ g)) (-coneMap f g)).f n = (inr (f ≫ g)).f n := by
  rw [← HomologicalComplex.comp_f, biprod.inl_desc]

@[reassoc (attr := simp)]
lemma inr_desc_f (n : ℤ) : (biprod.inr : mappingCone f ⟶ X₃ ⊞ mappingCone f).f n ≫
    (biprod.desc (inr (f ≫ g)) (-coneMap f g)).f n = -(coneMap f g).f n := by
  rw [← HomologicalComplex.comp_f, biprod.inr_desc, HomologicalComplex.neg_f_apply]

/-- The degreewise splitting. -/
noncomputable def splitting (n : ℤ) :
    ((shortComplex f g).map (HomologicalComplex.eval C _ n)).Splitting where
  r := (biprod.snd : X₃ ⊞ mappingCone f ⟶ _).f n ≫ (snd f).v n n (add_zero n)
  s := (snd (f ≫ g)).v n n (add_zero n) ≫ (biprod.inl : X₃ ⟶ X₃ ⊞ mappingCone f).f n -
    (fst (f ≫ g)).1.v n (n + 1) rfl ≫ (inl f).v (n + 1) n (by omega) ≫
      (biprod.inr : mappingCone f ⟶ X₃ ⊞ mappingCone f).f n
  f_r := by
    dsimp
    rw [lift_f]
    simp
  s_g := by
    dsimp
    simp only [Preadditive.sub_comp, assoc, inl_desc_f, inr_desc_f,
      Preadditive.comp_neg, inl_v_coneMap_f, sub_neg_eq_add]
    rw [add_comm]
    exact id_X (f ≫ g) n (n + 1) rfl
  id := by
    dsimp
    rw [HomologicalComplex.biprodX_ext_from_iff]
    constructor
    · simp [lift_f]
    · rw [ext_from_iff _ (n + 1) n rfl]
      constructor
      · simp [lift_f]
      · simp [lift_f]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The connecting map of the degreewise split sequence is the differential
`w₁₃ ≫ u₁₂⟦1⟧'` of the octahedron square. -/
lemma homOfDegreewiseSplit_eq :
    homOfDegreewiseSplit (shortComplex f g) (splitting f g) =
      (triangle (f ≫ g)).mor₃ ≫ f⟦(1 : ℤ)⟧' := by
  ext n
  rw [homOfDegreewiseSplit_f]
  dsimp [cocycleOfDegreewiseSplit, splitting]
  rw [ext_from_iff _ (n + 1) n rfl]
  constructor
  · simp [HomologicalComplex.biprod_inr_snd_f_assoc,
      inl_v_d_assoc _ (n + 1) n (n + 2) (by omega) (by omega)]
  · simp

end Chain


section Homotopy

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {X₁ X₂ X₃ : CochainComplex C ℤ} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The standard octahedron of Mathlib's triangulated structure on the homotopy
category, with explicit maps. -/
noncomputable def standardOctahedron :
    Octahedron (u₁₂ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) (u₂₃ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g) rfl
      (HomotopyCategory.mappingCone_triangleh_distinguished f) (HomotopyCategory.mappingCone_triangleh_distinguished g)
      (HomotopyCategory.mappingCone_triangleh_distinguished (f ≫ g)) := by
  let α := mappingCone.triangleMap f (f ≫ g) (𝟙 X₁) g (by rw [id_comp])
  let β := mappingCone.triangleMap (f ≫ g) g f (𝟙 X₃) (by rw [comp_id])
  refine Triangulated.Octahedron.mk ((HomotopyCategory.quotient _ _).map α.hom₃)
    ((HomotopyCategory.quotient _ _).map β.hom₃) ?_ ?_ ?_ ?_ ?_
  · exact ((HomotopyCategory.quotient _ _).mapTriangle.map α).comm₂
  · exact ((HomotopyCategory.quotient _ _).mapTriangle.map α).comm₃.symm.trans
      (by dsimp [α]; simp)
  · exact ((HomotopyCategory.quotient _ _).mapTriangle.map β).comm₂.trans (by dsimp [β]; simp)
  · exact ((HomotopyCategory.quotient _ _).mapTriangle.map β).comm₃
  · refine isomorphic_distinguished _ (HomotopyCategory.mappingConeCompTriangleh_distinguished f g)
      _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp [α, mappingConeCompTriangleh]; simp)
      (by dsimp [β, mappingConeCompTriangleh]; simp)
      (by dsimp [mappingConeCompTriangleh]; simp)

lemma standardOctahedron_m₁ :
    (standardOctahedron f g).m₁ = (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Chain.coneMap f g) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The standard octahedron of the homotopy category is enriched. -/
theorem standardOctahedron_isEnriched : IsEnriched (standardOctahedron f g) := by
  haveI : PreservesBinaryBiproducts (HomotopyCategory.quotient C (ComplexShape.up ℤ)) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  refine isomorphic_distinguished _ (CochainComplex.trianglehOfDegreewiseSplit_distinguished
    (Chain.shortComplex f g) (Chain.splitting f g)) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapBiprod X₃ (mappingCone f)).symm (Iso.refl _)
    ?_ ?_ ?_
  · dsimp
    rw [biprod.lift_desc, Category.id_comp, ← (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp, ← (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp,
      ← (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_add, biprod.lift_eq]
  · dsimp
    rw [Category.comp_id, standardOctahedron_m₁]
    apply biprod.hom_ext'
    · simp [← (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp]
    · simp [← (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_comp]
  · have hnat := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).commShiftIso_hom_naturality
      f (1 : ℤ)
    dsimp
    simp only [Category.id_comp, Category.assoc]
    rw [Chain.homOfDegreewiseSplit_eq, Functor.map_comp, Category.assoc]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, ← hnat]

/-- **TR4+ for the homotopy category.** -/
theorem homotopyCategory_enrichedOctahedra :
    EnrichedOctahedra (HomotopyCategory C (ComplexShape.up ℤ)) := by
  apply enrichedOctahedra_mk'
  rintro ⟨X₁ : CochainComplex C ℤ⟩ ⟨X₂ : CochainComplex C ℤ⟩ ⟨X₃ : CochainComplex C ℤ⟩ u₁₂' u₂₃'
  obtain ⟨u₁₂, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective u₁₂'
  obtain ⟨u₂₃, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective u₂₃'
  exact ⟨_, _, _, _, _, _, _, _, Iso.refl _, Iso.refl _, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished u₁₂,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished u₂₃,
    _, _, HomotopyCategory.mappingCone_triangleh_distinguished (u₁₂ ≫ u₂₃),
    standardOctahedron u₁₂ u₂₃, standardOctahedron_isEnriched u₁₂ u₂₃⟩

end Homotopy

end Submission.Obl.hs304_localization_cone_pullback.Enriched
