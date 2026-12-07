-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/Lower.lean. Earlier source credits follow.
-- Written for o242 by session x1292 (= x1195, branch x1085).
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Basic

/-!
# Bi-enriched octahedra

Besides its upper square (`IsEnriched`), the lower square
```
Z₁₃ ──m₃──> Z₂₃
│w₁₃        │w₂₃
v           v
X₁⟦1⟧ ─u₁₂⟦1⟧─> X₂⟦1⟧
```
of an octahedron may be homotopy cartesian, with differential
`-(u₂₃ ≫ v₁₃)⟦1⟧'`: the triangle `Z₁₃ ⟶ Z₂₃ ⊞ X₁⟦1⟧ ⟶ X₂⟦1⟧ ⟶ Z₁₃⟦1⟧` is
distinguished. Both squares of the standard octahedron of chain complexes are
homotopy cartesian. Here: the definition, and its transport along isomorphisms
of octahedron data, triangulated functors, fully faithful embeddings, and
functors essentially surjective on composable pairs.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_cone_pullback.Enriched

open CategoryTheory Category Limits Pretriangulated Triangulated

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

section

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- The lower square of an octahedron is homotopy cartesian with differential
`-(u₂₃ ≫ v₁₃)⟦1⟧'`. -/
def IsEnriched₂ (h : Octahedron comm h₁₂ h₂₃ h₁₃) : Prop :=
  Triangle.mk (biprod.lift h.m₃ w₁₃) (biprod.desc w₂₃ (-(u₁₂⟦(1 : ℤ)⟧')))
    (-((u₂₃ ≫ v₁₃)⟦(1 : ℤ)⟧')) ∈ distTriang C

/-- Both squares of an octahedron are homotopy cartesian. -/
def IsBiEnriched (h : Octahedron comm h₁₂ h₂₃ h₁₃) : Prop :=
  IsEnriched h ∧ IsEnriched₂ h

end

variable (C) in
/-- Every octahedron datum admits an octahedron with both squares homotopy
cartesian. -/
def BiEnrichedOctahedra : Prop :=
  ∀ ⦃X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C⦄
    ⦃u₁₂ : X₁ ⟶ X₂⦄ ⦃u₂₃ : X₂ ⟶ X₃⦄ ⦃u₁₃ : X₁ ⟶ X₃⦄ (comm : u₁₂ ≫ u₂₃ = u₁₃)
    ⦃v₁₂ : X₂ ⟶ Z₁₂⦄ ⦃w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧⦄ (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C)
    ⦃v₂₃ : X₃ ⟶ Z₂₃⦄ ⦃w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧⦄ (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C)
    ⦃v₁₃ : X₃ ⟶ Z₁₃⦄ ⦃w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧⦄ (h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C),
    ∃ h : Octahedron comm h₁₂ h₂₃ h₁₃, IsBiEnriched h

theorem BiEnrichedOctahedra.enriched (hC : BiEnrichedOctahedra C) : EnrichedOctahedra C := by
  intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  obtain ⟨h, hh, -⟩ := hC comm h₁₂ h₂₃ h₁₃
  exact ⟨h, hh⟩

section Transport

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- The lower enrichment is invariant under isomorphisms of the octahedron data. -/
theorem isEnriched₂_ofIso {X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' : C}
    (u₁₂' : X₁' ⟶ X₂') (u₂₃' : X₂' ⟶ X₃') (u₁₃' : X₁' ⟶ X₃')
    (comm' : u₁₂' ≫ u₂₃' = u₁₃')
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃')
    (comm₁₂ : u₁₂ ≫ e₂.hom = e₁.hom ≫ u₁₂') (comm₂₃ : u₂₃ ≫ e₃.hom = e₂.hom ≫ u₂₃')
    (v₁₂' : X₂' ⟶ Z₁₂') (w₁₂' : Z₁₂' ⟶ X₁'⟦(1 : ℤ)⟧)
    (h₁₂' : Triangle.mk u₁₂' v₁₂' w₁₂' ∈ distTriang C)
    (v₂₃' : X₃' ⟶ Z₂₃') (w₂₃' : Z₂₃' ⟶ X₂'⟦(1 : ℤ)⟧)
    (h₂₃' : Triangle.mk u₂₃' v₂₃' w₂₃' ∈ distTriang C)
    (v₁₃' : X₃' ⟶ Z₁₃') (w₁₃' : Z₁₃' ⟶ X₁'⟦(1 : ℤ)⟧)
    (h₁₃' : Triangle.mk (u₁₃') v₁₃' w₁₃' ∈ distTriang C)
    (H : Octahedron comm' h₁₂' h₂₃' h₁₃') (hH : IsEnriched₂ H) :
    IsEnriched₂ (Octahedron.ofIso u₁₂ u₂₃ u₁₃ comm h₁₂ h₂₃ h₁₃ u₁₂' u₂₃' u₁₃' comm'
      e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H) := by
  let iso₂₃ := isoTriangleOfIso₁₂ _ _ h₂₃ h₂₃' e₂ e₃ comm₂₃
  let iso₁₃ := isoTriangleOfIso₁₂ _ _ h₁₃ h₁₃' e₁ e₃ (by
    dsimp; rw [← comm, assoc, ← comm', ← reassoc_of% comm₁₂, comm₂₃])
  let O := Octahedron.ofIso u₁₂ u₂₃ u₁₃ comm h₁₂ h₂₃ h₁₃ u₁₂' u₂₃' u₁₃' comm'
    e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H
  have hm₃ : O.m₃ = iso₁₃.hom.hom₃ ≫ H.m₃ ≫ iso₂₃.inv.hom₃ := rfl
  change IsEnriched₂ O
  let i₂₃ : Z₂₃ ≅ Z₂₃' := Triangle.π₃.mapIso iso₂₃
  let i₁₃ : Z₁₃ ≅ Z₁₃' := Triangle.π₃.mapIso iso₁₃
  have eq₂₃' : w₂₃ ≫ e₂.hom⟦(1 : ℤ)⟧' = i₂₃.hom ≫ w₂₃' := iso₂₃.hom.comm₃
  have eq₁₃ : v₁₃ ≫ i₁₃.hom = e₃.hom ≫ v₁₃' := iso₁₃.hom.comm₂
  have eq₁₃' : w₁₃ ≫ e₁.hom⟦(1 : ℤ)⟧' = i₁₃.hom ≫ w₁₃' := iso₁₃.hom.comm₃
  have hm₃' : O.m₃ = i₁₃.hom ≫ H.m₃ ≫ i₂₃.inv := hm₃
  let E₂ : Z₂₃ ⊞ X₁⟦(1 : ℤ)⟧ ≅ Z₂₃' ⊞ X₁'⟦(1 : ℤ)⟧ :=
    biprod.mapIso i₂₃ ((shiftFunctor C (1 : ℤ)).mapIso e₁)
  have hb : E₂.hom = biprod.map i₂₃.hom (e₁.hom⟦(1 : ℤ)⟧') := rfl
  refine isomorphic_distinguished _ hH _ (Triangle.isoMk _ _ i₁₃ E₂
    ((shiftFunctor C (1 : ℤ)).mapIso e₂) ?_ ?_ ?_)
  · change biprod.lift O.m₃ w₁₃ ≫ E₂.hom = i₁₃.hom ≫ biprod.lift H.m₃ w₁₃'
    rw [hb]
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, biprod.lift_fst, hm₃',
        Iso.inv_hom_id, Category.comp_id]
    · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, biprod.lift_snd, eq₁₃']
  · change biprod.desc w₂₃ (-(u₁₂⟦(1 : ℤ)⟧')) ≫ e₂.hom⟦(1 : ℤ)⟧' =
      E₂.hom ≫ biprod.desc w₂₃' (-(u₁₂'⟦(1 : ℤ)⟧'))
    rw [hb]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc, eq₂₃']
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp, comm₁₂]
  · change (-((u₂₃ ≫ v₁₃)⟦(1 : ℤ)⟧')) ≫ i₁₃.hom⟦(1 : ℤ)⟧' =
      e₂.hom⟦(1 : ℤ)⟧' ≫ (-((u₂₃' ≫ v₁₃')⟦(1 : ℤ)⟧'))
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp, Category.assoc,
      eq₁₃, reassoc_of% comm₂₃]

/-- Existence form of the transport of both enrichments. -/
theorem exists_biEnriched_ofIso {X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' : C}
    (u₁₂' : X₁' ⟶ X₂') (u₂₃' : X₂' ⟶ X₃') (u₁₃' : X₁' ⟶ X₃')
    (comm' : u₁₂' ≫ u₂₃' = u₁₃')
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : X₃ ≅ X₃')
    (comm₁₂ : u₁₂ ≫ e₂.hom = e₁.hom ≫ u₁₂') (comm₂₃ : u₂₃ ≫ e₃.hom = e₂.hom ≫ u₂₃')
    (v₁₂' : X₂' ⟶ Z₁₂') (w₁₂' : Z₁₂' ⟶ X₁'⟦(1 : ℤ)⟧)
    (h₁₂' : Triangle.mk u₁₂' v₁₂' w₁₂' ∈ distTriang C)
    (v₂₃' : X₃' ⟶ Z₂₃') (w₂₃' : Z₂₃' ⟶ X₂'⟦(1 : ℤ)⟧)
    (h₂₃' : Triangle.mk u₂₃' v₂₃' w₂₃' ∈ distTriang C)
    (v₁₃' : X₃' ⟶ Z₁₃') (w₁₃' : Z₁₃' ⟶ X₁'⟦(1 : ℤ)⟧)
    (h₁₃' : Triangle.mk (u₁₃') v₁₃' w₁₃' ∈ distTriang C)
    (H : Octahedron comm' h₁₂' h₂₃' h₁₃') (hH : IsBiEnriched H) :
    ∃ h : Octahedron comm h₁₂ h₂₃ h₁₃, IsBiEnriched h :=
  ⟨_, isEnriched_ofIso u₁₂' u₂₃' u₁₃' comm' e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂'
      v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H hH.1,
    isEnriched₂_ofIso u₁₂' u₂₃' u₁₃' comm' e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂'
      v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H hH.2⟩

/-- The lower triangle of an octahedron, with all data explicit. -/
noncomputable abbrev lowerTriangle (u₁₂ : X₁ ⟶ X₂) (u₂₃ : X₂ ⟶ X₃) (v₁₃ : X₃ ⟶ Z₁₃)
    (w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧) (w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧) (m₃ : Z₁₃ ⟶ Z₂₃) : Triangle C :=
  Triangle.mk (biprod.lift m₃ w₁₃) (biprod.desc w₂₃ (-(u₁₂⟦(1 : ℤ)⟧')))
    (-((u₂₃ ≫ v₁₃)⟦(1 : ℤ)⟧'))

/-- The lower triangle of the image of an octahedron is the image of its lower
triangle. -/
noncomputable def lowerTriangleMapIso (h : Octahedron comm h₁₂ h₂₃ h₁₃)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    lowerTriangle (F.map u₁₂) (F.map u₂₃) (F.map v₁₃)
        (F.map w₁₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app X₁)
        (F.map w₂₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app X₂) (F.map h.m₃) ≅
      F.mapTriangle.obj (lowerTriangle u₁₂ u₂₃ v₁₃ w₁₃ w₂₃ h.m₃) := by
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have nat₁ : (F.map u₁₂)⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app X₂ =
      (F.commShiftIso (1 : ℤ)).inv.app X₁ ≫ F.map (u₁₂⟦(1 : ℤ)⟧') :=
    F.commShiftIso_inv_naturality u₁₂ (1 : ℤ)
  have nat₂ : F.map ((u₂₃ ≫ v₁₃)⟦(1 : ℤ)⟧') ≫ (F.commShiftIso (1 : ℤ)).hom.app Z₁₃ =
      (F.commShiftIso (1 : ℤ)).hom.app X₂ ≫ (F.map (u₂₃ ≫ v₁₃))⟦(1 : ℤ)⟧' :=
    F.commShiftIso_hom_naturality (u₂₃ ≫ v₁₃) (1 : ℤ)
  refine Triangle.isoMk _ _ (Iso.refl _)
    (biprod.mapIso (Iso.refl _) ((F.commShiftIso (1 : ℤ)).app X₁).symm ≪≫
      (F.mapBiprod Z₂₃ (X₁⟦(1 : ℤ)⟧)).symm)
    ((F.commShiftIso (1 : ℤ)).app X₂).symm ?_ ?_ ?_
  · dsimp
    rw [Category.id_comp, ← cancel_mono (F.mapBiprod Z₂₃ (X₁⟦(1 : ℤ)⟧)).hom,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapBiprod_hom]
    apply biprod.hom_ext
    · simp [← F.map_comp]
    · simp [← F.map_comp]
  · dsimp
    rw [Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · simp [← F.map_comp]
    · simp only [biprod.mapIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.app_inv,
        biprod.inr_desc_assoc, biprod.inr_map_assoc, Category.assoc,
        biprod.inr_desc, ← F.map_comp, F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        nat₁]
  · dsimp
    simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.assoc, nat₂, Iso.inv_hom_id_app_assoc]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.comp_id, F.map_comp]

/-- Triangulated functors preserve the lower enrichment. -/
theorem IsEnriched₂.map (h : Octahedron comm h₁₂ h₂₃ h₁₃) (hh : IsEnriched₂ h)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : IsEnriched₂ (h.map F) :=
  isomorphic_distinguished _ (F.map_distinguished _ hh) _ (lowerTriangleMapIso h F)

/-- The preimage octahedron of a lower-enriched octahedron is lower-enriched. -/
theorem isEnriched₂_preimageOctahedron (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Full] [F.Faithful]
    (H : Octahedron (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
      (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)) (hH : IsEnriched₂ H) :
    IsEnriched₂ (preimageOctahedron (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃)
      F H) := by
  let O := preimageOctahedron (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃) F H
  have hm₃ : F.map O.m₃ = H.m₃ :=
    preimageOctahedron_m₃ (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃) F H
  change lowerTriangle u₁₂ u₂₃ v₁₃ w₁₃ w₂₃ O.m₃ ∈ distTriang C
  rw [← F.map_distinguished_iff]
  refine isomorphic_distinguished _ ?_ _ (lowerTriangleMapIso O F).symm
  change lowerTriangle (F.map u₁₂) (F.map u₂₃) (F.map v₁₃)
    (F.map w₁₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app X₁)
    (F.map w₂₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app X₂) (F.map O.m₃) ∈ distTriang D
  rw [hm₃]
  exact hH

/-- A fully faithful triangulated functor reflects bi-enriched octahedra. -/
theorem biEnrichedOctahedra_of_fully_faithful (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] [F.Full] [F.Faithful] (hD : BiEnrichedOctahedra D) :
    BiEnrichedOctahedra C := by
  intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  obtain ⟨H, hH⟩ := hD (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
    (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)
  exact ⟨_, isEnriched_preimageOctahedron F H hH.1, isEnriched₂_preimageOctahedron F H hH.2⟩

/-- Bi-enriched octahedra pass along a triangulated functor which is essentially
surjective on composable pairs. -/
theorem biEnrichedOctahedra_of_essSurj_mapComposableArrows_two
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [(F.mapComposableArrows 2).EssSurj] (hC : BiEnrichedOctahedra C) :
    BiEnrichedOctahedra D := by
  intro Y₁ Y₂ Y₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  obtain ⟨α, ⟨e⟩⟩ : ∃ (α : ComposableArrows C 2),
      Nonempty ((F.mapComposableArrows 2).obj α ≅ ComposableArrows.mk₂ u₁₂ u₂₃) :=
    ⟨_, ⟨Functor.objObjPreimageIso _ _⟩⟩
  obtain ⟨X₁, X₂, X₃, f, g, rfl⟩ := ComposableArrows.mk₂_surjective α
  obtain ⟨_, _, _, h₁₂'⟩ := distinguished_cocone_triangle f
  obtain ⟨_, _, _, h₂₃'⟩ := distinguished_cocone_triangle g
  obtain ⟨_, _, _, h₁₃'⟩ := distinguished_cocone_triangle (f ≫ g)
  obtain ⟨H, hH⟩ := hC rfl h₁₂' h₂₃' h₁₃'
  exact exists_biEnriched_ofIso _ _ _ _ (e.app 0).symm (e.app 1).symm (e.app 2).symm
    (ComposableArrows.naturality' e.inv 0 1) (ComposableArrows.naturality' e.inv 1 2)
    _ _ _ _ _ _ _ _ _ (H.map F) ⟨IsEnriched.map H hH.1 F, IsEnriched₂.map H hH.2 F⟩

/-- It suffices to produce bi-enriched octahedra for specific triangles on each
composable pair, up to isomorphism. -/
theorem biEnrichedOctahedra_mk' (h : ∀ ⦃X₁' X₂' X₃' : C⦄ (u₁₂' : X₁' ⟶ X₂')
    (u₂₃' : X₂' ⟶ X₃'),
    ∃ (X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C) (u₁₂ : X₁ ⟶ X₂) (u₂₃ : X₂ ⟶ X₃) (e₁ : X₁' ≅ X₁)
      (e₂ : X₂' ≅ X₂) (e₃ : X₃' ≅ X₃) (_ : u₁₂' ≫ e₂.hom = e₁.hom ≫ u₁₂)
      (_ : u₂₃' ≫ e₃.hom = e₂.hom ≫ u₂₃)
      (v₁₂ : X₂ ⟶ Z₁₂) (w₁₂ : Z₁₂ ⟶ X₁⟦1⟧) (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C)
      (v₂₃ : X₃ ⟶ Z₂₃) (w₂₃ : Z₂₃ ⟶ X₂⟦1⟧) (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C)
      (v₁₃ : X₃ ⟶ Z₁₃) (w₁₃ : Z₁₃ ⟶ X₁⟦1⟧)
      (h₁₃ : Triangle.mk (u₁₂ ≫ u₂₃) v₁₃ w₁₃ ∈ distTriang C),
        ∃ O : Octahedron rfl h₁₂ h₂₃ h₁₃, IsBiEnriched O) :
    BiEnrichedOctahedra C := by
  intro X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' u₁₂' u₂₃' u₁₃' comm' v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃'
    v₁₃' w₁₃' h₁₃'
  obtain ⟨X₁, X₂, X₃, Z₁₂, Z₂₃, Z₁₃, u₁₂, u₂₃, e₁, e₂, e₃, comm₁₂, comm₂₃,
    v₁₂, w₁₂, h₁₂, v₂₃, w₂₃, h₂₃, v₁₃, w₁₃, h₁₃, H, hH⟩ := h u₁₂' u₂₃'
  exact exists_biEnriched_ofIso u₁₂ u₂₃ _ rfl e₁ e₂ e₃ comm₁₂ comm₂₃
    v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃ H hH

end Transport

end Submission.Obl.hs304_localization_cone_pullback.Enriched
