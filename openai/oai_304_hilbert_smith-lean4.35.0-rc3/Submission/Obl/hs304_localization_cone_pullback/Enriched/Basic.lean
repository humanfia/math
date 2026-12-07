-- Adapted from this LOT tree, o242, sessions x1195/x1292 (branch x1085),
-- commit 9a5e51bf81cab29a005b012373d94b049f599952,
-- Submission/Obl/hs304_translated_pole_localization_data/Enriched/Basic.lean. Earlier source credits follow.
-- Written for o242 by session x1195 (branch x1085).
-- The transport arguments follow Mathlib's `Octahedron.ofIso`, `Octahedron.map`,
-- `IsTriangulated.of_fully_faithful_triangulated_functor` and
-- `isTriangulated_of_essSurj_mapComposableArrows_two` (pinned Mathlib), with the
-- enrichment added.
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Enriched octahedra (Balmer's axiom TR4+)

An octahedron for `u₁₂ ≫ u₂₃ = u₁₃` is *enriched* if the square
```
X₂ ──u₂₃──> X₃
│v₁₂        │v₁₃
v           v
Z₁₂ ──m₁──> Z₁₃
```
is homotopy cartesian with differential `w₁₃ ≫ u₁₂⟦1⟧'`, i.e. the triangle
`X₂ ⟶ X₃ ⊞ Z₁₂ ⟶ Z₁₃ ⟶ X₂⟦1⟧` is distinguished. A pretriangulated category has
enriched octahedra if every octahedron datum admits an enriched octahedron.

This is the enriched octahedral axiom that Balmer–Walter use for Witt
localization; the paper invokes it for the derived categories of sheaves (§3).
We show here that it passes to categories admitting a fully faithful triangulated
functor into a category with enriched octahedra, and along triangulated functors
that are essentially surjective on composable pairs (localizations with a
calculus of fractions).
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

/-- An octahedron is enriched (TR4+) if its square is homotopy cartesian with
differential `w₁₃ ≫ u₁₂⟦1⟧'`: the triangle `X₂ ⟶ X₃ ⊞ Z₁₂ ⟶ Z₁₃ ⟶ X₂⟦1⟧` is
distinguished. -/
def IsEnriched (h : Octahedron comm h₁₂ h₂₃ h₁₃) : Prop :=
  Triangle.mk (biprod.lift u₂₃ v₁₂) (biprod.desc v₁₃ (-h.m₁)) (w₁₃ ≫ u₁₂⟦(1 : ℤ)⟧') ∈
    distTriang C

end

variable (C) in
/-- The enriched octahedral axiom TR4+. -/
def EnrichedOctahedra : Prop :=
  ∀ ⦃X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C⦄
    ⦃u₁₂ : X₁ ⟶ X₂⦄ ⦃u₂₃ : X₂ ⟶ X₃⦄ ⦃u₁₃ : X₁ ⟶ X₃⦄ (comm : u₁₂ ≫ u₂₃ = u₁₃)
    ⦃v₁₂ : X₂ ⟶ Z₁₂⦄ ⦃w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧⦄ (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C)
    ⦃v₂₃ : X₃ ⟶ Z₂₃⦄ ⦃w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧⦄ (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C)
    ⦃v₁₃ : X₃ ⟶ Z₁₃⦄ ⦃w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧⦄ (h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C),
    ∃ h : Octahedron comm h₁₂ h₂₃ h₁₃, IsEnriched h

section Transport

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- Enrichment is invariant under isomorphisms of the octahedron data: the
octahedron transported by Mathlib's `Octahedron.ofIso` is enriched. -/
theorem isEnriched_ofIso {X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' : C}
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
    (H : Octahedron comm' h₁₂' h₂₃' h₁₃') (hH : IsEnriched H) :
    IsEnriched (Octahedron.ofIso u₁₂ u₂₃ u₁₃ comm h₁₂ h₂₃ h₁₃ u₁₂' u₂₃' u₁₃' comm'
      e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H) := by
  let iso₁₂ := isoTriangleOfIso₁₂ _ _ h₁₂ h₁₂' e₁ e₂ comm₁₂
  let iso₁₃ := isoTriangleOfIso₁₂ _ _ h₁₃ h₁₃' e₁ e₃ (by
    dsimp; rw [← comm, assoc, ← comm', ← reassoc_of% comm₁₂, comm₂₃])
  let O := Octahedron.ofIso u₁₂ u₂₃ u₁₃ comm h₁₂ h₂₃ h₁₃ u₁₂' u₂₃' u₁₃' comm'
    e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H
  have hm₁ : O.m₁ = iso₁₂.hom.hom₃ ≫ H.m₁ ≫ iso₁₃.inv.hom₃ := rfl
  change IsEnriched O
  let i₁₂ : Z₁₂ ≅ Z₁₂' := Triangle.π₃.mapIso iso₁₂
  let i₁₃ : Z₁₃ ≅ Z₁₃' := Triangle.π₃.mapIso iso₁₃
  have eq₁₂ : v₁₂ ≫ i₁₂.hom = e₂.hom ≫ v₁₂' := iso₁₂.hom.comm₂
  have eq₁₃ : v₁₃ ≫ i₁₃.hom = e₃.hom ≫ v₁₃' := iso₁₃.hom.comm₂
  have eq₁₃' : w₁₃ ≫ e₁.hom⟦(1 : ℤ)⟧' = i₁₃.hom ≫ w₁₃' := iso₁₃.hom.comm₃
  have hm₁' : O.m₁ = i₁₂.hom ≫ H.m₁ ≫ i₁₃.inv := hm₁
  let E₂ : X₃ ⊞ Z₁₂ ≅ X₃' ⊞ Z₁₂' := biprod.mapIso e₃ i₁₂
  have hb : E₂.hom = biprod.map e₃.hom i₁₂.hom := rfl
  refine isomorphic_distinguished _ hH _ (Triangle.isoMk _ _ e₂ E₂ i₁₃ ?_ ?_ ?_)
  · change biprod.lift u₂₃ v₁₂ ≫ E₂.hom = e₂.hom ≫ biprod.lift u₂₃' v₁₂'
    rw [hb]
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, biprod.lift_fst, comm₂₃]
    · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, biprod.lift_snd, eq₁₂]
  · change biprod.desc v₁₃ (-O.m₁) ≫ i₁₃.hom = E₂.hom ≫ biprod.desc v₁₃' (-H.m₁)
    rw [hb]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc, eq₁₃]
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Preadditive.comp_neg, hm₁', Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
  · change (w₁₃ ≫ u₁₂⟦(1 : ℤ)⟧') ≫ e₂.hom⟦(1 : ℤ)⟧' = i₁₃.hom ≫ (w₁₃' ≫ u₁₂'⟦(1 : ℤ)⟧')
    rw [Category.assoc, ← Functor.map_comp, comm₁₂, Functor.map_comp, reassoc_of% eq₁₃']

/-- Existence form of `isEnriched_ofIso`. -/
theorem exists_enriched_ofIso {X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' : C}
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
    (H : Octahedron comm' h₁₂' h₂₃' h₁₃') (hH : IsEnriched H) :
    ∃ h : Octahedron comm h₁₂ h₂₃ h₁₃, IsEnriched h :=
  ⟨_, isEnriched_ofIso u₁₂' u₂₃' u₁₃' comm' e₁ e₂ e₃ comm₁₂ comm₂₃ v₁₂' w₁₂' h₁₂'
    v₂₃' w₂₃' h₂₃' v₁₃' w₁₃' h₁₃' H hH⟩

/-- Triangulated functors preserve enriched octahedra. -/
theorem IsEnriched.map (h : Octahedron comm h₁₂ h₂₃ h₁₃) (hh : IsEnriched h)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : IsEnriched (h.map F) := by
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  refine isomorphic_distinguished _ (F.map_distinguished _ hh) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (F.mapBiprod X₃ Z₁₂).symm (Iso.refl _) ?_ ?_ ?_
  · dsimp
    rw [Functor.mapBiprod_inv, biprod.lift_desc, Category.id_comp, ← F.map_comp, ← F.map_comp,
      ← F.map_add, biprod.lift_eq]
  · dsimp
    rw [Functor.mapBiprod_inv, Category.comp_id]
    apply biprod.hom_ext'
    · simp [← F.map_comp]
    · simp [← F.map_comp]
  · dsimp
    simp

/-- The preimage of an octahedron of the images under a fully faithful
triangulated functor, as in Mathlib's
`IsTriangulated.of_fully_faithful_triangulated_functor`. -/
noncomputable def preimageOctahedron (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [F.Faithful]
    (H : Octahedron (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
      (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)) :
    Octahedron comm h₁₂ h₂₃ h₁₃ where
  m₁ := F.preimage H.m₁
  m₃ := F.preimage H.m₃
  comm₁ := F.map_injective (by simpa using H.comm₁)
  comm₂ := F.map_injective (by
    simpa [← cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app X₁)] using H.comm₂)
  comm₃ := F.map_injective (by simpa using H.comm₃)
  comm₄ := F.map_injective (by
    simpa [← cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app X₂)] using H.comm₄)
  mem := by simpa [← F.map_distinguished_iff] using H.mem

lemma preimageOctahedron_m₁ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [F.Faithful]
    (H : Octahedron (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
      (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)) :
    F.map (preimageOctahedron (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃) F H).m₁ =
      H.m₁ := by
  simp [preimageOctahedron]

lemma preimageOctahedron_m₃ (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [F.Faithful]
    (H : Octahedron (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
      (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)) :
    F.map (preimageOctahedron (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃) F H).m₃ =
      H.m₃ := by
  simp [preimageOctahedron]

/-- The preimage octahedron of an enriched octahedron is enriched. -/
theorem isEnriched_preimageOctahedron (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [F.Faithful]
    (H : Octahedron (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
      (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)) (hH : IsEnriched H) :
    IsEnriched (preimageOctahedron (comm := comm) (h₁₂ := h₁₂) (h₂₃ := h₂₃) (h₁₃ := h₁₃) F H) := by
  haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  rw [IsEnriched, ← F.map_distinguished_iff]
  refine isomorphic_distinguished _ hH _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (F.mapBiprod X₃ Z₁₂) (Iso.refl _) ?_ ?_ ?_
  · dsimp
    rw [Functor.mapBiprod_hom, Category.id_comp]
    apply biprod.hom_ext
    · simp [← F.map_comp]
    · simp [← F.map_comp]
  · dsimp
    rw [Category.comp_id, ← cancel_epi (F.mapBiprod X₃ Z₁₂).inv, Iso.inv_hom_id_assoc,
      Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · simp [← F.map_comp]
    · simp [← F.map_comp, preimageOctahedron_m₁]
  · dsimp
    simp

/-- A fully faithful triangulated functor reflects enriched octahedra. -/
theorem enrichedOctahedra_of_fully_faithful (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] [F.Full] [F.Faithful] (hD : EnrichedOctahedra D) :
    EnrichedOctahedra C := by
  intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  obtain ⟨H, hH⟩ := hD (by dsimp; rw [← F.map_comp, comm]) (F.map_distinguished _ h₁₂)
    (F.map_distinguished _ h₂₃) (F.map_distinguished _ h₁₃)
  exact ⟨_, isEnriched_preimageOctahedron F H hH⟩

/-- Enriched octahedra pass along a triangulated functor which is essentially
surjective on composable pairs, e.g. a localization functor with a calculus of
fractions. -/
theorem enrichedOctahedra_of_essSurj_mapComposableArrows_two
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [(F.mapComposableArrows 2).EssSurj] (hC : EnrichedOctahedra C) :
    EnrichedOctahedra D := by
  intro Y₁ Y₂ Y₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
  obtain ⟨α, ⟨e⟩⟩ : ∃ (α : ComposableArrows C 2),
      Nonempty ((F.mapComposableArrows 2).obj α ≅ ComposableArrows.mk₂ u₁₂ u₂₃) :=
    ⟨_, ⟨Functor.objObjPreimageIso _ _⟩⟩
  obtain ⟨X₁, X₂, X₃, f, g, rfl⟩ := ComposableArrows.mk₂_surjective α
  obtain ⟨_, _, _, h₁₂'⟩ := distinguished_cocone_triangle f
  obtain ⟨_, _, _, h₂₃'⟩ := distinguished_cocone_triangle g
  obtain ⟨_, _, _, h₁₃'⟩ := distinguished_cocone_triangle (f ≫ g)
  obtain ⟨H, hH⟩ := hC rfl h₁₂' h₂₃' h₁₃'
  exact exists_enriched_ofIso _ _ _ _ (e.app 0).symm (e.app 1).symm (e.app 2).symm
    (ComposableArrows.naturality' e.inv 0 1) (ComposableArrows.naturality' e.inv 1 2)
    _ _ _ _ _ _ _ _ _ (H.map F) (IsEnriched.map H hH F)

end Transport

section Mk

/-- It suffices to produce enriched octahedra for specific triangles on each
composable pair, up to isomorphism; enriched form of Mathlib's `IsTriangulated.mk'`. -/
theorem enrichedOctahedra_mk' (h : ∀ ⦃X₁' X₂' X₃' : C⦄ (u₁₂' : X₁' ⟶ X₂') (u₂₃' : X₂' ⟶ X₃'),
    ∃ (X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C) (u₁₂ : X₁ ⟶ X₂) (u₂₃ : X₂ ⟶ X₃) (e₁ : X₁' ≅ X₁)
      (e₂ : X₂' ≅ X₂) (e₃ : X₃' ≅ X₃) (_ : u₁₂' ≫ e₂.hom = e₁.hom ≫ u₁₂)
      (_ : u₂₃' ≫ e₃.hom = e₂.hom ≫ u₂₃)
      (v₁₂ : X₂ ⟶ Z₁₂) (w₁₂ : Z₁₂ ⟶ X₁⟦1⟧) (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C)
      (v₂₃ : X₃ ⟶ Z₂₃) (w₂₃ : Z₂₃ ⟶ X₂⟦1⟧) (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C)
      (v₁₃ : X₃ ⟶ Z₁₃) (w₁₃ : Z₁₃ ⟶ X₁⟦1⟧)
      (h₁₃ : Triangle.mk (u₁₂ ≫ u₂₃) v₁₃ w₁₃ ∈ distTriang C),
        ∃ O : Octahedron rfl h₁₂ h₂₃ h₁₃, IsEnriched O) :
    EnrichedOctahedra C := by
  intro X₁' X₂' X₃' Z₁₂' Z₂₃' Z₁₃' u₁₂' u₂₃' u₁₃' comm' v₁₂' w₁₂' h₁₂' v₂₃' w₂₃' h₂₃'
    v₁₃' w₁₃' h₁₃'
  obtain ⟨X₁, X₂, X₃, Z₁₂, Z₂₃, Z₁₃, u₁₂, u₂₃, e₁, e₂, e₃, comm₁₂, comm₂₃,
    v₁₂, w₁₂, h₁₂, v₂₃, w₂₃, h₂₃, v₁₃, w₁₃, h₁₃, H, hH⟩ := h u₁₂' u₂₃'
  exact exists_enriched_ofIso u₁₂ u₂₃ _ rfl e₁ e₂ e₃ comm₁₂ comm₂₃
    v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃ H hH

end Mk

end Submission.Obl.hs304_localization_cone_pullback.Enriched
