-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CompatibleNorms.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Lib.HS304SheafWitt.Forms

/-!
Algebra of compatible comparisons and of cohomological scalar pairs.

A natural endomorphism `τ` of a functor into a category with a duality `E`
has the scalar pair `(c, d)` after a functor `H` when `H` sends every
component of `τ` to `c` and every actual dual component `E.map (τ.app X)`
to `d`. Its norm is `c * d`. Self-compatible automorphisms have norm one,
so the norm of the ratio between a fixed comparison and a compatible one
does not depend on the compatible one. Composition comparisons give a
multiplicative cocycle of such norms. Nothing here is geometric.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.hs304_concrete_character_measures.Descent
namespace CompatibleNorms

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

section Compatible

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}

theorem dual_map_hom_inv {X Y : B} (f : X ≅ Y) : E.map f.hom ≫ E.map f.inv = 𝟙 _ := by
  rw [← Duality.map_comp, Iso.inv_hom_id, Duality.map_id]

theorem dual_map_inv_hom {X Y : B} (f : X ≅ Y) : E.map f.inv ≫ E.map f.hom = 𝟙 _ := by
  rw [← Duality.map_comp, Iso.hom_inv_id, Duality.map_id]

/-- The identity comparison is compatible. -/
def compatibleRefl (F : DualityFunctor D E) : DualityFunctor.CompatibleIso F F where
  iso := Iso.refl _
  coherent X := by
    change 𝟙 _ ≫ (F.compare X).hom ≫ E.map (𝟙 _) = (F.compare X).hom
    rw [Duality.map_id, Category.id_comp, Category.comp_id]

/-- Compatible comparisons compose. -/
def compatibleTrans {F G K : DualityFunctor D E} (α : DualityFunctor.CompatibleIso F G)
    (β : DualityFunctor.CompatibleIso G K) : DualityFunctor.CompatibleIso F K where
  iso := α.iso ≪≫ β.iso
  coherent X := by
    change ((α.iso.app (D.obj X)).hom ≫ (β.iso.app (D.obj X)).hom) ≫ (K.compare X).hom ≫
        E.map ((α.iso.app X).hom ≫ (β.iso.app X).hom) = (F.compare X).hom
    rw [← α.coherent X, ← β.coherent X, Duality.map_comp]
    simp only [Category.assoc]

/-- The inverse of a compatible comparison is compatible. -/
def compatibleSymm {F G : DualityFunctor D E} (α : DualityFunctor.CompatibleIso F G) :
    DualityFunctor.CompatibleIso G F where
  iso := α.iso.symm
  coherent X := by
    change (α.iso.app (D.obj X)).inv ≫ (F.compare X).hom ≫ E.map (α.iso.app X).inv =
      (G.compare X).hom
    rw [← α.coherent X]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [dual_map_hom_inv, Category.comp_id]

end Compatible

section Composites

variable {C₀ : Type*} [Category* C₀] [Preadditive C₀] [HasShift C₀ ℤ]
  {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]
  {B₃ : Type*} [Category* B₃] [Preadditive B₃] [HasShift B₃ ℤ]
  {D₀ : Duality C₀} {D : Duality C} {E : Duality B} {H : Duality B₃}

/-- A composition comparison is a compatible comparison from the composite. -/
def compositionCompatible {F : DualityFunctor D E} {G : DualityFunctor E H}
    {K : DualityFunctor D H} (κ : F.CompositionComparison G K) :
    DualityFunctor.CompatibleIso (F.comp G) K where
  iso := κ.iso
  coherent X := κ.coherent X

/-- Whiskering a compatible comparison on the right by a duality functor. -/
def compatibleWhiskerRight {F F' : DualityFunctor D E}
    (α : DualityFunctor.CompatibleIso F F') (G : DualityFunctor E H) :
    DualityFunctor.CompatibleIso (F.comp G) (F'.comp G) where
  iso := Functor.isoWhiskerRight α.iso G.functor
  coherent X := by
    change G.functor.map (α.iso.app (D.obj X)).hom ≫
        (G.functor.map (F'.compare X).hom ≫ (G.compare (F'.functor.obj X)).hom) ≫
          H.map (G.functor.map (α.iso.app X).hom) =
      G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom
    rw [← α.coherent X]
    simp only [Functor.map_comp, Category.assoc]
    rw [G.naturality (α.iso.app X).hom]

/-- Whiskering a compatible comparison on the left by a duality functor. -/
def compatibleWhiskerLeft (G : DualityFunctor D₀ D) {F F' : DualityFunctor D E}
    (α : DualityFunctor.CompatibleIso F F') :
    DualityFunctor.CompatibleIso (G.comp F) (G.comp F') where
  iso := Functor.isoWhiskerLeft G.functor α.iso
  coherent X := by
    change (α.iso.app (G.functor.obj (D₀.obj X))).hom ≫
        (F'.functor.map (G.compare X).hom ≫ (F'.compare (G.functor.obj X)).hom) ≫
          E.map (α.iso.app (G.functor.obj X)).hom =
      F.functor.map (G.compare X).hom ≫ (F.compare (G.functor.obj X)).hom
    rw [← α.coherent (G.functor.obj X)]
    have hn := α.iso.hom.naturality (G.compare X).hom
    change F.functor.map (G.compare X).hom ≫ (α.iso.app (D.obj (G.functor.obj X))).hom =
      (α.iso.app (G.functor.obj (D₀.obj X))).hom ≫ F'.functor.map (G.compare X).hom at hn
    rw [reassoc_of% hn]
    simp only [Category.assoc]

/-- The two bracketings of a triple composite are compatibly equal. -/
def compatibleAssoc (F : DualityFunctor D₀ D) (G : DualityFunctor D E)
    (K : DualityFunctor E H) :
    DualityFunctor.CompatibleIso ((F.comp G).comp K) (F.comp (G.comp K)) where
  iso := Iso.refl _
  coherent X := by
    change 𝟙 _ ≫ (K.functor.map (G.functor.map (F.compare X).hom) ≫
        (K.functor.map (G.compare (F.functor.obj X)).hom ≫
          (K.compare (G.functor.obj (F.functor.obj X))).hom)) ≫ H.map (𝟙 _) =
      K.functor.map (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom) ≫
        (K.compare (G.functor.obj (F.functor.obj X))).hom
    rw [Duality.map_id, Category.id_comp, Category.comp_id, Functor.map_comp,
      Category.assoc]

end Composites

section Scalars

variable {C : Type*} [Category* C] {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]
  {V : Type*} [Category* V] [Preadditive V] [Linear ℝ V]
  (H : B ⥤ V) (E : Duality B)

/-- `H` sends every component of `τ` to `c`, and every actual dual
component to `d`. -/
def ScalarPair {F : C ⥤ B} (τ : F ⟶ F) (c d : ℝ) : Prop :=
  (∀ X : C, H.map (τ.app X) = c • 𝟙 _) ∧ (∀ X : C, H.map (E.map (τ.app X)) = d • 𝟙 _)

variable {H E}

theorem smul_id_comp_smul_id {Y : V} (c c' : ℝ) :
    (c • 𝟙 Y) ≫ (c' • 𝟙 Y) = (c * c') • 𝟙 Y := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

theorem scalarPair_comp {F : C ⥤ B} {τ σ : F ⟶ F} {c d c' d' : ℝ}
    (h : ScalarPair H E τ c d) (h' : ScalarPair H E σ c' d') :
    ScalarPair H E (τ ≫ σ) (c * c') (d * d') := by
  refine ⟨fun X => ?_, fun X => ?_⟩
  · rw [NatTrans.comp_app, H.map_comp, h.1 X, h'.1 X, smul_id_comp_smul_id]
  · rw [NatTrans.comp_app, Duality.map_comp, H.map_comp, h.2 X, h'.2 X,
      smul_id_comp_smul_id, mul_comm]

theorem scalarPair_conj {F G : C ⥤ B} (α : F ≅ G) {τ : F ⟶ F} {c d : ℝ}
    (h : ScalarPair H E τ c d) : ScalarPair H E (α.inv ≫ τ ≫ α.hom) c d := by
  refine ⟨fun X => ?_, fun X => ?_⟩
  · have e : (α.inv ≫ τ ≫ α.hom).app X = (α.app X).inv ≫ τ.app X ≫ (α.app X).hom := rfl
    rw [e, H.map_comp, H.map_comp, h.1 X, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, ← H.map_comp, Iso.inv_hom_id, H.map_id]
  · have e : E.map ((α.inv ≫ τ ≫ α.hom).app X) =
        E.map (α.app X).hom ≫ E.map (τ.app X) ≫ E.map (α.app X).inv := by
      change E.map ((α.app X).inv ≫ τ.app X ≫ (α.app X).hom) = _
      rw [Duality.map_comp, Duality.map_comp, Category.assoc]
    rw [e, H.map_comp, H.map_comp, h.2 X, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, ← H.map_comp, dual_map_hom_inv, H.map_id]

theorem scalarPair_whiskerLeft {C' : Type*} [Category* C'] (G : C' ⥤ C) {F : C ⥤ B}
    {τ : F ⟶ F} {c d : ℝ} (h : ScalarPair H E τ c d) :
    ScalarPair H E (Functor.whiskerLeft G τ) c d :=
  ⟨fun X => h.1 (G.obj X), fun X => h.2 (G.obj X)⟩

theorem scalar_unique_of_ne_zero {Y : V} (hY : ¬ IsZero Y) {c c' : ℝ}
    (h : c • 𝟙 Y = c' • 𝟙 Y) : c = c' :=
  smul_left_injective ℝ (fun hz => hY ((IsZero.iff_id_eq_zero Y).mpr hz)) h

theorem scalarPair_unique_left {F : C ⥤ B} {τ : F ⟶ F} {c d c' d' : ℝ}
    (h : ScalarPair H E τ c d) (h' : ScalarPair H E τ c' d')
    (hX : ∃ X : C, ¬ IsZero (H.obj (F.obj X))) : c = c' := by
  obtain ⟨X, hX⟩ := hX
  exact scalar_unique_of_ne_zero hX ((h.1 X).symm.trans (h'.1 X))

theorem scalarPair_unique_right {F : C ⥤ B} {τ : F ⟶ F} {c d c' d' : ℝ}
    (h : ScalarPair H E τ c d) (h' : ScalarPair H E τ c' d')
    (hX : ∃ X : C, ¬ IsZero (H.obj (E.obj (F.obj X)))) : d = d' := by
  obtain ⟨X, hX⟩ := hX
  exact scalar_unique_of_ne_zero hX ((h.2 X).symm.trans (h'.2 X))

/-- The scalar of an automorphism is nonzero on a nonzero object. -/
theorem scalar_ne_zero_of_iso {Y : V} (hY : ¬ IsZero Y) (u : Y ≅ Y) {c : ℝ}
    (h : u.hom = c • 𝟙 Y) : c ≠ 0 := by
  intro hc
  apply hY
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 Y = u.hom ≫ u.inv := u.hom_inv_id.symm
    _ = 0 := by rw [h, hc, zero_smul, zero_comp]

end Scalars

section Norms

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]
  {D : Duality C} {E : Duality B}
  {V : Type*} [Category* V] [Preadditive V] [Linear ℝ V] {H : B ⥤ V}

/-- A compatible self-comparison has norm one. -/
theorem compatible_norm_one {F : DualityFunctor D E} (ε : DualityFunctor.CompatibleIso F F)
    {c d : ℝ} (h : ScalarPair H E ε.iso.hom c d)
    (hX : ∃ X : C, ¬ IsZero (H.obj (F.functor.obj (D.obj X)))) : c * d = 1 := by
  obtain ⟨X, hX⟩ := hX
  have hc := ε.coherent X
  have hmap := congrArg H.map hc
  rw [H.map_comp, H.map_comp] at hmap
  change H.map (ε.iso.hom.app (D.obj X)) ≫ H.map (F.compare X).hom ≫
    H.map (E.map (ε.iso.hom.app X)) = H.map (F.compare X).hom at hmap
  rw [h.1, h.2, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id,
    smul_smul] at hmap
  apply scalar_unique_of_ne_zero hX
  have hiso := congrArg (fun u => u ≫ H.map (F.compare X).inv) hmap
  simp only [Linear.smul_comp, ← H.map_comp, Iso.hom_inv_id, H.map_id] at hiso
  rw [hiso, one_smul]

omit [Preadditive V] [Linear ℝ V] in
/-- The nonvanishing dual condition gives the condition used for norms. -/
theorem nonzero_dual_source {F : DualityFunctor D E}
    (hX : ∃ X : C, ¬ IsZero (H.obj (E.obj (F.functor.obj X)))) :
    ∃ X : C, ¬ IsZero (H.obj (F.functor.obj (D.obj X))) := by
  obtain ⟨X, hX⟩ := hX
  exact ⟨X, fun hz => hX (hz.of_iso (H.mapIso (F.compare X)).symm)⟩

/-- The norm of the ratio of a fixed comparison and a compatible one does
not depend on the compatible comparison. -/
theorem defect_norm_independent {F G : DualityFunctor D E} (ν : F.functor ≅ G.functor)
    (σ σ' : DualityFunctor.CompatibleIso F G) {c d c' d' : ℝ}
    (h : ScalarPair H E (ν.inv ≫ σ.iso.hom) c d)
    (h' : ScalarPair H E (ν.inv ≫ σ'.iso.hom) c' d')
    (hrig : ∀ τ : G.functor ⟶ G.functor, ∃ c d : ℝ, ScalarPair H E τ c d)
    (hc0 : ∃ X : C, ¬ IsZero (H.obj (G.functor.obj X)))
    (hd0 : ∃ X : C, ¬ IsZero (H.obj (E.obj (G.functor.obj X)))) :
    c * d = c' * d' := by
  let ε := compatibleTrans (compatibleSymm σ) σ'
  obtain ⟨a, b, hab⟩ := hrig ε.iso.hom
  have hn := compatible_norm_one ε hab (nonzero_dual_source hd0)
  have hcomp := scalarPair_comp h hab
  have heq : (ν.inv ≫ σ.iso.hom) ≫ ε.iso.hom = ν.inv ≫ σ'.iso.hom := by
    ext X
    change ((ν.app X).inv ≫ (σ.iso.app X).hom) ≫ (σ.iso.app X).inv ≫ (σ'.iso.app X).hom =
      (ν.app X).inv ≫ (σ'.iso.app X).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [heq] at hcomp
  have h1 := scalarPair_unique_left hcomp h' hc0
  have h2 := scalarPair_unique_right hcomp h' hd0
  rw [← h1, ← h2]
  calc c * d = c * d * (a * b) := by rw [hn, mul_one]
    _ = c * a * (d * b) := by ring

end Norms

section Cocycle

variable {C₀ : Type*} [Category* C₀] [Preadditive C₀] [HasShift C₀ ℤ]
  {C₁ : Type*} [Category* C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  {C₂ : Type*} [Category* C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  {C₃ : Type*} [Category* C₃] [Preadditive C₃] [HasShift C₃ ℤ]
  {D₀ : Duality C₀} {D₁ : Duality C₁} {D₂ : Duality C₂} {D₃ : Duality C₃}
  {V : Type*} [Category* V] [Preadditive V] [Linear ℝ V] {H : C₃ ⥤ V}

/-- The multiplicative cocycle of composition norms. The four defects
compare FIXED composition isomorphisms `ν`, associative on the nose, with
arbitrary compatible ones `κ`; the first defect is measured after the
outgoing functor. -/
theorem composition_norm_cocycle
    {Pg : DualityFunctor D₀ D₁} {Pf : DualityFunctor D₁ D₂} {Pt : DualityFunctor D₂ D₃}
    {Pfg : DualityFunctor D₀ D₂} {Ptf : DualityFunctor D₁ D₃} {Ptfg : DualityFunctor D₀ D₃}
    (ν₁ : Pg.functor ⋙ Pf.functor ≅ Pfg.functor)
    (ν₂ : Pfg.functor ⋙ Pt.functor ≅ Ptfg.functor)
    (ν₃ : Pf.functor ⋙ Pt.functor ≅ Ptf.functor)
    (ν₄ : Pg.functor ⋙ Ptf.functor ≅ Ptfg.functor)
    (hassoc : ∀ X : C₀, Pt.functor.map (ν₁.hom.app X) ≫ ν₂.hom.app X =
      ν₃.hom.app (Pg.functor.obj X) ≫ ν₄.hom.app X)
    (κ₁ : Pg.CompositionComparison Pf Pfg) (κ₂ : Pfg.CompositionComparison Pt Ptfg)
    (κ₃ : Pf.CompositionComparison Pt Ptf) (κ₄ : Pg.CompositionComparison Ptf Ptfg)
    {c₁ d₁ c₂ d₂ c₃ d₃ c₄ d₄ : ℝ}
    (h₁ : ScalarPair H D₃ (Functor.whiskerRight (ν₁.inv ≫ κ₁.iso.hom) Pt.functor) c₁ d₁)
    (h₂ : ScalarPair H D₃ (ν₂.inv ≫ κ₂.iso.hom) c₂ d₂)
    (h₃ : ScalarPair H D₃ (ν₃.inv ≫ κ₃.iso.hom) c₃ d₃)
    (h₄ : ScalarPair H D₃ (ν₄.inv ≫ κ₄.iso.hom) c₄ d₄)
    (hrig : ∀ τ : Ptfg.functor ⟶ Ptfg.functor, ∃ c d : ℝ, ScalarPair H D₃ τ c d)
    (hc0 : ∃ X : C₀, ¬ IsZero (H.obj (Ptfg.functor.obj X)))
    (hd0 : ∃ X : C₀, ¬ IsZero (H.obj (D₃.obj (Ptfg.functor.obj X)))) :
    c₁ * d₁ * (c₂ * d₂) = c₃ * d₃ * (c₄ * d₄) := by
  -- the two compatible composites and their compatible ratio
  let K := compatibleTrans (compatibleWhiskerRight (compositionCompatible κ₁) Pt)
    (compositionCompatible κ₂)
  let K' := compatibleTrans (compatibleAssoc Pg Pf Pt)
    (compatibleTrans (compatibleWhiskerLeft Pg (compositionCompatible κ₃))
      (compositionCompatible κ₄))
  let ε := compatibleTrans (compatibleSymm K) K'
  obtain ⟨a, b, hab⟩ := hrig ε.iso.hom
  have hn := compatible_norm_one ε hab (nonzero_dual_source hd0)
  -- the first side: transported first defect followed by the second
  let L : Ptfg.functor ⟶ Ptfg.functor :=
    (ν₂.inv ≫ Functor.whiskerRight (ν₁.inv ≫ κ₁.iso.hom) Pt.functor ≫ ν₂.hom) ≫
      (ν₂.inv ≫ κ₂.iso.hom)
  have hL : ScalarPair H D₃ L (c₁ * c₂) (d₁ * d₂) :=
    scalarPair_comp (scalarPair_conj ν₂ h₁) h₂
  -- the second side: transported third defect followed by the fourth
  let R : Ptfg.functor ⟶ Ptfg.functor :=
    (ν₄.inv ≫ Functor.whiskerLeft Pg.functor (ν₃.inv ≫ κ₃.iso.hom) ≫ ν₄.hom) ≫
      (ν₄.inv ≫ κ₄.iso.hom)
  have hR : ScalarPair H D₃ R (c₃ * c₄) (d₃ * d₄) :=
    scalarPair_comp (scalarPair_conj ν₄ (scalarPair_whiskerLeft Pg.functor h₃)) h₄
  have hLR : L ≫ ε.iso.hom = R := by
    ext X
    have hX := hassoc X
    change (((ν₂.app X).inv ≫ Pt.functor.map ((ν₁.app X).inv ≫ (κ₁.iso.app X).hom) ≫
        (ν₂.app X).hom) ≫ (ν₂.app X).inv ≫ (κ₂.iso.app X).hom) ≫
        ((κ₂.iso.app X).inv ≫ Pt.functor.map (κ₁.iso.app X).inv) ≫
          𝟙 _ ≫ (κ₃.iso.app (Pg.functor.obj X)).hom ≫ (κ₄.iso.app X).hom =
      ((ν₄.app X).inv ≫ ((ν₃.app (Pg.functor.obj X)).inv ≫
        (κ₃.iso.app (Pg.functor.obj X)).hom) ≫ (ν₄.app X).hom) ≫
        (ν₄.app X).inv ≫ (κ₄.iso.app X).hom
    change Pt.functor.map (ν₁.app X).hom ≫ (ν₂.app X).hom =
      (ν₃.app (Pg.functor.obj X)).hom ≫ (ν₄.app X).hom at hX
    have hX' : (ν₂.app X).inv ≫ Pt.functor.map (ν₁.app X).inv =
        (ν₄.app X).inv ≫ (ν₃.app (Pg.functor.obj X)).inv := by
      rw [← cancel_epi (Pt.functor.map (ν₁.app X).hom ≫ (ν₂.app X).hom)]
      conv_rhs => rw [hX]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Pt.functor.map_comp,
        Iso.hom_inv_id, Pt.functor.map_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
    rw [← Pt.functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      reassoc_of% hX']
  have hcomp := scalarPair_comp hL hab
  rw [hLR] at hcomp
  have e1 := scalarPair_unique_left hcomp hR hc0
  have e2 := scalarPair_unique_right hcomp hR hd0
  calc c₁ * d₁ * (c₂ * d₂) = c₁ * d₁ * (c₂ * d₂) * (a * b) := by rw [hn, mul_one]
    _ = (c₁ * c₂ * a) * (d₁ * d₂ * b) := by ring
    _ = (c₃ * c₄) * (d₃ * d₄) := by rw [e1, e2]
    _ = c₃ * d₃ * (c₄ * d₄) := by ring

end Cocycle

end
end CompatibleNorms
end Submission.hs304_concrete_character_measures.Descent
