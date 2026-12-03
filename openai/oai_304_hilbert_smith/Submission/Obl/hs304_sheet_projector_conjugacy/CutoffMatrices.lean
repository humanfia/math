import Mathlib
import Submission.Obl.hs304_sheet_projector_conjugacy.NaturalCutoff

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]
  [HasBinaryBiproducts C]

/-- The constant circle matrix is defined on the double of every object. -/
def objectCircle (A : C) (z : Circle) : A ⊞ A ⟶ A ⊞ A :=
  (z : ℂ).re • 𝟙 _ + (z : ℂ).im • biprod.lift (-biprod.snd) biprod.fst

theorem objectCircle_naturality {A B : C} (f : A ⟶ B) (z : Circle) :
    biprod.map f f ≫ objectCircle B z =
      objectCircle A z ≫ biprod.map f f := by
  apply biprod.hom_ext <;>
    simp [objectCircle, Preadditive.comp_add, Preadditive.add_comp,
      Linear.comp_smul, Linear.smul_comp, Preadditive.comp_neg,
      Preadditive.neg_comp]

/-- A block matrix whose two coefficients are endomorphisms. -/
def doubleMatrix {A : C} (r s : A ⟶ A) : A ⊞ A ⟶ A ⊞ A :=
  biprod.lift (biprod.fst ≫ r - biprod.snd ≫ s)
    (biprod.fst ≫ s + biprod.snd ≫ r)

/-- The global matrix on a finite sum uses the constant phase of each label. -/
def finitePhaseMatrix {ι : Type} [Fintype ι] (B : ι → C) [HasBiproduct B]
    (z : ι → Circle) : (⨁ B) ⊞ (⨁ B) ⟶ (⨁ B) ⊞ (⨁ B) :=
  doubleMatrix (biproduct.map fun i => (z i : ℂ).re • 𝟙 (B i))
    (biproduct.map fun i => (z i : ℂ).im • 𝟙 (B i))

theorem finitePhaseMatrix_component {ι : Type} [Fintype ι]
    (B : ι → C) [HasBiproduct B] (z : ι → Circle) (i : ι) :
    biprod.map (biproduct.ι B i) (biproduct.ι B i) ≫ finitePhaseMatrix B z =
      objectCircle (B i) (z i) ≫ biprod.map (biproduct.ι B i) (biproduct.ι B i) := by
  apply biprod.hom_ext <;>
    simp [finitePhaseMatrix, doubleMatrix, objectCircle, Preadditive.comp_sub,
      Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_neg,
      Preadditive.neg_comp, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      sub_eq_add_neg, add_comm]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  (F : C ⥤ D) [F.Additive]

local instance cutoffMatrixPreservesBinary : PreservesBinaryBiproducts F :=
  preservesBinaryBiproducts_of_preservesBiproducts F

theorem mapBiprod_naturality {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    F.map (biprod.map f g) ≫ (F.mapBiprod A' B').hom =
      (F.mapBiprod A B).hom ≫ biprod.map (F.map f) (F.map g) := by
  apply biprod.hom_ext <;>
    simp [Functor.mapBiprod_hom, ← CategoryTheory.Functor.map_comp]

/-- Doubling a denominator remains split epimorphic after any additive functor. -/
def mapDoubleSplitEpi {A B : C} (f : A ⟶ B) (h : SplitEpi (F.map f)) :
    SplitEpi (F.map (biprod.map f f)) where
  section_ := (F.mapBiprod B B).hom ≫ biprod.map h.section_ h.section_ ≫
    (F.mapBiprod A A).inv
  id := by
    have hn := mapBiprod_naturality F f f
    have he : (F.mapBiprod A A).inv ≫ F.map (biprod.map f f) =
        biprod.map (F.map f) (F.map f) ≫ (F.mapBiprod B B).inv := by
      apply (cancel_mono (F.mapBiprod B B).hom).mp
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp] using
          congrArg (fun q => (F.mapBiprod A A).inv ≫ q) hn
    have hc : biprod.map h.section_ h.section_ ≫
        biprod.map (F.map f) (F.map f) = 𝟙 _ := by
      apply biprod.hom_ext <;> simp [Category.assoc, h.id]
    simp only [Category.assoc]
    rw [he, ← Category.assoc (biprod.map h.section_ h.section_), hc]
    simpa only [Category.id_comp] using (F.mapBiprod B B).hom_inv_id

/-- The doubled component inclusions still jointly detect maps after an
additive functor; no locality of arbitrary derived morphisms is used. -/
theorem map_double_biproduct_hom_ext {ι : Type} [Fintype ι]
    (B : ι → C) [HasBiproduct B] {Z : D}
    (f g : F.obj ((⨁ B) ⊞ (⨁ B)) ⟶ Z)
    (h : ∀ i, F.map (biprod.map (biproduct.ι B i) (biproduct.ι B i)) ≫ f =
      F.map (biprod.map (biproduct.ι B i) (biproduct.ι B i)) ≫ g) : f = g := by
  classical
  have ht : ∑ i : ι,
      biprod.map (biproduct.π B i) (biproduct.π B i) ≫
        biprod.map (biproduct.ι B i) (biproduct.ι B i) =
      𝟙 ((⨁ B) ⊞ (⨁ B)) := by
    apply biprod.hom_ext <;>
      simp [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
        ← Preadditive.comp_sum, biproduct.total]
  calc
    f = F.map (∑ i : ι, biprod.map (biproduct.π B i) (biproduct.π B i) ≫
        biprod.map (biproduct.ι B i) (biproduct.ι B i)) ≫ f := by
      rw [ht, CategoryTheory.Functor.map_id, Category.id_comp]
    _ = F.map (∑ i : ι, biprod.map (biproduct.π B i) (biproduct.π B i) ≫
        biprod.map (biproduct.ι B i) (biproduct.ι B i)) ≫ g := by
      simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp,
        Preadditive.sum_comp, Category.assoc]
      exact Finset.sum_congr rfl fun i hi => congrArg
        (fun q => F.map (biprod.map (biproduct.π B i) (biproduct.π B i)) ≫ q) (h i)
    _ = g := by rw [ht, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A natural comparison commutes with a finite-phase operation whenever
the doubled cutoff maps intertwine it and their row is split epimorphic. -/
theorem naturalEnd_commutes_of_finite_phase_cutoff {ι : Type} [Fintype ι]
    (B : ι → C) [HasBiproduct B] {A : C} (t : (⨁ B) ⟶ A)
    (ht : SplitEpi (F.map t)) (z : ι → Circle) (η : F ⟶ F)
    (u : F.obj (A ⊞ A) ⟶ F.obj (A ⊞ A))
    (h : ∀ i, F.map (objectCircle (B i) (z i)) ≫
        F.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) =
      F.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) ≫ u) :
    η.app (A ⊞ A) ≫ u = u ≫ η.app (A ⊞ A) := by
  let d := biprod.map t t
  letI : IsSplitEpi (F.map d) := ⟨⟨mapDoubleSplitEpi F t ht⟩⟩
  apply naturalEnd_commutes_of_epi_lift F η d (finitePhaseMatrix B z) u
  apply map_double_biproduct_hom_ext F B
  intro i
  have hc : biprod.map (biproduct.ι B i) (biproduct.ι B i) ≫ d =
      biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t) := by
    apply biprod.hom_ext <;> simp [d, Category.assoc]
  calc
    _ = F.map (objectCircle (B i) (z i)) ≫
        F.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) := by
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
      rw [finitePhaseMatrix_component]
      simp only [Category.assoc, hc, CategoryTheory.Functor.map_comp]
    _ = _ := (h i).trans (by
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, hc])

/-- A natural comparison transports any global-lift intertwining equation. -/
theorem natIso_conjugate_intertwiner {G : C ⥤ D} (e : F ≅ G)
    {A B : C} (w : B ⟶ B) (t : B ⟶ A) (s : G.obj A ⟶ G.obj A)
    (h : G.map w ≫ G.map t = G.map t ≫ s) :
    F.map w ≫ F.map t =
      F.map t ≫ (e.hom.app A ≫ s ≫ e.inv.app A) := by
  apply (cancel_mono (e.hom.app A)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [e.hom.naturality t, ← Category.assoc, e.hom.naturality w,
    Category.assoc, h, ← Category.assoc, ← e.hom.naturality t, Category.assoc]

/-- Two natural comparisons give the same finite-phase operation as soon
as the doubled cutoff row is epimorphic after the target functor. -/
theorem natIso_phase_conjugates_eq {ι : Type} [Fintype ι]
    (B : ι → C) [HasBiproduct B] {A : C} (t : (⨁ B) ⟶ A)
    (ht : SplitEpi (F.map t)) (z : ι → Circle)
    {G : C ⥤ D} (e₁ e₂ : F ≅ G)
    (s : G.obj (A ⊞ A) ⟶ G.obj (A ⊞ A))
    (h : ∀ i, G.map (objectCircle (B i) (z i)) ≫
        G.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) =
      G.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) ≫ s) :
    e₁.hom.app (A ⊞ A) ≫ s ≫ e₁.inv.app (A ⊞ A) =
      e₂.hom.app (A ⊞ A) ≫ s ≫ e₂.inv.app (A ⊞ A) := by
  let d := biprod.map t t
  letI : IsSplitEpi (F.map d) := ⟨⟨mapDoubleSplitEpi F t ht⟩⟩
  apply (cancel_epi (F.map d)).mp
  apply map_double_biproduct_hom_ext F B
  intro i
  have hc : biprod.map (biproduct.ι B i) (biproduct.ι B i) ≫ d =
      biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t) := by
    apply biprod.hom_ext <;> simp [d, Category.assoc]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, hc]
  simpa only [Category.assoc] using
    (natIso_conjugate_intertwiner F e₁ _ _ s (h i)).symm.trans
      (natIso_conjugate_intertwiner F e₂ _ _ s (h i))

end
end Submission.Obl.hs304_sheet_projector_conjugacy
