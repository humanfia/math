-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.BoundedExtensionClass
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-!
# Quasi-isomorphisms between complexes in an extension class

The cone criterion reduces preservation of a quasi-isomorphism to
preservation of acyclicity of its bounded below cone.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A cochain map is a quasi-isomorphism exactly when its cone is acyclic. -/
theorem quasiIso_iff_mappingCone_acyclic {L M : CochainComplex C ℤ} (f : L ⟶ M) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  change HomologicalComplex.quasiIso C (ComplexShape.up ℤ) f ↔ _
  rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

/-- An extension class stable under binary biproducts contains the terms
of the cone of a map between its complexes. -/
theorem mappingCone_terms_property (P : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hsum : ∀ A B : C, P A → P B → P (A ⊞ B))
    {L M : CochainComplex C ℤ} (f : L ⟶ M)
    (hL : ∀ n : ℤ, P (L.X n)) (hM : ∀ n : ℤ, P (M.X n)) :
    ∀ n : ℤ, P ((CochainComplex.mappingCone f).X n) := by
  intro n
  exact hiso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm
    (hsum _ _ (hL (n + 1)) (hM n))

/-- A cone of bounded below complexes is bounded below. -/
theorem mappingCone_isStrictlyGE {L M : CochainComplex C ℤ} (f : L ⟶ M)
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b] :
    (CochainComplex.mappingCone f).IsStrictlyGE (b - 1) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  apply (CochainComplex.mappingCone.isZero_X_iff f n).mpr
  exact ⟨L.isZero_of_isStrictlyGE b (n + 1) (by omega),
    M.isZero_of_isStrictlyGE b n (by omega)⟩

/-- On bounded below complexes in an extension class, an additive functor
preserves quasi-isomorphisms if it preserves the class's short exact sequences. -/
theorem map_quasiIso_of_extensionClass (F : C ⥤ D) [F.Additive]
    (P : C → Prop) (hzero : ∀ A : C, IsZero A → P A)
    (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hsum : ∀ A B : C, P A → P B → P (A ⊞ B))
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hmap : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    {L M : CochainComplex C ℤ} (f : L ⟶ M) [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b]
    (hL : ∀ n : ℤ, P (L.X n)) (hM : ∀ n : ℤ, P (M.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have : (CochainComplex.mappingCone f).IsStrictlyGE (b - 1) :=
    mappingCone_isStrictlyGE f b
  have hcone := map_bounded_acyclic_of_extensionClass F P hzero hquot hmap
    (CochainComplex.mappingCone f) (b - 1)
    ((quasiIso_iff_mappingCone_acyclic f).mp inferInstance)
    (mappingCone_terms_property P hiso hsum f hL hM)
  apply (quasiIso_iff_mappingCone_acyclic _).mpr
  intro n
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (IsZero.of_iso ((hcone n).isZero_homology)
      ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
        (CochainComplex.mappingCone.mapHomologicalComplexIso f F).symm))

end

end Submission.Lib.HS304SheafCharacters
