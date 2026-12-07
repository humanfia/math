import Submission.Equivalence
import Submission.Crystallographic
import Submission.Structure
import Submission.TranslationLattice
import Submission.PointGroup
import Submission.GeneratorConjugacy
import Submission.Normalization
import Submission.NormalizedExtension
import Submission.CrystallographicRestriction
import Submission.PlanarPointGroup
import Submission.PlanarReduction
import Submission.NormalizedResidue
import Submission.IntegralPointGroup
import Submission.ModularPointGroup
import Submission.IntegralReflection
import Submission.IntegralDihedral
import Submission.CoordinateTorus
import Submission.TorusMatrixCompatibility
import Submission.ResidueNormalization
import Submission.ResidueRelations
import Submission.ResidueOrbit
import Submission.FiniteCatalogue
import Submission.PointGroupCatalogue
import Submission.CocycleNormalization
import Submission.IntegralCocycle
import Submission.IntegralCocycleCases
import Submission.OrderTwoPointGroup
import Submission.OrientationNormalForm
import Submission.NormalizedDihedral
import Submission.DihedralMatrixNormalForm
import Submission.LowOrderDihedralNormalForm
import Submission.WallpaperNormalForm
import Submission.NormalFormAssembly
import Submission.WallpaperNormalFormCyclic
import Submission.WallpaperNormalFormDihedralOne
import Submission.WallpaperNormalFormDihedralTwo
import Submission.WallpaperNormalFormDihedralThree
import Submission.WallpaperNormalFormHighDihedral
import Submission.CanonicalGraph
import Submission.GaugeAffineImage
import Submission.PmgGraph
import Submission.WallpaperClassification
import Submission.CocycleRealization

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Helpers

def affineClasses (d : ℕ) : Set (Set (CrystallographicGroup d)) :=
  {S | ∃ G₀ : CrystallographicGroup d,
    S = {H | AffinelyEquivalent G₀.1 H.1}}

def affineClass (d : ℕ) (G₀ : CrystallographicGroup d) :
    Set (CrystallographicGroup d) :=
  {H | AffinelyEquivalent G₀.1 H.1}

theorem affineClass_eq_iff (d : ℕ) (G₁ G₂ : CrystallographicGroup d) :
    affineClass d G₁ = affineClass d G₂ ↔
      AffinelyEquivalent G₁.1 G₂.1 := by
  constructor
  · intro h
    have hG₂ : G₂ ∈ affineClass d G₂ :=
      affinelyEquivalent_refl G₂.1
    rw [← h] at hG₂
    exact hG₂
  · intro h
    ext H
    constructor
    · exact affinelyEquivalent_trans (affinelyEquivalent_symm h)
    · exact affinelyEquivalent_trans h

def affineSetoid (d : ℕ) : Setoid (CrystallographicGroup d) where
  r G₁ G₂ := AffinelyEquivalent G₁.1 G₂.1
  iseqv := {
    refl := fun G => affinelyEquivalent_refl G.1
    symm := fun h => affinelyEquivalent_symm h
    trans := fun h₁₂ h₂₃ => affinelyEquivalent_trans h₁₂ h₂₃
  }

theorem affineSetoid_eq_ker (d : ℕ) :
    affineSetoid d = Setoid.ker (affineClass d) :=
  Setoid.ext fun G₁ G₂ => (affineClass_eq_iff d G₁ G₂).symm

theorem affineClasses_eq_range (d : ℕ) :
    affineClasses d = Set.range (affineClass d) := by
  ext S
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, hG.symm⟩
  · rintro ⟨G, hG⟩
    exact ⟨G, hG.symm⟩

theorem encard_eq_of_equiv_fin {α : Type*} (s : Set α) (n : ℕ)
    (e : s ≃ Fin n) : s.encard = n := by
  change ENat.card s = n
  rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Finite data identifying the affine-conjugacy classes with 17 labels. -/
structure ClassificationCertificate where
  affine : affineClasses 2 ≃ Fin 17

/-- The same classification data on the canonical quotient by affine equivalence. -/
structure QuotientClassificationCertificate where
  affine : Quotient (Setoid.ker (affineClass 2)) ≃ Fin 17

/--
An explicit list of representatives. Exhaustiveness assigns every
crystallographic group to the list, while uniqueness proves that distinct
labels represent distinct affine-conjugacy classes.
-/
structure RepresentativeCertificate (α : Type*) (s : Setoid α) (n : ℕ) where
  representative : Fin n → α
  exhaustive : ∀ x, ∃ i, s.r x (representative i)
  unique : ∀ i j, s.r (representative i) (representative j) → i = j

/-- An exhaustive pairwise-inequivalent list identifies its quotient with `Fin n`. -/
noncomputable def RepresentativeCertificate.quotientEquivFin
    {α : Type*} {s : Setoid α} {n : ℕ}
    (c : RepresentativeCertificate α s n) : Quotient s ≃ Fin n := by
  symm
  refine Equiv.ofBijective (fun i => Quotient.mk s (c.representative i)) ?_
  constructor
  · intro i j hij
    exact c.unique i j (Quotient.exact hij)
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    rcases c.exhaustive x with ⟨i, hi⟩
    exact ⟨i, (Quotient.sound hi).symm⟩

/-- The wallpaper-group classification as 17 exhaustive, inequivalent representatives. -/
structure RepresentativeClassificationCertificate where
  affine :
    RepresentativeCertificate (CrystallographicGroup 2) (affineSetoid 2) 17

/--
The 17 representatives with exhaustiveness and uniqueness stated only on
their chosen finite generating sets.
-/
structure GeneratorClassificationCertificate where
  representative : Fin 17 → CrystallographicGroup 2
  exhaustive :
    ∀ G : CrystallographicGroup 2,
      ∃ i φ,
        Catalogue.GeneratorsConjugateInto φ G (representative i) ∧
          Catalogue.GeneratorsConjugateInto φ⁻¹ (representative i) G
  unique :
    ∀ i j φ,
      Catalogue.GeneratorsConjugateInto φ
        (representative i) (representative j) →
      Catalogue.GeneratorsConjugateInto φ⁻¹
        (representative j) (representative i) →
      i = j

noncomputable def
    GeneratorClassificationCertificate.toRepresentativeClassificationCertificate
    (c : GeneratorClassificationCertificate) :
    RepresentativeClassificationCertificate where
  affine := {
    representative := c.representative
    exhaustive := by
      intro G
      obtain ⟨i, φ, hforward, hback⟩ := c.exhaustive G
      refine ⟨i, ?_⟩
      exact
        (Catalogue.affinelyEquivalent_iff_generators G
          (c.representative i)).mpr
          ⟨φ, hforward, hback⟩
    unique := by
      intro i j hij
      obtain ⟨φ, hforward, hback⟩ :=
        (Catalogue.affinelyEquivalent_iff_generators
          (c.representative i) (c.representative j)).mp hij
      exact c.unique i j φ hforward hback
  }

noncomputable def
    RepresentativeClassificationCertificate.toQuotientClassificationCertificate
    (c : RepresentativeClassificationCertificate) :
    QuotientClassificationCertificate where
  affine := by
    simpa only [← affineSetoid_eq_ker] using c.affine.quotientEquivFin

noncomputable def
    QuotientClassificationCertificate.toClassificationCertificate
    (c : QuotientClassificationCertificate) : ClassificationCertificate where
  affine :=
    (Equiv.setCongr (affineClasses_eq_range 2)).trans <|
      (Setoid.quotientKerEquivRange (affineClass 2)).symm.trans c.affine

/-- Reduce the numerical theorem to finite affine-classification data. -/
theorem wallpaperGroupsOfCertificate (c : ClassificationCertificate) :
    crystallographicCount 2 = 17 := by
  change (affineClasses 2).encard = 17
  exact encard_eq_of_equiv_fin (affineClasses 2) 17 c.affine

/-- Reduce the numerical theorem to a finite quotient classification. -/
theorem wallpaperGroupsOfQuotientCertificate
    (c : QuotientClassificationCertificate) :
    crystallographicCount 2 = 17 :=
  wallpaperGroupsOfCertificate c.toClassificationCertificate

/-- Reduce the numerical theorem to 17 exhaustive, inequivalent representatives. -/
theorem wallpaperGroupsOfRepresentativeCertificate
    (c : RepresentativeClassificationCertificate) :
    crystallographicCount 2 = 17 :=
  wallpaperGroupsOfQuotientCertificate
    c.toQuotientClassificationCertificate

/-- Reduce the theorem to an explicit finite-generator wallpaper catalogue. -/
theorem wallpaperGroupsOfGeneratorClassificationCertificate
    (c : GeneratorClassificationCertificate) :
    crystallographicCount 2 = 17 :=
  wallpaperGroupsOfRepresentativeCertificate
    c.toRepresentativeClassificationCertificate

end Submission.Helpers
