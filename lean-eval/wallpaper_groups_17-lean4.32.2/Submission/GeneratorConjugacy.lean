import Submission.FiniteGeneration

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Embed a crystallographic group into the ambient affine group. -/
def crystallographicAffineHom {d : ℕ} (G : CrystallographicGroup d) :
    G.1 →* AffineGroup d where
  toFun g := g.1.toAffineEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem crystallographicAffineHom_apply {d : ℕ}
    (G : CrystallographicGroup d) (g : G.1) :
    crystallographicAffineHom G g = g.1.toAffineEquiv :=
  rfl

/-- The image of a crystallographic group inside the affine group. -/
def affineImageSubgroup {d : ℕ} (G : CrystallographicGroup d) :
    Subgroup (AffineGroup d) :=
  (crystallographicAffineHom G).range

theorem mem_affineImageSubgroup {d : ℕ} (G : CrystallographicGroup d)
    (h : AffineGroup d) :
    h ∈ affineImageSubgroup G ↔
      ∃ g : G.1, g.1.toAffineEquiv = h :=
  Iff.rfl

/-- Conjugation by `φ` carries the chosen generators of `G₁` into `G₂`. -/
def GeneratorsConjugateInto {d : ℕ} (φ : AffineGroup d)
    (G₁ G₂ : CrystallographicGroup d) : Prop :=
  ∀ g : G₁.1, g ∈ crystallographicGenerators G₁ →
    φ * g.1.toAffineEquiv * φ⁻¹ ∈ affineImageSubgroup G₂

/-- A generator check extends to every element of the source group. -/
theorem conjugatesInto_of_generators {d : ℕ}
    (φ : AffineGroup d) (G₁ G₂ : CrystallographicGroup d)
    (hφ : GeneratorsConjugateInto φ G₁ G₂) (g : G₁.1) :
    φ * g.1.toAffineEquiv * φ⁻¹ ∈ affineImageSubgroup G₂ := by
  let f : G₁.1 →* AffineGroup d :=
    (MulAut.conj φ).toMonoidHom.comp (crystallographicAffineHom G₁)
  let H : Subgroup G₁.1 := (affineImageSubgroup G₂).comap f
  have hgenerators :
      (crystallographicGenerators G₁ : Set G₁.1) ⊆ H := by
    intro x hx
    change φ * x.1.toAffineEquiv * φ⁻¹ ∈ affineImageSubgroup G₂
    exact hφ x hx
  have htop : H = ⊤ := by
    apply top_unique
    rw [← closure_crystallographicGenerators G₁]
    exact (Subgroup.closure_le H).mpr hgenerators
  have hg : g ∈ H := by
    rw [htop]
    exact Subgroup.mem_top g
  exact hg

/--
Affine equivalence is determined by two finite generator checks, one in each
direction.
-/
theorem affinelyEquivalent_iff_generators {d : ℕ}
    (G₁ G₂ : CrystallographicGroup d) :
    AffinelyEquivalent G₁.1 G₂.1 ↔
      ∃ φ : AffineGroup d,
        GeneratorsConjugateInto φ G₁ G₂ ∧
          GeneratorsConjugateInto φ⁻¹ G₂ G₁ := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, ?_, ?_⟩
    · intro g _
      apply (mem_affineImageSubgroup G₂ _).mpr
      have hg :
          φ * g.1.toAffineEquiv * φ⁻¹ ∈
            {h : AffineGroup d |
              ∃ k ∈ G₁.1,
                h = φ * k.toAffineEquiv * φ⁻¹} :=
        ⟨g.1, g.property, rfl⟩
      rw [hφ] at hg
      rcases hg with ⟨k, hk, heq⟩
      exact ⟨⟨k, hk⟩, heq.symm⟩
    · intro g _
      apply (mem_affineImageSubgroup G₁ _).mpr
      have hg :
          g.1.toAffineEquiv ∈
            {h : AffineGroup d |
              ∃ k ∈ G₂.1, h = k.toAffineEquiv} :=
        ⟨g.1, g.property, rfl⟩
      rw [← hφ] at hg
      rcases hg with ⟨k, hk, heq⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [heq]
      group
  · rintro ⟨φ, hforward, hback⟩
    refine ⟨φ, ?_⟩
    ext h
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hmem :=
        conjugatesInto_of_generators φ G₁ G₂ hforward
          (⟨g, hg⟩ : G₁.1)
      rcases (mem_affineImageSubgroup G₂ _).mp hmem with ⟨k, hk⟩
      exact ⟨k.1, k.property, hk.symm⟩
    · rintro ⟨g, hg, rfl⟩
      have hmem :=
        conjugatesInto_of_generators φ⁻¹ G₂ G₁ hback
          (⟨g, hg⟩ : G₂.1)
      rcases (mem_affineImageSubgroup G₁ _).mp hmem with ⟨k, hk⟩
      refine ⟨k.1, k.property, ?_⟩
      rw [hk]
      group

end

end Submission.Catalogue
