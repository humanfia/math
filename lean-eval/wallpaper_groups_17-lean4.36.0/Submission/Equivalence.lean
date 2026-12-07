import ChallengeDeps

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Helpers

private def affineImage {d : ℕ} (G : Subgroup (EuclideanIsom d)) :
    Set (AffineGroup d) :=
  {h | ∃ g ∈ G, h = g.toAffineEquiv}

private def conjugateAffineImage {d : ℕ} (φ : AffineGroup d)
    (G : Subgroup (EuclideanIsom d)) : Set (AffineGroup d) :=
  {h | ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹}

private theorem conjugateAffineImage_refl {d : ℕ}
    (G : Subgroup (EuclideanIsom d)) :
    conjugateAffineImage (1 : AffineGroup d) G = affineImage G := by
  ext h
  simp [conjugateAffineImage, affineImage]

private theorem conjugateAffineImage_symm {d : ℕ}
    {G₁ G₂ : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ : conjugateAffineImage φ G₁ = affineImage G₂) :
    conjugateAffineImage φ⁻¹ G₂ = affineImage G₁ := by
  ext h
  constructor
  · rintro ⟨g₂, hg₂, rfl⟩
    have hg₂' : g₂.toAffineEquiv ∈ affineImage G₂ :=
      ⟨g₂, hg₂, rfl⟩
    rw [← hφ] at hg₂'
    rcases hg₂' with ⟨g₁, hg₁, hg₁'⟩
    refine ⟨g₁, hg₁, ?_⟩
    rw [hg₁']
    group
  · rintro ⟨g₁, hg₁, rfl⟩
    have hg₁' : φ * g₁.toAffineEquiv * φ⁻¹ ∈
        conjugateAffineImage φ G₁ :=
      ⟨g₁, hg₁, rfl⟩
    rw [hφ] at hg₁'
    rcases hg₁' with ⟨g₂, hg₂, hg₂'⟩
    refine ⟨g₂, hg₂, ?_⟩
    rw [← hg₂']
    group

private theorem conjugateAffineImage_trans {d : ℕ}
    {G₁ G₂ G₃ : Subgroup (EuclideanIsom d)}
    {φ ψ : AffineGroup d}
    (hφ : conjugateAffineImage φ G₁ = affineImage G₂)
    (hψ : conjugateAffineImage ψ G₂ = affineImage G₃) :
    conjugateAffineImage (ψ * φ) G₁ = affineImage G₃ := by
  ext h
  constructor
  · rintro ⟨g₁, hg₁, rfl⟩
    have hg₁' : φ * g₁.toAffineEquiv * φ⁻¹ ∈
        conjugateAffineImage φ G₁ :=
      ⟨g₁, hg₁, rfl⟩
    rw [hφ] at hg₁'
    rcases hg₁' with ⟨g₂, hg₂, hg₂'⟩
    have hg₂'' : ψ * g₂.toAffineEquiv * ψ⁻¹ ∈
        conjugateAffineImage ψ G₂ :=
      ⟨g₂, hg₂, rfl⟩
    rw [hψ] at hg₂''
    rcases hg₂'' with ⟨g₃, hg₃, hg₃'⟩
    refine ⟨g₃, hg₃, ?_⟩
    rw [← hg₃', ← hg₂']
    group
  · rintro ⟨g₃, hg₃, rfl⟩
    have hg₃' : g₃.toAffineEquiv ∈ affineImage G₃ :=
      ⟨g₃, hg₃, rfl⟩
    rw [← hψ] at hg₃'
    rcases hg₃' with ⟨g₂, hg₂, hg₂'⟩
    have hg₂'' : g₂.toAffineEquiv ∈ affineImage G₂ :=
      ⟨g₂, hg₂, rfl⟩
    rw [← hφ] at hg₂''
    rcases hg₂'' with ⟨g₁, hg₁, hg₁'⟩
    refine ⟨g₁, hg₁, ?_⟩
    rw [hg₂', hg₁']
    group

theorem affinelyEquivalent_refl {d : ℕ}
    (G : Subgroup (EuclideanIsom d)) : AffinelyEquivalent G G := by
  change ∃ φ, conjugateAffineImage φ G = affineImage G
  exact ⟨1, conjugateAffineImage_refl G⟩

theorem affinelyEquivalent_symm {d : ℕ}
    {G₁ G₂ : Subgroup (EuclideanIsom d)}
    (h₁₂ : AffinelyEquivalent G₁ G₂) : AffinelyEquivalent G₂ G₁ := by
  change (∃ φ, conjugateAffineImage φ G₁ = affineImage G₂) at h₁₂
  rcases h₁₂ with ⟨φ, hφ⟩
  change ∃ ψ, conjugateAffineImage ψ G₂ = affineImage G₁
  exact ⟨φ⁻¹, conjugateAffineImage_symm hφ⟩

theorem affinelyEquivalent_trans {d : ℕ}
    {G₁ G₂ G₃ : Subgroup (EuclideanIsom d)}
    (h₁₂ : AffinelyEquivalent G₁ G₂)
    (h₂₃ : AffinelyEquivalent G₂ G₃) : AffinelyEquivalent G₁ G₃ := by
  change (∃ φ, conjugateAffineImage φ G₁ = affineImage G₂) at h₁₂
  change (∃ ψ, conjugateAffineImage ψ G₂ = affineImage G₃) at h₂₃
  rcases h₁₂ with ⟨φ, hφ⟩
  rcases h₂₃ with ⟨ψ, hψ⟩
  change ∃ χ, conjugateAffineImage χ G₁ = affineImage G₃
  exact ⟨ψ * φ, conjugateAffineImage_trans hφ hψ⟩

end Submission.Helpers
