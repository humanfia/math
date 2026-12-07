import Submission.GeneratorConjugacy

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- A linear change of coordinates carrying the intrinsic lattice to `ℤᵈ`. -/
def normalizingLinear {d : ℕ} (G : CrystallographicGroup d) :
    E d ≃ₗ[ℝ] E d :=
  basisChange (translationLatticeBasis G) (standardBasis d)

/-- The corresponding affine change of coordinates. -/
def normalizingAffine {d : ℕ} (G : CrystallographicGroup d) :
    AffineGroup d :=
  (normalizingLinear G).toAffineEquiv

/-- The normalizing map identifies the intrinsic and standard lattices. -/
theorem normalizingLinear_mem_standardLattice_iff
    {d : ℕ} (G : CrystallographicGroup d) (v : E d) :
    v ∈ translationLattice G.1 ↔
      normalizingLinear G v ∈ standardLattice d := by
  rw [← basisLattice_translationLatticeBasis G]
  exact
    basisChange_mem_basisLattice_iff
      (translationLatticeBasis G) (standardBasis d) v

@[simp]
theorem basisTranslationGroup_standardBasis (d : ℕ) :
    basisTranslationGroup (standardBasis d) = standardTranslationGroup d :=
  rfl

/-- All intrinsic-lattice translations are elements of the original group. -/
theorem basisTranslationGroup_translationLatticeBasis_le
    {d : ℕ} (G : CrystallographicGroup d) :
    basisTranslationGroup (translationLatticeBasis G) ≤ G.1 := by
  rintro _ ⟨v, rfl⟩
  change translation (v.toAdd : E d) ∈ G.1
  have hv : (v.toAdd : E d) ∈ translationLattice G.1 := by
    rw [← basisLattice_translationLatticeBasis G]
    exact v.property
  exact hv

/-- Normalization carries intrinsic translations precisely to `ℤᵈ` translations. -/
theorem normalizingAffine_conjugates_intrinsicTranslations
    {d : ℕ} (G : CrystallographicGroup d) :
    {h : AffineGroup d |
        ∃ g ∈ basisTranslationGroup (translationLatticeBasis G),
          h = normalizingAffine G *
            g.toAffineEquiv * (normalizingAffine G)⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ standardTranslationGroup d, h = g.toAffineEquiv} := by
  simpa [normalizingAffine, normalizingLinear] using
    linearEquiv_conjugates_basisTranslationGroup
      (translationLatticeBasis G) (standardBasis d)
      (normalizingLinear G)
      (basisChange_mem_basisLattice_iff
        (translationLatticeBasis G) (standardBasis d))

/-- The affine image after standard-lattice normalization. -/
def normalizedAffineImage {d : ℕ} (G : CrystallographicGroup d) :
    Subgroup (AffineGroup d) :=
  (affineImageSubgroup G).map
    (MulAut.conj (normalizingAffine G)).toMonoidHom

theorem mem_normalizedAffineImage_iff {d : ℕ}
    (G : CrystallographicGroup d) (h : AffineGroup d) :
    h ∈ normalizedAffineImage G ↔
      ∃ g : G.1,
        h = normalizingAffine G * g.1.toAffineEquiv *
          (normalizingAffine G)⁻¹ := by
  constructor
  · rintro ⟨a, ⟨g, hga⟩, hah⟩
    refine ⟨g, ?_⟩
    rw [← hah, ← hga]
    rfl
  · rintro ⟨g, rfl⟩
    refine ⟨g.1.toAffineEquiv, ⟨g, rfl⟩, ?_⟩
    rfl

/-- The normalized image contains every standard lattice translation. -/
theorem standardAffineTranslations_le_normalizedAffineImage
    {d : ℕ} (G : CrystallographicGroup d) :
    affineImageSubgroup (standardCrystallographicGroup d) ≤
      normalizedAffineImage G := by
  intro h hh
  have hright :
      h ∈ {a : AffineGroup d |
        ∃ g ∈ standardTranslationGroup d, a = g.toAffineEquiv} := by
    rcases hh with ⟨g, hg⟩
    exact ⟨g.1, g.property, hg.symm⟩
  rw [← normalizingAffine_conjugates_intrinsicTranslations G] at hright
  rcases hright with ⟨g, hg, hgh⟩
  change ∃ a, a ∈ affineImageSubgroup G ∧
    (MulAut.conj (normalizingAffine G)) a = h
  refine ⟨g.toAffineEquiv, ?_, ?_⟩
  · exact
      ⟨⟨g, basisTranslationGroup_translationLatticeBasis_le G hg⟩, rfl⟩
  · change normalizingAffine G * g.toAffineEquiv *
      (normalizingAffine G)⁻¹ = h
    exact hgh.symm

/-- Every normalized linear part preserves the standard integer lattice. -/
theorem normalizedAffineImage_linear_preserves_standardLattice
    {d : ℕ} (G : CrystallographicGroup d) {h : AffineGroup d}
    (hh : h ∈ normalizedAffineImage G) (v : E d) :
    v ∈ standardLattice d ↔ h.linear v ∈ standardLattice d := by
  change ∃ a, a ∈ affineImageSubgroup G ∧
    (MulAut.conj (normalizingAffine G)) a = h at hh
  rcases hh with ⟨a, ha, rfl⟩
  rcases ha with ⟨g, rfl⟩
  let e := normalizingLinear G
  have hlinear :
      (normalizingAffine G * g.1.toAffineEquiv *
          (normalizingAffine G)⁻¹).linear v =
        e (g.1.toAffineEquiv.linear (e.symm v)) := by
    rfl
  calc
    v ∈ standardLattice d ↔
        e.symm v ∈ translationLattice G.1 := by
      simpa [e] using
        (normalizingLinear_mem_standardLattice_iff
          G (e.symm v)).symm
    _ ↔ g.1.toAffineEquiv.linear (e.symm v) ∈
        translationLattice G.1 :=
      linearPart_preserves_translationLattice G.1 g.property (e.symm v)
    _ ↔ e (g.1.toAffineEquiv.linear (e.symm v)) ∈
        standardLattice d := by
      simpa [e] using
        normalizingLinear_mem_standardLattice_iff G
          (g.1.toAffineEquiv.linear (e.symm v))
    _ ↔
        (normalizingAffine G * g.1.toAffineEquiv *
          (normalizingAffine G)⁻¹).linear v ∈
            standardLattice d := by
      rw [hlinear]

/-- Equal normalized images imply affine equivalence of the original groups. -/
theorem affinelyEquivalent_of_normalizedAffineImage_eq
    {d : ℕ} {G H : CrystallographicGroup d}
    (hGH : normalizedAffineImage G = normalizedAffineImage H) :
    AffinelyEquivalent G.1 H.1 := by
  let φG := normalizingAffine G
  let φH := normalizingAffine H
  let ψ : AffineGroup d := φH⁻¹ * φG
  refine ⟨ψ, ?_⟩
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hnorm :
        φG * g.toAffineEquiv * φG⁻¹ ∈ normalizedAffineImage G := by
      apply (mem_normalizedAffineImage_iff G _).mpr
      exact ⟨⟨g, hg⟩, rfl⟩
    rw [hGH] at hnorm
    rcases (mem_normalizedAffineImage_iff H _).mp hnorm with
      ⟨k, hk⟩
    refine ⟨k.1, k.property, ?_⟩
    calc
      ψ * g.toAffineEquiv * ψ⁻¹ =
          φH⁻¹ * (φG * g.toAffineEquiv * φG⁻¹) * φH := by
        dsimp [ψ]
        group
      _ = φH⁻¹ * (φH * k.1.toAffineEquiv * φH⁻¹) * φH := by
        rw [hk]
      _ = k.1.toAffineEquiv := by group
  · rintro ⟨k, hk, rfl⟩
    have hnorm :
        φH * k.toAffineEquiv * φH⁻¹ ∈ normalizedAffineImage H := by
      apply (mem_normalizedAffineImage_iff H _).mpr
      exact ⟨⟨k, hk⟩, rfl⟩
    rw [← hGH] at hnorm
    rcases (mem_normalizedAffineImage_iff G _).mp hnorm with
      ⟨g, hg⟩
    refine ⟨g.1, g.property, ?_⟩
    calc
      k.toAffineEquiv =
          φH⁻¹ * (φH * k.toAffineEquiv * φH⁻¹) * φH := by
        group
      _ = φH⁻¹ * (φG * g.1.toAffineEquiv * φG⁻¹) * φH := by
        rw [hg]
      _ = ψ * g.1.toAffineEquiv * ψ⁻¹ := by
        dsimp [ψ]
        group

end

end Submission.Catalogue
