import Submission.Crystallographic

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Translation by arbitrary vectors, viewed as a homomorphism to the Euclidean group. -/
def translationHom (d : ℕ) : Multiplicative (E d) →* EuclideanIsom d where
  toFun v := translation v.toAdd
  map_one' := by
    ext x
    simp [translation]
  map_mul' v w := by
    ext x
    simp [translation, add_assoc]

@[simp]
theorem translationHom_apply {d : ℕ} (v : Multiplicative (E d)) :
    translationHom d v = translation v.toAdd :=
  rfl

@[simp]
theorem translation_zero {d : ℕ} :
    translation (0 : E d) = 1 := by
  ext x
  simp [translation]

@[simp]
theorem translation_add {d : ℕ} (v w : E d) :
    translation (v + w) = translation v * translation w := by
  ext x
  simp [translation, add_assoc]

theorem translation_zsmul {d : ℕ} (n : ℤ) (v : E d) :
    translation (n • v) = (translation v) ^ n := by
  change translationHom d (Multiplicative.ofAdd (n • v)) =
    (translationHom d (Multiplicative.ofAdd v)) ^ n
  rw [ofAdd_zsmul, map_zpow]

/-- The vector in an `IsTranslationBy` witness determines the isometry uniquely. -/
theorem eq_translation_of_isTranslationBy {d : ℕ}
    {g : EuclideanIsom d} {v : E d} (h : IsTranslationBy g v) :
    g = translation v := by
  ext x
  rw [h x]
  simp [translation, add_comm]

/--
If a subgroup contains translations by the vectors of a basis, it contains
translations by their entire integer span.
-/
theorem translation_mem_of_mem_basisLattice {d : ℕ}
    (G : Subgroup (EuclideanIsom d))
    (b : Module.Basis (Fin d) ℝ (E d))
    (hb : ∀ i, translation (b i) ∈ G)
    {v : E d} (hv : v ∈ basisLattice b) :
    translation v ∈ G := by
  change v ∈ Submodule.span ℤ (Set.range b) at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact hb i
  | zero =>
      rw [translation_zero]
      exact G.one_mem
  | add x y _ _ hx hy =>
      rw [translation_add]
      exact G.mul_mem hx hy
  | smul n x _ hx =>
      rw [translation_zsmul]
      exact G.zpow_mem hx n

/--
The challenge's cocompactness witness yields a full basis whose integer
translation subgroup is contained in the crystallographic group.
-/
theorem exists_basisTranslationGroup_le {d : ℕ}
    (G : CrystallographicGroup d) :
    ∃ b : Module.Basis (Fin d) ℝ (E d),
      basisTranslationGroup b ≤ G.1 := by
  rcases G.2.cocompact with ⟨v, hv, htranslations⟩
  have hcard :
      Fintype.card (Fin d) = Module.finrank ℝ (E d) := by
    simp
  let b : Module.Basis (Fin d) ℝ (E d) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  have hb : ∀ i, translation (b i) ∈ G.1 := by
    intro i
    rcases htranslations i with ⟨g, hg, hgv⟩
    rw [eq_translation_of_isTranslationBy hgv] at hg
    simpa [b] using hg
  refine ⟨b, ?_⟩
  rintro g ⟨w, rfl⟩
  change translation (w.toAdd : E d) ∈ G.1
  exact translation_mem_of_mem_basisLattice G.1 b hb w.toAdd.property

end

end Submission.Catalogue
