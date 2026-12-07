import Submission.Normalization

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- The linear part on the normalized affine image. -/
def normalizedLinearPartHom {d : ℕ} (G : CrystallographicGroup d) :
    normalizedAffineImage G →* (E d ≃ₗ[ℝ] E d) :=
  (AffineEquiv.linearHom : AffineGroup d →* E d ≃ₗ[ℝ] E d).comp
    (normalizedAffineImage G).subtype

@[simp]
theorem normalizedLinearPartHom_apply {d : ℕ}
    (G : CrystallographicGroup d) (h : normalizedAffineImage G) :
    normalizedLinearPartHom G h = h.1.linear :=
  rfl

/-- The normalized point group is finite. -/
theorem normalizedLinearPart_range_finite {d : ℕ}
    (G : CrystallographicGroup d) :
    ((normalizedLinearPartHom G).range :
      Set (E d ≃ₗ[ℝ] E d)).Finite := by
  let e := normalizingLinear G
  refine
    ((linearParts_finite G).image
      (fun A : E d ≃ₗ[ℝ] E d => e * A * e⁻¹)).subset ?_
  rintro A ⟨h, hh, rfl⟩
  rcases (mem_normalizedAffineImage_iff G h.1).mp h.property with
    ⟨g, hg⟩
  let B : E d ≃ₗ[ℝ] E d := linearPart g.1
  refine ⟨B, ⟨g.1, g.property, rfl⟩, ?_⟩
  change e * B * e⁻¹ = h.1.linear
  rw [hg]
  rfl

/-- Every element of the normalized point group has finite order. -/
theorem normalizedPointGroup_isOfFinOrder {d : ℕ}
    (G : CrystallographicGroup d)
    (A : (normalizedLinearPartHom G).range) :
    IsOfFinOrder (A : E d ≃ₗ[ℝ] E d) := by
  letI : Fintype ((normalizedLinearPartHom G).range) :=
    (normalizedLinearPart_range_finite G).fintype
  exact
    ((normalizedLinearPartHom G).range.subtype).isOfFinOrder
      (isOfFinOrder_of_finite A)

/-- Standard translations as a subgroup of the normalized affine image. -/
def normalizedTranslationSubgroup {d : ℕ}
    (G : CrystallographicGroup d) :
    Subgroup (normalizedAffineImage G) :=
  (affineImageSubgroup (standardCrystallographicGroup d)).comap
    (normalizedAffineImage G).subtype

/-- The normalized linear-part kernel is precisely the standard translations. -/
theorem normalizedLinearPartHom_ker {d : ℕ}
    (G : CrystallographicGroup d) :
    (normalizedLinearPartHom G).ker = normalizedTranslationSubgroup G := by
  ext h
  constructor
  · intro hh
    change
      h.1 ∈ affineImageSubgroup (standardCrystallographicGroup d)
    have hhlinear : h.1.linear = 1 := by
      exact hh
    rcases (mem_normalizedAffineImage_iff G h.1).mp h.property with
      ⟨g, hg⟩
    let e := normalizingLinear G
    have hconjlinear :
        h.1.linear = e * g.1.toAffineEquiv.linear * e⁻¹ := by
      rw [hg]
      rfl
    have hglinear : g.1.toAffineEquiv.linear = 1 := by
      calc
        g.1.toAffineEquiv.linear =
            e⁻¹ * (e * g.1.toAffineEquiv.linear * e⁻¹) * e := by
          group
        _ = e⁻¹ * h.1.linear * e := by rw [hconjlinear]
        _ = 1 := by rw [hhlinear]; group
    have hgker : g ∈ (intrinsicPointGroupHom G).ker := by
      change intrinsicPointGroupHom G g = 1
      apply LinearEquiv.ext
      intro v
      apply Subtype.ext
      change g.1.toAffineEquiv.linear (v : E d) = (v : E d)
      rw [hglinear]
      rfl
    rcases (mem_ker_intrinsicPointGroupHom_iff G g).mp hgker with
      ⟨v, hv⟩
    have hev :
        e (v : E d) ∈ standardLattice d :=
      (normalizingLinear_mem_standardLattice_iff
        G (v : E d)).mp v.property
    let w : standardLattice d := ⟨e (v : E d), hev⟩
    let t : EuclideanIsom d := translation (w : E d)
    have ht : t ∈ standardTranslationGroup d := by
      exact ⟨Multiplicative.ofAdd w, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    change t.toAffineEquiv = h.1
    rw [hg, hv]
    dsimp [t, w, e, normalizingAffine]
    exact
      (linearEquiv_conjugates_translation
        (normalizingLinear G) (v : E d)).symm
  · intro hh
    change normalizedLinearPartHom G h = 1
    change h.1.linear = 1
    change
      h.1 ∈ affineImageSubgroup (standardCrystallographicGroup d) at hh
    rcases hh with ⟨t, ht⟩
    rw [← ht]
    change t.1.toAffineEquiv.linear = 1
    rcases t.property with ⟨v, hv⟩
    rw [← hv]
    rfl

/-- Standard translations are normal in every normalized affine image. -/
instance normalizedTranslationSubgroup_normal {d : ℕ}
    (G : CrystallographicGroup d) :
    (normalizedTranslationSubgroup G).Normal := by
  rw [← normalizedLinearPartHom_ker G]
  infer_instance

/-- The normalized quotient by translations is its finite point group. -/
noncomputable def quotientNormalizedTranslationsEquivPointGroup
    {d : ℕ} (G : CrystallographicGroup d) :
    normalizedAffineImage G ⧸ normalizedTranslationSubgroup G ≃*
      (normalizedLinearPartHom G).range := by
  exact
    (QuotientGroup.quotientMulEquivOfEq
      (normalizedLinearPartHom_ker G).symm).trans
      (QuotientGroup.quotientKerEquivRange (normalizedLinearPartHom G))

end

end Submission.Catalogue
