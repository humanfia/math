import Submission.CanonicalGraph

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace IntegralTorusCocycle

variable {P Q : Type*} [Group P] [Group Q]

/--
The affine transformations encoded by an integral point-group
representation and its torus-valued translation cocycle.
-/
def affineSet (κ : IntegralTorusCocycle P) :
    Set (AffineGroup 2) :=
  {h | ∃ A : P,
    h.linear = integralGeneralLinearEquiv (κ.matrix A) ∧
      standardTorusMk 2 (h 0) = κ A}

/-- The cocycle graph determines its associated affine set. -/
theorem affineSet_eq_of_graph_eq
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (hgraph : κ.graph = eta.graph) :
    κ.affineSet = eta.affineSet := by
  ext h
  constructor
  · rintro ⟨A, hlinear, hresidue⟩
    have hpair :
        (κ.matrix A, κ A) ∈ eta.graph := by
      rw [← hgraph]
      exact ⟨A, rfl⟩
    rcases hpair with ⟨B, hB⟩
    have hmatrixRaw := congrArg Prod.fst hB
    change eta.matrix B = κ.matrix A at hmatrixRaw
    have hmatrix : κ.matrix A = eta.matrix B := hmatrixRaw.symm
    have htranslationRaw := congrArg Prod.snd hB
    change eta B = κ A at htranslationRaw
    have htranslation : κ A = eta B := htranslationRaw.symm
    exact
      ⟨B, hlinear.trans (congrArg integralGeneralLinearEquiv hmatrix),
        hresidue.trans htranslation⟩
  · rintro ⟨B, hlinear, hresidue⟩
    have hpair :
        (eta.matrix B, eta B) ∈ κ.graph := by
      rw [hgraph]
      exact ⟨B, rfl⟩
    rcases hpair with ⟨A, hA⟩
    have hmatrixRaw := congrArg Prod.fst hA
    change κ.matrix A = eta.matrix B at hmatrixRaw
    have hmatrix : eta.matrix B = κ.matrix A := hmatrixRaw.symm
    have htranslationRaw := congrArg Prod.snd hA
    change κ A = eta B at htranslationRaw
    have htranslation : eta B = κ A := htranslationRaw.symm
    exact
      ⟨A, hlinear.trans (congrArg integralGeneralLinearEquiv hmatrix),
        hresidue.trans htranslation⟩

end IntegralTorusCocycle

/-- The affine coordinate change represented by an integral basis change and an origin shift. -/
def gaugeAffine
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ) : AffineGroup 2 :=
  (translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
    (integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)).toAffineEquiv

/-- The normalized affine image after applying a gauge coordinate change. -/
def gaugeNormalizedAffineImage
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ) :
    Subgroup (AffineGroup 2) :=
  (normalizedAffineImage G).map
    (MulAut.conj (gaugeAffine γ c₀ c₁)).toMonoidHom

/-- The linear part of a gauge-conjugated affine transformation. -/
theorem gauge_conjugate_linear
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ)
    (h : AffineGroup 2) :
    (gaugeAffine γ c₀ c₁ * h *
        (gaugeAffine γ c₀ c₁)⁻¹).linear =
      integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ) *
        h.linear *
          (integralGeneralLinearEquiv
            (γ : GL (Fin 2) ℤ))⁻¹ := by
  change
    (1 * integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)) *
          h.linear *
        (1 * integralGeneralLinearEquiv
          (γ : GL (Fin 2) ℤ))⁻¹ =
      integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ) *
        h.linear *
          (integralGeneralLinearEquiv
            (γ : GL (Fin 2) ℤ))⁻¹
  group

/-- Passing an integral linear coordinate change through the torus quotient. -/
theorem standardTorusMk_integralGeneralLinearEquiv
    (A : GL (Fin 2) ℤ) (v : E 2) :
    standardTorusMk 2 (integralGeneralLinearEquiv A v) =
      integralMatrixTorusMap
        (A : Matrix (Fin 2) (Fin 2) ℤ)
        (standardTorusMk 2 v) :=
  rfl

@[simp]
theorem specialLinearTorusEquiv_inv
    (γ : SL(2, ℤ)) :
    specialLinearTorusEquiv γ⁻¹ =
      (specialLinearTorusEquiv γ).symm := by
  ext t
  rfl

/-- The torus class of the translation coboundary attached to a real origin shift. -/
theorem standardTorusMk_sub_integralGeneralLinearEquiv
    (A : GL (Fin 2) ℤ) (c₀ c₁ : ℝ) :
    standardTorusMk 2
        (standardPlaneVector c₀ c₁ -
          integralGeneralLinearEquiv A
            (standardPlaneVector c₀ c₁)) =
      torusMatrixCoboundary
        (A : Matrix (Fin 2) (Fin 2) ℤ) c₀ c₁ := by
  rw [map_sub]
  rfl

/-- Translation part of a gauge-conjugated affine transformation, modulo the lattice. -/
theorem gauge_conjugate_residue
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ)
    (h : AffineGroup 2) :
    standardTorusMk 2
        ((gaugeAffine γ c₀ c₁ * h *
          (gaugeAffine γ c₀ c₁)⁻¹) 0) =
      specialLinearTorusEquiv γ (standardTorusMk 2 (h 0)) +
        standardTorusMk 2
          (standardPlaneVector c₀ c₁ -
            (integralGeneralLinearEquiv
                (γ : GL (Fin 2) ℤ) *
              h.linear *
                (integralGeneralLinearEquiv
                  (γ : GL (Fin 2) ℤ))⁻¹)
              (standardPlaneVector c₀ c₁)) := by
  let e : E 2 ≃ₗ[ℝ] E 2 :=
    integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)
  let c : E 2 := standardPlaneVector c₀ c₁
  let h' : AffineGroup 2 :=
    e.toAffineEquiv * h * e.toAffineEquiv⁻¹
  have hconjugate :
      gaugeAffine γ c₀ c₁ * h *
          (gaugeAffine γ c₀ c₁)⁻¹ =
        (translation c).toAffineEquiv * h' *
          (translation c).toAffineEquiv⁻¹ := by
    dsimp [gaugeAffine, h', e, c]
    group
  rw [hconjugate,
    standardTorusMk_translation_conjugate_apply_zero]
  have hzero : h' 0 = e (h 0) := by
    simp [h']
    rw [AffineEquiv.inv_def]
    change e.symm 0 = 0
    exact map_zero e.symm
  have hlinear :
      h'.linear = e * h.linear * e⁻¹ := by
    rfl
  rw [hzero, hlinear,
    standardTorusMk_integralGeneralLinearEquiv]
  rfl

private theorem gaugeConjugate_linear_of_pointGroup
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ)
    (A : (normalizedLinearPartHom G).range)
    (h : AffineGroup 2)
    (hlinear : h.linear = A.1) :
    (gaugeAffine γ c₀ c₁ * h *
        (gaugeAffine γ c₀ c₁)⁻¹).linear =
      integralGeneralLinearEquiv
        ((((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁).matrix A) := by
  rw [gauge_conjugate_linear, hlinear,
    normalizedPointGroup_eq_integralGeneralLinearEquiv]
  change
    integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ) *
          integralGeneralLinearEquiv
            (normalizedIntegralPointGroupHom G A) *
        (integralGeneralLinearEquiv
          (γ : GL (Fin 2) ℤ))⁻¹ =
      integralGeneralLinearEquiv
        ((γ : GL (Fin 2) ℤ) *
          normalizedIntegralPointGroupHom G A *
            (γ : GL (Fin 2) ℤ)⁻¹)
  change
    integralGeneralLinearEquivHom (γ : GL (Fin 2) ℤ) *
          integralGeneralLinearEquivHom
            (normalizedIntegralPointGroupHom G A) *
        (integralGeneralLinearEquivHom
          (γ : GL (Fin 2) ℤ))⁻¹ =
      integralGeneralLinearEquivHom
        ((γ : GL (Fin 2) ℤ) *
          normalizedIntegralPointGroupHom G A *
            (γ : GL (Fin 2) ℤ)⁻¹)
  simp only [map_mul, map_inv]

private theorem gaugeConjugate_residue_of_pointGroup
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ)
    (A : (normalizedLinearPartHom G).range)
    (h : AffineGroup 2)
    (hlinear : h.linear = A.1)
    (hresidue :
      standardTorusMk 2 (h 0) =
        normalizedTranslationResidue G A) :
    standardTorusMk 2
        ((gaugeAffine γ c₀ c₁ * h *
          (gaugeAffine γ c₀ c₁)⁻¹) 0) =
      (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁) A := by
  rw [gauge_conjugate_residue, hresidue]
  have hlinear' :=
    gaugeConjugate_linear_of_pointGroup
      G γ c₀ c₁ A h hlinear
  rw [gauge_conjugate_linear] at hlinear'
  rw [hlinear',
    standardTorusMk_sub_integralGeneralLinearEquiv]
  rfl

/-- Every element of a gauge-transformed normalized image has the encoded cocycle data. -/
theorem gaugeNormalizedAffineImage_subset_affineSet
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ) :
    gaugeNormalizedAffineImage G γ c₀ c₁ ≤
      (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁).affineSet := by
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨A, hlinear, hresidue⟩ :=
    (mem_normalizedAffineImage_iff_point_residue G h).mp hh
  exact
    ⟨A,
      gaugeConjugate_linear_of_pointGroup
        G γ c₀ c₁ A h hlinear,
      gaugeConjugate_residue_of_pointGroup
        G γ c₀ c₁ A h hlinear hresidue⟩

/-- An affine equivalence with a prescribed linear part differs by a translation. -/
theorem affineEquiv_eq_translation_mul_of_linear_eq
    (h k : AffineGroup 2)
    (hlinear : h.linear = k.linear) :
    h =
      (translation (h 0 - k 0)).toAffineEquiv * k := by
  apply AffineEquiv.ext
  intro x
  change h x = (h 0 - k 0) + k x
  have hhx : h x = h.linear x + h 0 := by
    simpa using h.map_vadd (0 : E 2) x
  have hkx : k x = k.linear x + k 0 := by
    simpa using k.map_vadd (0 : E 2) x
  rw [hhx, hkx, hlinear]
  abel

/-- Gauge-transformed normalized images still contain all standard translations. -/
theorem standardTranslation_mem_gaugeNormalizedAffineImage
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ)
    (v : E 2) (hv : v ∈ standardLattice 2) :
    (translation v).toAffineEquiv ∈
      gaugeNormalizedAffineImage G γ c₀ c₁ := by
  let e : E 2 ≃ₗ[ℝ] E 2 :=
    integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)
  let w : E 2 := e.symm v
  have hw : w ∈ standardLattice 2 := by
    change
      integralMatrixLinearMap
        (↑(γ : GL (Fin 2) ℤ)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℤ) v ∈
        standardLattice 2
    exact
      integralMatrixLinearMap_mem_standardLattice
        (↑(γ : GL (Fin 2) ℤ)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℤ) v hv
  have htStandard :
      (translation w).toAffineEquiv ∈
        affineImageSubgroup (standardCrystallographicGroup 2) := by
    refine ⟨⟨translation w, ?_⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd ⟨w, hw⟩, rfl⟩
  have htNormalized :
      (translation w).toAffineEquiv ∈ normalizedAffineImage G :=
    standardAffineTranslations_le_normalizedAffineImage G htStandard
  refine ⟨(translation w).toAffineEquiv, htNormalized, ?_⟩
  change
    gaugeAffine γ c₀ c₁ *
          (translation w).toAffineEquiv *
        (gaugeAffine γ c₀ c₁)⁻¹ =
      (translation v).toAffineEquiv
  have hew : e w = v := by
    exact e.apply_symm_apply v
  have he :=
    linearEquiv_conjugates_translation e w
  change
    ((translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
          e.toAffineEquiv) *
        (translation w).toAffineEquiv *
        ((translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
          e.toAffineEquiv)⁻¹ =
      (translation v).toAffineEquiv
  rw [show
      ((translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
          e.toAffineEquiv)⁻¹ =
        e.toAffineEquiv⁻¹ *
          (translation (standardPlaneVector c₀ c₁)).toAffineEquiv⁻¹ by
      group]
  calc
    _ =
        (translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
          (e.toAffineEquiv * (translation w).toAffineEquiv *
            e.toAffineEquiv⁻¹) *
          (translation (standardPlaneVector c₀ c₁)).toAffineEquiv⁻¹ := by
      group
    _ =
        (translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
          (translation (e w)).toAffineEquiv *
          (translation (standardPlaneVector c₀ c₁)).toAffineEquiv⁻¹ := by
      rw [he]
    _ = (translation v).toAffineEquiv := by
      rw [hew]
      have hcomm :
          (translation (standardPlaneVector c₀ c₁)).toAffineEquiv *
              (translation v).toAffineEquiv =
            (translation v).toAffineEquiv *
              (translation (standardPlaneVector c₀ c₁)).toAffineEquiv := by
        ext x
        simp [translation_apply, add_comm]
        abel
      rw [hcomm]
      group

/-- The cocycle affine set is exactly the corresponding gauge-transformed normalized image. -/
theorem gaugeNormalizedAffineImage_eq_affineSet
    (G : CrystallographicGroup 2)
    (γ : SL(2, ℤ)) (c₀ c₁ : ℝ) :
    (gaugeNormalizedAffineImage G γ c₀ c₁ : Set (AffineGroup 2)) =
      (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁).affineSet := by
  apply Set.Subset.antisymm
  · exact gaugeNormalizedAffineImage_subset_affineSet G γ c₀ c₁
  · rintro h ⟨A, hlinear, hresidue⟩
    let k : normalizedAffineImage G := normalizedAffineLift G A
    let k' : AffineGroup 2 :=
      gaugeAffine γ c₀ c₁ * k.1 *
        (gaugeAffine γ c₀ c₁)⁻¹
    have hk' :
        k' ∈ gaugeNormalizedAffineImage G γ c₀ c₁ := by
      exact ⟨k.1, k.property, rfl⟩
    have hkLinear :
        k.1.linear = A.1 :=
      normalizedAffineLift_linear G A
    have hk'Linear :
        k'.linear =
          integralGeneralLinearEquiv
            ((((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁).matrix A) :=
      gaugeConjugate_linear_of_pointGroup
        G γ c₀ c₁ A k.1 hkLinear
    have hk'Residue :
        standardTorusMk 2 (k' 0) =
          (((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates γ).shift c₀ c₁) A := by
      apply gaugeConjugate_residue_of_pointGroup
        G γ c₀ c₁ A k.1 hkLinear
      exact
        normalizedAffineLift_residue_unique G A k
          (normalizedAffineLift_linear G A)
    have hsameLinear : h.linear = k'.linear :=
      hlinear.trans hk'Linear.symm
    have hsameResidue :
        standardTorusMk 2 (h 0) =
          standardTorusMk 2 (k' 0) :=
      hresidue.trans hk'Residue.symm
    have hdiff :
        h 0 - k' 0 ∈ standardLattice 2 := by
      exact QuotientAddGroup.eq_iff_sub_mem.mp hsameResidue
    have ht :
        (translation (h 0 - k' 0)).toAffineEquiv ∈
          gaugeNormalizedAffineImage G γ c₀ c₁ :=
      standardTranslation_mem_gaugeNormalizedAffineImage
        G γ c₀ c₁ (h 0 - k' 0) hdiff
    rw [affineEquiv_eq_translation_mul_of_linear_eq h k' hsameLinear]
    exact (gaugeNormalizedAffineImage G γ c₀ c₁).mul_mem ht hk'

/--
Integral coordinate conjugation of a cocycle is realized by linear
conjugation of its associated affine set.
-/
theorem conjugate_affineSet_eq
    {P : Type*} [Group P]
    (κ : IntegralTorusCocycle P)
    (γ : SL(2, ℤ)) :
    {h : AffineGroup 2 |
      ∃ k ∈ κ.affineSet,
        h =
          (integralGeneralLinearEquiv
            (γ : GL (Fin 2) ℤ)).toAffineEquiv *
          k *
          (integralGeneralLinearEquiv
            (γ : GL (Fin 2) ℤ)).toAffineEquiv⁻¹} =
      (κ.conjugateCoordinates γ).affineSet := by
  let e : E 2 ≃ₗ[ℝ] E 2 :=
    integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)
  ext h
  constructor
  · rintro ⟨k, ⟨A, hkLinear, hkResidue⟩, rfl⟩
    refine ⟨A, ?_, ?_⟩
    · change
        e * k.linear * e⁻¹ =
          integralGeneralLinearEquiv
            ((γ : GL (Fin 2) ℤ) * κ.matrix A *
              (γ : GL (Fin 2) ℤ)⁻¹)
      rw [hkLinear]
      change
        integralGeneralLinearEquivHom (γ : GL (Fin 2) ℤ) *
              integralGeneralLinearEquivHom (κ.matrix A) *
            (integralGeneralLinearEquivHom
              (γ : GL (Fin 2) ℤ))⁻¹ =
          integralGeneralLinearEquivHom
            ((γ : GL (Fin 2) ℤ) * κ.matrix A *
              (γ : GL (Fin 2) ℤ)⁻¹)
      simp only [map_mul, map_inv]
    · change
        standardTorusMk 2
            ((e.toAffineEquiv * k * e.toAffineEquiv⁻¹) 0) =
          specialLinearTorusEquiv γ (κ A)
      have hzero :
          (e.toAffineEquiv * k * e.toAffineEquiv⁻¹) 0 =
            e (k 0) := by
        simp
        rw [AffineEquiv.inv_def]
        change e.symm 0 = 0
        exact map_zero e.symm
      rw [hzero]
      rw [standardTorusMk_integralGeneralLinearEquiv,
        hkResidue]
      rfl
  · rintro ⟨A, hlinear, hresidue⟩
    let k : AffineGroup 2 :=
      e.toAffineEquiv⁻¹ * h * e.toAffineEquiv
    have hkLinear :
        k.linear = integralGeneralLinearEquiv (κ.matrix A) := by
      change
        e⁻¹ * h.linear * e =
          integralGeneralLinearEquiv (κ.matrix A)
      rw [hlinear]
      change
        (integralGeneralLinearEquivHom
            (γ : GL (Fin 2) ℤ))⁻¹ *
              integralGeneralLinearEquivHom
                ((γ : GL (Fin 2) ℤ) * κ.matrix A *
                  (γ : GL (Fin 2) ℤ)⁻¹) *
            integralGeneralLinearEquivHom
              (γ : GL (Fin 2) ℤ) =
          integralGeneralLinearEquivHom (κ.matrix A)
      simp only [map_mul, map_inv]
      group
    have hkResidue :
        standardTorusMk 2 (k 0) = κ A := by
      have hzero : k 0 = e.symm (h 0) := by
        simp [k]
        rw [AffineEquiv.inv_def]
        rfl
      rw [hzero]
      change
        standardTorusMk 2
            (integralGeneralLinearEquiv
              ((γ : GL (Fin 2) ℤ)⁻¹) (h 0)) =
          κ A
      rw [standardTorusMk_integralGeneralLinearEquiv]
      change
        specialLinearTorusEquiv γ⁻¹
            (standardTorusMk 2 (h 0)) =
          κ A
      rw [hresidue, IntegralTorusCocycle.conjugateCoordinates_apply,
        specialLinearTorusEquiv_inv,
        AddEquiv.symm_apply_apply]
    refine ⟨k, ⟨A, hkLinear, hkResidue⟩, ?_⟩
    change
      h =
        e.toAffineEquiv *
            (e.toAffineEquiv⁻¹ * h * e.toAffineEquiv) *
          e.toAffineEquiv⁻¹
    group

/--
An arbitrary affine conjugacy between two gauge-normalized images gives an
affine equivalence of the original groups.
-/
theorem affinelyEquivalent_of_conjugate_gaugeNormalizedAffineImage_eq
    (G H : CrystallographicGroup 2)
    (γG γH : SL(2, ℤ))
    (g₀ g₁ h₀ h₁ : ℝ)
    (η : AffineGroup 2)
    (himage :
      (gaugeNormalizedAffineImage G γG g₀ g₁).map
          (MulAut.conj η).toMonoidHom =
        gaugeNormalizedAffineImage H γH h₀ h₁) :
    AffinelyEquivalent G.1 H.1 := by
  let ψG : AffineGroup 2 := gaugeAffine γG g₀ g₁
  let ψH : AffineGroup 2 := gaugeAffine γH h₀ h₁
  let φG : AffineGroup 2 := normalizingAffine G
  let φH : AffineGroup 2 := normalizingAffine H
  let χ : AffineGroup 2 := (ψH * φH)⁻¹ * (η * ψG * φG)
  refine ⟨χ, ?_⟩
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgNormalized :
        φG * g.toAffineEquiv * φG⁻¹ ∈
          normalizedAffineImage G :=
      (mem_normalizedAffineImage_iff G _).mpr
        ⟨⟨g, hg⟩, rfl⟩
    have hgGauge :
        ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹ ∈
          gaugeNormalizedAffineImage G γG g₀ g₁ :=
      ⟨φG * g.toAffineEquiv * φG⁻¹, hgNormalized, rfl⟩
    have hgConjugated :
        η * (ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            η⁻¹ ∈
          (gaugeNormalizedAffineImage G γG g₀ g₁).map
            (MulAut.conj η).toMonoidHom :=
      ⟨ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹,
        hgGauge, rfl⟩
    rw [himage] at hgConjugated
    rcases hgConjugated with ⟨b, hb, hbgauge⟩
    rcases (mem_normalizedAffineImage_iff H b).mp hb with
      ⟨k, hkb⟩
    refine ⟨k.1, k.property, ?_⟩
    have heq :
        η * (ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            η⁻¹ =
          ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹ := by
      calc
        η * (ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
              η⁻¹ =
            ψH * b * ψH⁻¹ := hbgauge.symm
        _ =
            ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹ := by
              rw [hkb]
    dsimp [χ]
    calc
      (ψH * φH)⁻¹ * (η * ψG * φG) * g.toAffineEquiv *
          ((ψH * φH)⁻¹ * (η * ψG * φG))⁻¹ =
        (ψH * φH)⁻¹ *
          (η * (ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            η⁻¹) *
          (ψH * φH) := by group
      _ =
        (ψH * φH)⁻¹ *
          (ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹) *
          (ψH * φH) := by rw [heq]
      _ = k.1.toAffineEquiv := by group
  · rintro ⟨k, hk, rfl⟩
    have hkNormalized :
        φH * k.toAffineEquiv * φH⁻¹ ∈
          normalizedAffineImage H :=
      (mem_normalizedAffineImage_iff H _).mpr
        ⟨⟨k, hk⟩, rfl⟩
    have hkGauge :
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ ∈
          gaugeNormalizedAffineImage H γH h₀ h₁ :=
      ⟨φH * k.toAffineEquiv * φH⁻¹, hkNormalized, rfl⟩
    rw [← himage] at hkGauge
    rcases hkGauge with ⟨b, hb, hbη⟩
    rcases hb with ⟨c, hc, hcb⟩
    rcases (mem_normalizedAffineImage_iff G c).mp hc with
      ⟨g, hgc⟩
    refine ⟨g.1, g.property, ?_⟩
    change k.toAffineEquiv = χ * g.1.toAffineEquiv * χ⁻¹
    have heq :
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ =
          η * (ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            η⁻¹ := by
      calc
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ =
            η * b * η⁻¹ := hbη.symm
        _ = η * (ψG * c * ψG⁻¹) * η⁻¹ := by
          rw [← hcb]
          rfl
        _ =
            η * (ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
              η⁻¹ := by rw [hgc]
    dsimp [χ]
    calc
      k.toAffineEquiv =
        (ψH * φH)⁻¹ *
          (ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹) *
          (ψH * φH) := by group
      _ =
        (ψH * φH)⁻¹ *
          (η * (ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            η⁻¹) *
          (ψH * φH) := by rw [heq]
      _ =
        (ψH * φH)⁻¹ * (η * ψG * φG) * g.1.toAffineEquiv *
          ((ψH * φH)⁻¹ * (η * ψG * φG))⁻¹ := by group

/--
Equal gauge-transformed normalized images give an affine equivalence of the
original crystallographic groups.
-/
theorem affinelyEquivalent_of_gaugeNormalizedAffineImage_eq
    (G H : CrystallographicGroup 2)
    (γG γH : SL(2, ℤ))
    (g₀ g₁ h₀ h₁ : ℝ)
    (himage :
      gaugeNormalizedAffineImage G γG g₀ g₁ =
        gaugeNormalizedAffineImage H γH h₀ h₁) :
    AffinelyEquivalent G.1 H.1 := by
  let ψG : AffineGroup 2 := gaugeAffine γG g₀ g₁
  let ψH : AffineGroup 2 := gaugeAffine γH h₀ h₁
  let φG : AffineGroup 2 := normalizingAffine G
  let φH : AffineGroup 2 := normalizingAffine H
  let χ : AffineGroup 2 := (ψH * φH)⁻¹ * (ψG * φG)
  refine ⟨χ, ?_⟩
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgNormalized :
        φG * g.toAffineEquiv * φG⁻¹ ∈
          normalizedAffineImage G := by
      exact
        (mem_normalizedAffineImage_iff G _).mpr
          ⟨⟨g, hg⟩, rfl⟩
    have hgGauge :
        ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹ ∈
          gaugeNormalizedAffineImage G γG g₀ g₁ :=
      ⟨φG * g.toAffineEquiv * φG⁻¹, hgNormalized, rfl⟩
    rw [himage] at hgGauge
    rcases hgGauge with ⟨b, hb, hbgauge⟩
    rcases (mem_normalizedAffineImage_iff H b).mp hb with
      ⟨k, hkb⟩
    refine ⟨k.1, k.property, ?_⟩
    have heq :
        ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹ =
          ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹ := by
      calc
        ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹ =
            ψH * b * ψH⁻¹ := hbgauge.symm
        _ =
            ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹ := by
              rw [hkb]
    dsimp [χ]
    calc
      (ψH * φH)⁻¹ * (ψG * φG) * g.toAffineEquiv *
          ((ψH * φH)⁻¹ * (ψG * φG))⁻¹ =
        (ψH * φH)⁻¹ *
          (ψG * (φG * g.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            (ψH * φH) := by group
      _ =
        (ψH * φH)⁻¹ *
          (ψH * (φH * k.1.toAffineEquiv * φH⁻¹) * ψH⁻¹) *
            (ψH * φH) := by rw [heq]
      _ = k.1.toAffineEquiv := by group
  · rintro ⟨k, hk, rfl⟩
    have hkNormalized :
        φH * k.toAffineEquiv * φH⁻¹ ∈
          normalizedAffineImage H := by
      exact
        (mem_normalizedAffineImage_iff H _).mpr
          ⟨⟨k, hk⟩, rfl⟩
    have hkGauge :
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ ∈
          gaugeNormalizedAffineImage H γH h₀ h₁ :=
      ⟨φH * k.toAffineEquiv * φH⁻¹, hkNormalized, rfl⟩
    rw [← himage] at hkGauge
    rcases hkGauge with ⟨b, hb, hbgauge⟩
    rcases (mem_normalizedAffineImage_iff G b).mp hb with
      ⟨g, hgb⟩
    refine ⟨g.1, g.property, ?_⟩
    change k.toAffineEquiv = χ * g.1.toAffineEquiv * χ⁻¹
    have heq :
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ =
          ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹ := by
      calc
        ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹ =
            ψG * b * ψG⁻¹ := hbgauge.symm
        _ =
            ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹ := by
              rw [hgb]
    dsimp [χ]
    calc
      k.toAffineEquiv =
        (ψH * φH)⁻¹ *
          (ψH * (φH * k.toAffineEquiv * φH⁻¹) * ψH⁻¹) *
            (ψH * φH) := by group
      _ =
        (ψH * φH)⁻¹ *
          (ψG * (φG * g.1.toAffineEquiv * φG⁻¹) * ψG⁻¹) *
            (ψH * φH) := by rw [heq]
      _ =
        (ψH * φH)⁻¹ * (ψG * φG) * g.1.toAffineEquiv *
          ((ψH * φH)⁻¹ * (ψG * φG))⁻¹ := by group

/-- Equal cocycle graphs in two normal forms imply affine equivalence. -/
theorem affinelyEquivalent_of_normalForms_graph_eq
    {G H : CrystallographicGroup 2}
    (normalG : WallpaperNormalForm G)
    (normalH : WallpaperNormalForm H)
    (hnormalGraphs :
      normalG.cocycle.graph = normalH.cocycle.graph) :
    AffinelyEquivalent G.1 H.1 := by
  let directG :=
    ((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates normalG.gauge.γ).shift
        normalG.gauge.c₀ normalG.gauge.c₁
  let directH :=
    ((IntegralTorusCocycle.ofCrystallographicGroup H).conjugateCoordinates normalH.gauge.γ).shift
        normalH.gauge.c₀ normalH.gauge.c₁
  have hdirectGraphs :
      directG.graph = directH.graph := by
    calc
      directG.graph = normalG.cocycle.graph :=
        normalG.gauge.graph_eq.symm
      _ = normalH.cocycle.graph := hnormalGraphs
      _ = directH.graph := normalH.gauge.graph_eq
  have hdirectSets :
      directG.affineSet = directH.affineSet :=
    IntegralTorusCocycle.affineSet_eq_of_graph_eq
      directG directH hdirectGraphs
  apply
    affinelyEquivalent_of_gaugeNormalizedAffineImage_eq
      G H normalG.gauge.γ normalH.gauge.γ
        normalG.gauge.c₀ normalG.gauge.c₁
        normalH.gauge.c₀ normalH.gauge.c₁
  ext h
  change
    h ∈ (gaugeNormalizedAffineImage G normalG.gauge.γ
        normalG.gauge.c₀ normalG.gauge.c₁ : Set (AffineGroup 2)) ↔
      h ∈ (gaugeNormalizedAffineImage H normalH.gauge.γ
        normalH.gauge.c₀ normalH.gauge.c₁ : Set (AffineGroup 2))
  rw [gaugeNormalizedAffineImage_eq_affineSet,
    gaugeNormalizedAffineImage_eq_affineSet, hdirectSets]

/--
Two non-`pmg` normal forms carrying the same catalogue row describe
affinely equivalent crystallographic groups.
-/
theorem affinelyEquivalent_of_normalForms_same_code
    {G H : CrystallographicGroup 2}
    (normalG : WallpaperNormalForm G)
    (normalH : WallpaperNormalForm H)
    (code : WallpaperCode)
    (hcodeG : normalG.code = code)
    (hcodeH : normalH.code = code)
    (hcode : code ≠ .pmg) :
    AffinelyEquivalent G.1 H.1 := by
  have hcanonicalG :
      code.CanonicalData normalG.cocycle := by
    simpa [hcodeG] using normalG.canonical
  have hcanonicalH :
      code.CanonicalData normalH.cocycle := by
    simpa [hcodeH] using normalH.canonical
  have hnormalGraphs :
      normalG.cocycle.graph = normalH.cocycle.graph :=
    code.canonicalData_graph_eq_of_ne_pmg
      normalG.cocycle normalH.cocycle hcode
        hcanonicalG hcanonicalH
  exact
    affinelyEquivalent_of_normalForms_graph_eq
      normalG normalH hnormalGraphs

end

end Submission.Catalogue
