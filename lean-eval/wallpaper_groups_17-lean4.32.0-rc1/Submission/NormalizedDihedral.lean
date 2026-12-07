import Submission.OrientationNormalForm

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Determinant-image order two supplies an orientation-reversing point-group element. -/
theorem exists_isometricPointGroup_det_eq_neg_one
    (G : CrystallographicGroup 2)
    (hcard : Nat.card (pointGroupDetHom G).range = 2) :
    ∃ s : (isometricLinearPartHom G).range,
      pointGroupDetHom G s = -1 := by
  let D := pointGroupDetHom G
  by_contra hreflection
  push Not at hreflection
  let oneD : D.range := ⟨1, ⟨1, map_one D⟩⟩
  have hcardOne : Nat.card D.range = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨oneD, ?_⟩
    intro u
    rcases u.property with ⟨A, hA⟩
    apply Subtype.ext
    change (u : ℝˣ) = 1
    rw [← hA]
    rcases planarLinearIsometry_det_eq_one_or_neg_one A.1 with
      hdet | hdet
    · apply Units.ext
      simpa [D, pointGroupDetHom, planarLinearIsometryDet,
        LinearEquiv.coe_det] using hdet
    · exfalso
      apply hreflection A
      apply Units.ext
      simpa [D, pointGroupDetHom, planarLinearIsometryDet,
        LinearEquiv.coe_det] using hdet
  rw [hcard] at hcardOne
  norm_num at hcardOne

/-- Determinant-image order two also supplies a normalized integral reflection. -/
theorem exists_normalizedPointGroup_det_eq_neg_one
    (G : CrystallographicGroup 2)
    (hcard : Nat.card (pointGroupDetHom G).range = 2) :
    ∃ s : (normalizedLinearPartHom G).range,
      normalizedIntegralPointGroupDet G s = -1 := by
  obtain ⟨s, hs⟩ :=
    exists_isometricPointGroup_det_eq_neg_one G hcard
  let s' : (normalizedLinearPartHom G).range :=
    isometricPointGroupEquivNormalized G s
  have hsReal :
      LinearMap.det (s'.1 : E 2 →ₗ[ℝ] E 2) = -1 := by
    rw [isometricToNormalizedPointGroup_det G s]
    have hsval := congrArg Units.val hs
    simpa [pointGroupDetHom, planarLinearIsometryDet,
      LinearEquiv.coe_det] using hsval
  refine ⟨s', ?_⟩
  rcases Int.units_eq_one_or (normalizedIntegralPointGroupDet G s') with
    hone | hneg
  · have hsOne :
        LinearMap.det (s'.1 : E 2 →ₗ[ℝ] E 2) = 1 :=
      (normalizedIntegralPointGroupDet_eq_one_iff G s').mp hone
    rw [hsReal] at hsOne
    norm_num at hsOne
  · exact hneg

/-- Integral determinant `-1` agrees with real determinant `-1`. -/
theorem normalizedPointGroup_real_det_eq_neg_one
    (G : CrystallographicGroup 2)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    LinearMap.det (s.1 : E 2 →ₗ[ℝ] E 2) = -1 := by
  have hsval :
      ((Matrix.GeneralLinearGroup.det
        (normalizedIntegralPointGroupHom G s) : ℤˣ) : ℤ) = -1 := by
    simpa [normalizedIntegralPointGroupDet] using
      congrArg Units.val hs
  calc
    LinearMap.det (s.1 : E 2 →ₗ[ℝ] E 2) =
        (((Matrix.GeneralLinearGroup.det
          (normalizedIntegralPointGroupHom G s) : ℤˣ) : ℤ) : ℝ) :=
      (normalizedIntegralPointGroupHom_det_cast G s).symm
    _ = -1 := by rw [hsval]; norm_num

/-- A normalized orientation-reversing point-group element is an involution. -/
theorem normalizedPointGroup_reflection_sq
    (G : CrystallographicGroup 2)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    s ^ 2 = 1 := by
  let B : (isometricLinearPartHom G).range :=
    (isometricPointGroupEquivNormalized G).symm s
  have hBs :
      isometricPointGroupEquivNormalized G B = s :=
    (isometricPointGroupEquivNormalized G).apply_symm_apply s
  have hdetB :
      LinearMap.det
          (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 := by
    rw [← isometricToNormalizedPointGroup_det G B, hBs]
    exact normalizedPointGroup_real_det_eq_neg_one G s hs
  have hBpow : B ^ 2 = 1 := by
    apply Subtype.ext
    exact planarLinearIsometry_sq_eq_one_of_det_eq_neg_one B.1 hdetB
  calc
    s ^ 2 = (isometricPointGroupEquivNormalized G B) ^ 2 := by
      rw [hBs]
    _ = isometricPointGroupEquivNormalized G (B ^ 2) := by
      symm
      exact map_pow (isometricPointGroupEquivNormalized G) B 2
    _ = 1 := by rw [hBpow]; exact map_one _

/--
A normalized reflection conjugates every determinant-one point-group element
to its inverse.
-/
theorem normalizedPointGroup_reflection_conj
    (G : CrystallographicGroup 2)
    (s r : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1)
    (hr : normalizedIntegralPointGroupDet G r = 1) :
    s * r * s⁻¹ = r⁻¹ := by
  let e :=
    isometricPointGroupEquivNormalized G
  let B : (isometricLinearPartHom G).range := e.symm s
  let C : (isometricLinearPartHom G).range := e.symm r
  have hBs : e B = s := e.apply_symm_apply s
  have hCr : e C = r := e.apply_symm_apply r
  have hdetB :
      LinearMap.det
          (B.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 := by
    rw [← isometricToNormalizedPointGroup_det G B, hBs]
    exact normalizedPointGroup_real_det_eq_neg_one G s hs
  have hdetC :
      LinearMap.det
          (C.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1 := by
    rw [← isometricToNormalizedPointGroup_det G C, hCr]
    exact (normalizedIntegralPointGroupDet_eq_one_iff G r).mp hr
  have hBC : B * C * B⁻¹ = C⁻¹ := by
    apply Subtype.ext
    exact
      planarLinearIsometry_conj_eq_inv_of_det_signs
        B.1 C.1 hdetB hdetC
  calc
    s * r * s⁻¹ = e B * e C * (e B)⁻¹ := by rw [hBs, hCr]
    _ = e (B * C * B⁻¹) := by
      simp
    _ = e C⁻¹ := by rw [hBC]
    _ = r⁻¹ := by rw [map_inv, hCr]

/--
A chosen normalized reflection and a generator of the orientation kernel
give the cyclic-or-reflection-coset presentation of the full point group.
-/
theorem normalizedPointGroup_cyclic_or_reflectionCoset
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (hr : ∀ x : normalizedIntegralOrientationPointGroup G,
      x ∈ Subgroup.zpowers r)
    (s : (normalizedLinearPartHom G).range)
    (hs : normalizedIntegralPointGroupDet G s = -1) :
    ∀ x : (normalizedLinearPartHom G).range,
      (∃ k : normalizedIntegralOrientationPointGroup G,
        k ∈ Subgroup.zpowers r ∧ x = k.1) ∨
      ∃ k : normalizedIntegralOrientationPointGroup G,
        k ∈ Subgroup.zpowers r ∧ x = s * k.1 := by
  intro x
  rcases Int.units_eq_one_or (normalizedIntegralPointGroupDet G x) with
    hx | hx
  · left
    let k : normalizedIntegralOrientationPointGroup G := ⟨x, hx⟩
    exact ⟨k, hr k, rfl⟩
  · right
    let k : normalizedIntegralOrientationPointGroup G :=
      ⟨s⁻¹ * x, by
        change
          normalizedIntegralPointGroupDet G (s⁻¹ * x) = 1
        rw [map_mul, map_inv, hs, hx]
        norm_num⟩
    refine ⟨k, hr k, ?_⟩
    dsimp [k]
    group

end

end Submission.Catalogue
