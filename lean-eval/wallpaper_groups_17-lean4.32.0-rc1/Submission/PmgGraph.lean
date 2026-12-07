import Submission.GaugeAffineImage

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The integral quarter turn used to interchange the two `pmg` axis presentations. -/
def quarterTurnSpecialLinear : SL(2, ℤ) :=
  ⟨integralRotationFourMatrix, by decide⟩

@[simp]
theorem quarterTurnSpecialLinear_coe :
    (quarterTurnSpecialLinear : Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourMatrix :=
  rfl

@[simp]
theorem quarterTurnSpecialLinear_toGL_coe :
    (↑(quarterTurnSpecialLinear : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourMatrix :=
  rfl

@[simp]
theorem quarterTurnSpecialLinear_inv_coe :
    (↑quarterTurnSpecialLinear⁻¹ :
      Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourInverseMatrix := by
  change
    (↑(quarterTurnSpecialLinear : GL (Fin 2) ℤ)⁻¹ :
      Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourInverseMatrix
  apply
    generalLinearGroup_inv_matrix_eq
      (quarterTurnSpecialLinear : GL (Fin 2) ℤ)
      integralRotationFourMatrix
      integralRotationFourInverseMatrix
  · rfl
  · decide

@[simp]
theorem quarterTurnSpecialLinear_toGL_inv_coe :
    (↑(quarterTurnSpecialLinear : GL (Fin 2) ℤ)⁻¹ :
      Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourInverseMatrix := by
  change
    (↑quarterTurnSpecialLinear⁻¹ :
      Matrix (Fin 2) (Fin 2) ℤ) =
      integralRotationFourInverseMatrix
  exact quarterTurnSpecialLinear_inv_coe

/-- A quarter turn sends the vertical half-point to the horizontal half-point. -/
theorem quarterTurnSpecialLinear_halfPoint_zero_one :
    specialLinearTorusEquiv quarterTurnSpecialLinear
        (standardTorusHalfPoint 0 1) =
      standardTorusHalfPoint 1 0 := by
  rw [specialLinearTorusEquiv_apply,
    quarterTurnSpecialLinear_coe]
  rw [show
      standardTorusHalfPoint 0 1 =
        standardTorusPoint 0 (1 / 2) by
    norm_num [standardTorusHalfPoint]]
  rw [show
      standardTorusHalfPoint 1 0 =
        standardTorusPoint (1 / 2) 0 by
    norm_num [standardTorusHalfPoint]]
  unfold standardTorusPoint
  rw [integralMatrixTorusMap_planeVector]
  norm_num [integralRotationFourMatrix]
  apply
    (standardTorusMk_planeVector_eq_iff
      (-((1 : ℝ) / 2)) 0 ((1 : ℝ) / 2) 0).mpr
  exact ⟨-1, 0, by norm_num, by norm_num⟩

/-- A quarter turn sends the horizontal half-point to the vertical half-point. -/
theorem quarterTurnSpecialLinear_halfPoint_one_zero :
    specialLinearTorusEquiv quarterTurnSpecialLinear
        (standardTorusHalfPoint 1 0) =
      standardTorusHalfPoint 0 1 := by
  rw [specialLinearTorusEquiv_apply,
    quarterTurnSpecialLinear_coe]
  rw [show
      standardTorusHalfPoint 1 0 =
        standardTorusPoint (1 / 2) 0 by
    norm_num [standardTorusHalfPoint]]
  rw [show
      standardTorusHalfPoint 0 1 =
        standardTorusPoint 0 (1 / 2) by
    norm_num [standardTorusHalfPoint]]
  unfold standardTorusPoint
  rw [integralMatrixTorusMap_planeVector]
  norm_num [integralRotationFourMatrix]

namespace IntegralTorusCocycle

variable {P Q : Type*} [Group P] [Group Q]

private theorem pmg_exact_graph_eq
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (t : standardTorus 2)
    (hκ :
      CanonicalDihedralData κ integralRotationTwoMatrix
        splitIntegralReflectionMatrix (· = t))
    (heta :
      CanonicalDihedralData eta integralRotationTwoMatrix
        splitIntegralReflectionMatrix (· = t)) :
    κ.graph = eta.graph :=
  canonicalDihedralData_graph_eq
    κ eta integralRotationTwoMatrix splitIntegralReflectionMatrix
      (· = t)
      (by
        intro u v hu hv
        exact hu.trans hv.symm)
      hκ heta

private theorem pmg_quarterTurn_exactData
    (κ : IntegralTorusCocycle P)
    (source target : standardTorus 2)
    (hsourceTarget :
      specialLinearTorusEquiv quarterTurnSpecialLinear source = target)
    (hκ :
      CanonicalDihedralData κ integralRotationTwoMatrix
        splitIntegralReflectionMatrix (· = source)) :
    CanonicalDihedralData
      (κ.conjugateCoordinates quarterTurnSpecialLinear)
      integralRotationTwoMatrix splitIntegralReflectionMatrix
      (· = target) := by
  rcases hκ with
    ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue, hsResidue⟩
  refine ⟨r, s * r, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases hcover x with hrotation | ⟨k, hk, rfl⟩
    · exact Or.inl hrotation
    · right
      refine ⟨r⁻¹ * k, ?_, by group⟩
      exact
        (Subgroup.zpowers r).mul_mem
          ((Subgroup.zpowers r).inv_mem (Subgroup.mem_zpowers r)) hk
  ·
    rw [conjugateCoordinates_matrix,
      GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul,
      quarterTurnSpecialLinear_toGL_coe,
      quarterTurnSpecialLinear_toGL_inv_coe, hrMatrix]
    decide
  ·
    rw [conjugateCoordinates_matrix,
      GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul,
      quarterTurnSpecialLinear_toGL_coe,
      quarterTurnSpecialLinear_toGL_inv_coe,
      map_mul, GeneralLinearGroup.coe_mul, hsMatrix, hrMatrix]
    decide
  · rw [conjugateCoordinates_apply, hrResidue, map_zero]
  · rw [conjugateCoordinates_apply, κ.residue_mul,
      hrResidue, map_zero, add_zero, hsResidue, hsourceTarget]

/--
The two allowed `pmg` axis presentations have equal graphs after at most one
integral quarter-turn coordinate conjugation.
-/
theorem pmg_graph_eq_or_quarterTurn_graph_eq
    (κ : IntegralTorusCocycle P)
    (eta : IntegralTorusCocycle Q)
    (hκ : WallpaperCode.pmg.CanonicalData κ)
    (heta : WallpaperCode.pmg.CanonicalData eta) :
    κ.graph = eta.graph ∨
      (κ.conjugateCoordinates quarterTurnSpecialLinear).graph =
        eta.graph := by
  rcases hκ with
    ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue,
      hsResidue | hsResidue⟩
  · rcases heta with
      ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
        hs'Residue | hs'Residue⟩
    · left
      apply pmg_exact_graph_eq κ eta (standardTorusHalfPoint 1 0)
      · exact
          ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue,
            hsResidue⟩
      · exact
          ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
            hs'Residue⟩
    · right
      apply
        pmg_exact_graph_eq
          (κ.conjugateCoordinates quarterTurnSpecialLinear) eta
          (standardTorusHalfPoint 0 1)
      · exact
          pmg_quarterTurn_exactData κ
            (standardTorusHalfPoint 1 0)
            (standardTorusHalfPoint 0 1)
            quarterTurnSpecialLinear_halfPoint_one_zero
            ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue,
              hsResidue⟩
      · exact
          ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
            hs'Residue⟩
  · rcases heta with
      ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
        hs'Residue | hs'Residue⟩
    · right
      apply
        pmg_exact_graph_eq
          (κ.conjugateCoordinates quarterTurnSpecialLinear) eta
          (standardTorusHalfPoint 1 0)
      · exact
          pmg_quarterTurn_exactData κ
            (standardTorusHalfPoint 0 1)
            (standardTorusHalfPoint 1 0)
            quarterTurnSpecialLinear_halfPoint_zero_one
            ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue,
              hsResidue⟩
      · exact
          ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
            hs'Residue⟩
    · left
      apply pmg_exact_graph_eq κ eta (standardTorusHalfPoint 0 1)
      · exact
          ⟨r, s, hcover, hrMatrix, hsMatrix, hrResidue,
            hsResidue⟩
      · exact
          ⟨r', s', hcover', hr'Matrix, hs'Matrix, hr'Residue,
            hs'Residue⟩

end IntegralTorusCocycle

/-- Normal forms using either `pmg` axis convention are affinely equivalent. -/
theorem affinelyEquivalent_of_pmg_normalForms
    {G H : CrystallographicGroup 2}
    (normalG : WallpaperNormalForm G)
    (normalH : WallpaperNormalForm H)
    (hcodeG : normalG.code = .pmg)
    (hcodeH : normalH.code = .pmg) :
    AffinelyEquivalent G.1 H.1 := by
  have hcanonicalG :
      WallpaperCode.pmg.CanonicalData normalG.cocycle := by
    simpa [hcodeG] using normalG.canonical
  have hcanonicalH :
      WallpaperCode.pmg.CanonicalData normalH.cocycle := by
    simpa [hcodeH] using normalH.canonical
  rcases
      IntegralTorusCocycle.pmg_graph_eq_or_quarterTurn_graph_eq
        normalG.cocycle normalH.cocycle hcanonicalG hcanonicalH with
    hgraphs | hgraphs
  · exact
      affinelyEquivalent_of_normalForms_graph_eq
        normalG normalH hgraphs
  · let directG :=
      ((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates normalG.gauge.γ).shift
          normalG.gauge.c₀ normalG.gauge.c₁
    let directH :=
      ((IntegralTorusCocycle.ofCrystallographicGroup H).conjugateCoordinates normalH.gauge.γ).shift
          normalH.gauge.c₀ normalH.gauge.c₁
    have hdirectG :
        directG.affineSet = normalG.cocycle.affineSet :=
      IntegralTorusCocycle.affineSet_eq_of_graph_eq
        directG normalG.cocycle normalG.gauge.graph_eq.symm
    have hdirectH :
        directH.affineSet = normalH.cocycle.affineSet :=
      IntegralTorusCocycle.affineSet_eq_of_graph_eq
        directH normalH.cocycle normalH.gauge.graph_eq.symm
    have hswitched :
        (normalG.cocycle.conjugateCoordinates
          quarterTurnSpecialLinear).affineSet =
            normalH.cocycle.affineSet :=
      IntegralTorusCocycle.affineSet_eq_of_graph_eq
        (normalG.cocycle.conjugateCoordinates
          quarterTurnSpecialLinear)
        normalH.cocycle hgraphs
    let η : AffineGroup 2 :=
      (integralGeneralLinearEquiv
        (quarterTurnSpecialLinear : GL (Fin 2) ℤ)).toAffineEquiv
    apply
      affinelyEquivalent_of_conjugate_gaugeNormalizedAffineImage_eq
        G H normalG.gauge.γ normalH.gauge.γ
          normalG.gauge.c₀ normalG.gauge.c₁
          normalH.gauge.c₀ normalH.gauge.c₁ η
    apply Subgroup.ext
    intro h
    change
      (∃ k,
        k ∈ (gaugeNormalizedAffineImage G normalG.gauge.γ
          normalG.gauge.c₀ normalG.gauge.c₁ : Set (AffineGroup 2)) ∧
          η * k * η⁻¹ = h) ↔
        h ∈ (gaugeNormalizedAffineImage H normalH.gauge.γ
          normalH.gauge.c₀ normalH.gauge.c₁ : Set (AffineGroup 2))
    rw [gaugeNormalizedAffineImage_eq_affineSet,
      gaugeNormalizedAffineImage_eq_affineSet]
    change
      (∃ k,
        k ∈ directG.affineSet ∧ η * k * η⁻¹ = h) ↔
          h ∈ directH.affineSet
    rw [hdirectG, hdirectH]
    have hcoordinate :=
      Set.ext_iff.mp
        (conjugate_affineSet_eq
          normalG.cocycle quarterTurnSpecialLinear) h
    change
      (∃ k,
        k ∈ normalG.cocycle.affineSet ∧ η * k * η⁻¹ = h) ↔
          h ∈ normalH.cocycle.affineSet
    rw [← hswitched]
    simpa only [η, eq_comm, Set.mem_setOf_eq] using hcoordinate

/-- Any two normal forms carrying the same wallpaper code are affinely equivalent. -/
theorem affinelyEquivalent_of_normalForms_same_code_all
    {G H : CrystallographicGroup 2}
    (normalG : WallpaperNormalForm G)
    (normalH : WallpaperNormalForm H)
    (code : WallpaperCode)
    (hcodeG : normalG.code = code)
    (hcodeH : normalH.code = code) :
    AffinelyEquivalent G.1 H.1 := by
  by_cases hpmg : code = .pmg
  · exact
      affinelyEquivalent_of_pmg_normalForms
        normalG normalH (hcodeG.trans hpmg) (hcodeH.trans hpmg)
  · exact
      affinelyEquivalent_of_normalForms_same_code
        normalG normalH code hcodeG hcodeH hpmg

end

end Submission.Catalogue
