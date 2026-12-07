-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/SphereSeparation/NormalizeDerivative.lean, DifferentialGeometry/Topology/SphereSeparation/GlobalNormal.lean, DifferentialGeometry/Topology/SphereSeparation/GlobalNormalAdjugate.lean, DifferentialGeometry/Topology/SphereSeparation/RadialExtensionDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Topology.SphereSeparation.LocalNormalForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Algebra.Structures

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/NormalizeDerivative.lean ======
section


set_option autoImplicit false

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Topology.SphereSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unitSphereTangentProjection (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x

theorem hasFDerivAt_norm_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (by simp [hx])
  convert h using 1
  · funext y
    simp
  · simp only [norm_nonneg, Real.sqrt_sq, one_div, mul_inv_rev]
    rw [hx]
    ext y
    simp

theorem hasFDerivAt_normalize_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (unitSphereTangentProjection x) x := by
  have hnorm := hasFDerivAt_norm_of_norm_eq_one hx
  have hinv := (hasFDerivAt_inv' (by simp [hx])).comp x hnorm
  have h := hinv.smul (hasFDerivAt_id x)
  have hderiv :
      (Inv.inv ∘ fun y : E => ‖y‖) x • ContinuousLinearMap.id ℝ E +
          ((-((ContinuousLinearMap.mulLeftRight ℝ ℝ) ‖x‖⁻¹) ‖x‖⁻¹) ∘L
            innerSL ℝ x).smulRight x =
        unitSphereTangentProjection x := by
    ext y
    simp only [unitSphereTangentProjection, Function.comp_apply,
      ContinuousLinearMap.neg_comp, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      neg_apply, sub_apply, ContinuousLinearMap.comp_apply,
      coe_innerSL_apply, ContinuousLinearMap.mulLeftRight_apply, neg_smul]
    rw [hx]
    simp only [inv_one, one_smul, one_mul, mul_one]
    change y + -(inner ℝ x y • x) = y - inner ℝ x y • x
    rw [sub_eq_add_neg]
  convert h using 1
  · funext y
    rfl
  · exact hderiv.symm

theorem fderiv_normalize_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ NormedSpace.normalize x = unitSphereTangentProjection x := by
  rw [show NormedSpace.normalize = (fun y : E => ‖y‖⁻¹ • y) by rfl]
  exact (hasFDerivAt_normalize_of_norm_eq_one hx).fderiv


theorem unitSphereTangentProjection_apply_self
    {x : E} (hx : ‖x‖ = 1) :
    unitSphereTangentProjection x x = 0 := by
  simp [unitSphereTangentProjection, hx]

theorem range_unitSphereTangentProjection
    {x : E} (hx : ‖x‖ = 1) :
    LinearMap.range (unitSphereTangentProjection x).toLinearMap =
      (ℝ ∙ x)ᗮ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ x (z - (inner ℝ x z) • x) = 0
    rw [inner_sub_right, inner_smul_right]
    rw [real_inner_self_eq_norm_sq, hx]
    simp
  · intro hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
    refine ⟨y, ?_⟩
    simp [unitSphereTangentProjection, hy]

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/NormalizeDerivative.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/GlobalNormal.lean ======
section


set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.SphereSeparation

variable {e : SphereTwo → EuclideanThree} {x : SphereTwo}

noncomputable def sphereImmersionLocalRetraction
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    EuclideanThree → SphereTwo :=
  fun y ↦ h.domChart.symm ((h.equiv.symm (h.codChart y)).1)

private theorem immersion_normal_form_at_base
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    h.codChart (e x) = h.equiv (h.domChart x, 0) := by
  have hxTarget : h.domChart x ∈ h.domChart.target :=
    h.domChart.map_source h.mem_domChart_source
  have hxNormal := writtenInCharts_sphereTwo h hxTarget
  simpa [Function.comp_apply,
    h.domChart.left_inv h.mem_domChart_source] using hxNormal


theorem contMDiffAt_sphereImmersionLocalRetraction
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
      (sphereImmersionLocalRetraction h) (e x) := by
  have hxTarget : h.domChart x ∈ h.domChart.target :=
    h.domChart.map_source h.mem_domChart_source
  have hcoord :
      (h.equiv.symm (h.codChart (e x))).1 = h.domChart x := by
    rw [immersion_normal_form_at_base h, h.equiv.symm_apply_apply]
  have hcod : ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ h.codChart (e x) :=
    contMDiffAt_of_mem_maximalAtlas
      h.codChart_mem_maximalAtlas h.mem_codChart_source
  have hlinear : ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ∞
      (fun y : EuclideanThree ↦ (h.equiv.symm y).1) (h.codChart (e x)) := by
    exact ContDiffAt.contMDiffAt
      (ContDiff.contDiffAt (contDiff_fst.comp h.equiv.symm.contDiff))
  have hdom : ContMDiffAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
      h.domChart.symm ((h.equiv.symm (h.codChart (e x))).1) := by
    rw [hcoord]
    exact contMDiffAt_symm_of_mem_maximalAtlas
      h.domChart_mem_maximalAtlas hxTarget
  exact hdom.comp (e x) (hlinear.comp (e x) hcod)


theorem sphereImmersionLocalRetraction_comp_eventuallyEq
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    sphereImmersionLocalRetraction h ∘ e =ᶠ[nhds x] id := by
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
  have hyTarget : h.domChart y ∈ h.domChart.target :=
    h.domChart.map_source hy
  have hyNormal := writtenInCharts_sphereTwo h hyTarget
  change h.domChart.symm ((h.equiv.symm (h.codChart (e y))).1) = y
  have hyNormal' :
      h.codChart (e y) = h.equiv (h.domChart y, 0) := by
    simpa [Function.comp_apply, h.domChart.left_inv hy] using hyNormal
  rw [hyNormal', h.equiv.symm_apply_apply]
  exact h.domChart.left_inv hy

theorem injective_mfderiv_of_isImmersionAtOfComplement_real
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    Function.Injective
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (modelWithCornersSelf ℝ EuclideanThree) e x) := by
  let r := sphereImmersionLocalRetraction h
  have hr : MDifferentiableAt
      (modelWithCornersSelf ℝ EuclideanThree)
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) r (e x) :=
    (contMDiffAt_sphereImmersionLocalRetraction h).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) e x :=
    h.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp :
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (r ∘ e) x =
        (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) r (e x)).comp
          (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (modelWithCornersSelf ℝ EuclideanThree) e x) :=
    mfderiv_comp x hr he
  have hid :
      mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (r ∘ e) x =
        ContinuousLinearMap.id ℝ
          (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x) := by
    rw [(sphereImmersionLocalRetraction_comp_eventuallyEq h).mfderiv_eq]
    exact mfderiv_id
  have hleftInverse :
      (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) r (e x)).comp
          (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
            (modelWithCornersSelf ℝ EuclideanThree) e x) =
        ContinuousLinearMap.id ℝ
          (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x) :=
    hcomp.symm.trans hid
  intro v w hvw
  have hv := congrArg
    (fun L : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x →L[ℝ]
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x ↦ L v)
    hleftInverse
  have hw := congrArg
    (fun L : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x →L[ℝ]
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x ↦ L w)
    hleftInverse
  simp only [ContinuousLinearMap.id_apply] at hv hw
  exact hv.symm.trans ((congrArg _ hvw).trans hw)

theorem injective_mvfderiv_of_isImmersionAtOfComplement_real
    (h : Manifold.IsImmersionAtOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    Function.Injective (mvfderiv
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e x) :=
  (NormedSpace.fromTangentSpace (e x)).injective.comp
    (injective_mfderiv_of_isImmersionAtOfComplement_real h)


noncomputable def embeddedSphereTangentPlane
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    Submodule ℝ EuclideanThree :=
  LinearMap.range
    (mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) e x).toLinearMap

noncomputable def embeddedSphereNormalLine
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    Submodule ℝ EuclideanThree :=
  (embeddedSphereTangentPlane e x)ᗮ


theorem finrank_embeddedSphereTangentPlane
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    Module.finrank ℝ (embeddedSphereTangentPlane e x) = 2 := by
  rw [embeddedSphereTangentPlane,
    LinearMap.finrank_range_of_inj
      (injective_mvfderiv_of_isImmersionAtOfComplement_real
        (isImmersionAtOfComplement_real_of_isSmoothEmbedding he x))]
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
  norm_num [Module.finrank_fin_fun]

theorem finrank_embeddedSphereNormalLine
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    Module.finrank ℝ (embeddedSphereNormalLine e x) = 1 := by
  have hsum :=
    (embeddedSphereTangentPlane e x).finrank_add_finrank_orthogonal
  rw [finrank_embeddedSphereTangentPlane he] at hsum
  norm_num [EuclideanThree, Module.finrank_fin_fun] at hsum
  change Module.finrank ℝ ((embeddedSphereTangentPlane e x)ᗮ) = 1
  omega

theorem isCompl_embeddedSphereTangentPlane_normalLine
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) :
    IsCompl (embeddedSphereTangentPlane e x) (embeddedSphereNormalLine e x) := by
  exact (embeddedSphereTangentPlane e x).isCompl_orthogonal

theorem mem_embeddedSphereNormalLine_iff
    (e : SphereTwo → EuclideanThree) (x : SphereTwo) (v : EuclideanThree) :
    v ∈ embeddedSphereNormalLine e x ↔
      ∀ w ∈ embeddedSphereTangentPlane e x, inner ℝ w v = 0 := by
  rw [embeddedSphereNormalLine, Submodule.mem_orthogonal]

theorem exists_nonzero_mem_embeddedSphereNormalLine
    (he : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    ∃ v : EuclideanThree, v ≠ 0 ∧ v ∈ embeddedSphereNormalLine e x := by
  have hne : embeddedSphereNormalLine e x ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ (embeddedSphereNormalLine e x) = 0 := by
      rw [hbot]
      simp
    rw [finrank_embeddedSphereNormalLine he] at hzero
    omega
  obtain ⟨v, hv, hvne⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨v, hvne, hv⟩

theorem EmbeddedSphereNormalChart.contMDiffOn_normalCoordinate
    {e : SphereTwo → EuclideanThree} {x : SphereTwo}
    (c : EmbeddedSphereNormalChart e x) :
    ContMDiffOn (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ ℝ) ∞
      c.normalCoordinate c.neighborhood := by
  change ContMDiffOn (modelWithCornersSelf ℝ EuclideanThree)
    (modelWithCornersSelf ℝ ℝ) ∞
    (fun y ↦ (c.normalForm.equiv.symm (c.normalForm.codChart y)).2)
    c.neighborhood
  intro y hy
  have hcod : ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ c.normalForm.codChart y :=
    contMDiffAt_of_mem_maximalAtlas c.normalForm.codChart_mem_maximalAtlas
      (c.neighborhood_subset_codChart_source hy)
  have hlinear : ContDiff ℝ ∞ (fun z : EuclideanThree ↦
      (c.normalForm.equiv.symm z).2) :=
    contDiff_snd.comp c.normalForm.equiv.symm.contDiff
  exact (hlinear.contDiffAt.contMDiffAt.comp y hcod).contMDiffWithinAt

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/GlobalNormal.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/GlobalNormalAdjugate.lean ======
section


open Function Set Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Topology.SphereSeparation

abbrev R3 := Fin 3 → ℝ

noncomputable def matrixAdjugateNormal
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x : R3) : R3 :=
  A.adjugateᵀ *ᵥ x

theorem continuous_matrixAdjugateNormal :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
      matrixAdjugateNormal p.1 p.2 := by
  exact (continuous_fst.matrix_adjugate.matrix_transpose).matrix_mulVec continuous_snd

theorem contDiff_matrixAdjugateNormal :
    ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
      matrixAdjugateNormal p.1 p.2 := by
  have hentry : ∀ i j : Fin 3,
      ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦ p.1 i j := by
    intro i j
    fun_prop
  have hadj : ∀ i j : Fin 3,
      ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
        p.1.adjugate i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 1 1).mul (hentry 2 2) |>.sub ((hentry 1 2).mul (hentry 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 1).mul (hentry 2 2)).neg.add ((hentry 0 2).mul (hentry 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 1).mul (hentry 1 2) |>.sub ((hentry 0 2).mul (hentry 1 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 1 0).mul (hentry 2 2)).neg.add ((hentry 1 2).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 0).mul (hentry 2 2) |>.sub ((hentry 0 2).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 0).mul (hentry 1 2)).neg.add ((hentry 0 2).mul (hentry 1 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 1 0).mul (hentry 2 1) |>.sub ((hentry 1 1).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentry 0 0).mul (hentry 2 1)).neg.add ((hentry 0 1).mul (hentry 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentry 0 0).mul (hentry 1 1) |>.sub ((hentry 0 1).mul (hentry 1 0))
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ ∞ fun p : Matrix (Fin 3) (Fin 3) ℝ × R3 ↦
    ∑ j, p.1.adjugate j i * p.2 j
  exact ContDiff.sum fun j _ ↦
    (hadj j i).mul ((contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_snd)

noncomputable def adjugateNormal (A : R3 →ₗ[ℝ] R3) (x : R3) : R3 :=
  matrixAdjugateNormal (LinearMap.toMatrix' A) x

private lemma adjugate_col_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.adjugate.col 0 = A.row 1 ⨯₃ A.row 2 := by
  ext i
  fin_cases i <;> simp [Matrix.adjugate_fin_three, cross_apply]
  ring

private lemma adjugate_col_one (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.adjugate.col 1 = A.row 2 ⨯₃ A.row 0 := by
  ext i
  fin_cases i <;> simp [Matrix.adjugate_fin_three, cross_apply] <;> ring

private lemma adjugate_col_two (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.adjugate.col 2 = A.row 0 ⨯₃ A.row 1 := by
  ext i
  fin_cases i <;> simp [Matrix.adjugate_fin_three, cross_apply]
  ring

theorem rank_le_one_of_adjugate_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hadj : A.adjugate = 0) : A.rank ≤ 1 := by
  have h12 : A.row 1 ⨯₃ A.row 2 = 0 := by
    rw [← adjugate_col_zero A, hadj]
    rfl
  have h20 : A.row 2 ⨯₃ A.row 0 = 0 := by
    rw [← adjugate_col_one A, hadj]
    rfl
  have h01 : A.row 0 ⨯₃ A.row 1 = 0 := by
    rw [← adjugate_col_two A, hadj]
    rfl
  have h02 : A.row 0 ⨯₃ A.row 2 = 0 := by
    rw [← cross_anticomm, h20, neg_zero]
  have h10 : A.row 1 ⨯₃ A.row 0 = 0 := by
    rw [← cross_anticomm, h01, neg_zero]
  have h21 : A.row 2 ⨯₃ A.row 1 = 0 := by
    rw [← cross_anticomm, h12, neg_zero]
  by_cases hrow : ∃ i, A.row i ≠ 0
  · obtain ⟨i, hi⟩ := hrow
    have hcross : ∀ j, A.row i ⨯₃ A.row j = 0 := by
      intro j
      fin_cases i <;> fin_cases j
      · exact cross_self _
      · exact h01
      · exact h02
      · exact h10
      · exact cross_self _
      · exact h12
      · exact h20
      · exact h21
      · exact cross_self _
    have hmultiple : ∀ j, ∃ c : ℝ, c • A.row i = A.row j := by
      intro j
      have hdep : ¬ LinearIndependent ℝ ![A.row i, A.row j] := by
        rw [← crossProduct_ne_zero_iff_linearIndependent]
        simp [hcross j]
      rw [LinearIndependent.pair_iff' hi, not_forall_not] at hdep
      exact hdep
    rw [Matrix.rank_eq_finrank_span_row]
    calc
      Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) ≤
          Module.finrank ℝ (ℝ ∙ A.row i) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro v ⟨j, rfl⟩
        exact Submodule.mem_span_singleton.mpr (hmultiple j)
      _ = 1 := finrank_span_singleton hi
  · have hAzero : A = 0 := by
      ext i j
      have hi : A.row i = 0 := not_ne_iff.mp (not_exists.mp hrow i)
      exact congrFun hi j
    simp [hAzero]


theorem adjugate_ne_zero_of_rank_eq_two (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hrank : A.rank = 2) : A.adjugate ≠ 0 := by
  intro hadj
  have := rank_le_one_of_adjugate_eq_zero A hadj
  omega


theorem adjugateNormal_orthogonal (A : R3 →ₗ[ℝ] R3) (x w : R3)
    (hdet : (LinearMap.toMatrix' A).det = 0) :
    A w ⬝ᵥ adjugateNormal A x = 0 := by
  let M := LinearMap.toMatrix' A
  rw [← LinearMap.toMatrix'_mulVec A w]
  change (M *ᵥ w) ⬝ᵥ (M.adjugateᵀ *ᵥ x) = 0
  rw [Matrix.dotProduct_transpose_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet]
  simp

theorem adjugateNormal_ne_zero_of_rank_two_of_mem_ker
    (A : R3 →ₗ[ℝ] R3) (x : R3) (hx : x ≠ 0)
    (hxker : A x = 0)
    (hrank : Module.finrank ℝ (LinearMap.range A) = 2) :
    adjugateNormal A x ≠ 0 := by
  let M := LinearMap.toMatrix' A
  have hrankM : M.rank = 2 := by
    rw [Matrix.rank, ← Matrix.toLin'_apply']
    change Module.finrank ℝ
      (LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' A))) = 2
    rw [Matrix.toLin'_toMatrix']
    exact hrank
  have hdet : M.det = 0 := by
    by_contra hdet
    have hfull : M.rank = 3 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    omega
  have hadj : M.adjugate ≠ 0 := adjugate_ne_zero_of_rank_eq_two M hrankM
  have hkerfin : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    rw [hrank] at h
    norm_num [Module.finrank_fin_fun] at h
    omega
  have hspan : ℝ ∙ x = LinearMap.ker A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact hxker
    · rw [finrank_span_singleton hx, hkerfin]
  have hlinne : Matrix.toLin' M.adjugate ≠ 0 := by
    intro hzero
    apply hadj
    apply Matrix.toLin'.injective
    simpa using hzero
  obtain ⟨z, hz⟩ : ∃ z : R3, Matrix.toLin' M.adjugate z ≠ 0 := by
    apply Classical.byContradiction
    intro hnone
    apply hlinne
    apply LinearMap.ext
    intro z
    exact not_ne_iff.mp (not_exists.mp hnone z)
  let y := M.adjugate *ᵥ z
  have hyne : y ≠ 0 := by simpa [y, Matrix.toLin'_apply] using hz
  have hyker : A y = 0 := by
    rw [← LinearMap.toMatrix'_mulVec A y]
    change M *ᵥ (M.adjugate *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet]
    simp
  have hyspan : y ∈ ℝ ∙ x := by
    rw [hspan]
    exact hyker
  rw [Submodule.mem_span_singleton] at hyspan
  obtain ⟨c, hcy⟩ := hyspan
  intro hnormal
  have hnormal' : M.adjugateᵀ *ᵥ x = 0 := by
    simpa [adjugateNormal, matrixAdjugateNormal, M] using hnormal
  have hdot : x ⬝ᵥ c • x = 0 := by
    rw [hcy]
    change x ⬝ᵥ M.adjugate *ᵥ z = 0
    rw [← Matrix.dotProduct_transpose_mulVec M.adjugate z x]
    simp [hnormal']
  rw [dotProduct_smul, smul_eq_mul] at hdot
  have hc : c ≠ 0 := by
    intro hc
    apply hyne
    rw [← hcy]
    simp [hc]
  have hself : x ⬝ᵥ x = 0 := (mul_eq_zero.mp hdot).resolve_left hc
  exact hx (dotProduct_self_eq_zero.mp hself)


noncomputable abbrev e3coord :
    EuclideanThree ≃L[ℝ] R3 :=
  EuclideanSpace.equiv (Fin 3) ℝ


noncomputable def coordinateLinearMap
    (A : EuclideanThree →L[ℝ]
      EuclideanThree) : R3 →ₗ[ℝ] R3 :=
  e3coord.toLinearMap.comp (A.toLinearMap.comp e3coord.symm.toLinearMap)

theorem finrank_range_coordinateLinearMap
    (A : EuclideanThree →L[ℝ]
      EuclideanThree) :
    Module.finrank ℝ (LinearMap.range (coordinateLinearMap A)) =
      Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  rw [coordinateLinearMap, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e3coord.symm.toLinearEquiv),
    LinearEquiv.finrank_map_eq]


noncomputable def euclideanAdjugateNormal
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree) :
      EuclideanThree :=
  e3coord.symm (adjugateNormal (coordinateLinearMap A) (e3coord x))

theorem euclideanAdjugateNormal_ne_zero
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree)
    (hx : x ≠ 0) (hxker : A x = 0)
    (hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2) :
    euclideanAdjugateNormal A x ≠ 0 := by
  apply e3coord.symm.injective.ne
  apply adjugateNormal_ne_zero_of_rank_two_of_mem_ker
  · exact e3coord.injective.ne hx
  · simp [coordinateLinearMap, hxker]
  · rw [finrank_range_coordinateLinearMap]
    exact hrank

theorem euclideanAdjugateNormal_mem_orthogonal_range
    (A : EuclideanThree →L[ℝ]
      EuclideanThree)
    (x : EuclideanThree)
    (hxker : A x = 0) :
    euclideanAdjugateNormal A x ∈
      Submodule.orthogonal (LinearMap.range A.toLinearMap) := by
  by_cases hx : x = 0
  · subst x
    simp [euclideanAdjugateNormal, adjugateNormal, matrixAdjugateNormal]
  rw [Submodule.mem_orthogonal]
  rintro w ⟨u, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [euclideanAdjugateNormal, e3coord,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm]
  change coordinateLinearMap A (e3coord u) ⬝ᵥ
    adjugateNormal (coordinateLinearMap A) (e3coord x) = 0
  apply adjugateNormal_orthogonal
  by_contra hdet
  let M := LinearMap.toMatrix' (coordinateLinearMap A)
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  have hcoordker : M *ᵥ e3coord x = 0 := by
    rw [LinearMap.toMatrix'_mulVec]
    simp [coordinateLinearMap, hxker]
  have hxzero : e3coord x = 0 := hinj (by simpa using hcoordker)
  exact hx (e3coord.injective (by simpa using hxzero))

noncomputable def sphereTwoBasepoint :
  SphereTwo :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩


noncomputable def radialProjection
    (y : EuclideanThree) :
    SphereTwo :=
    if hy : y = 0 then sphereTwoBasepoint else
    ⟨NormedSpace.normalize y,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hy)⟩

@[simp] theorem coe_radialProjection_of_ne_zero
    (y : EuclideanThree) (hy : y ≠ 0) :
    (radialProjection y : EuclideanThree) =
      NormedSpace.normalize y := by
  simp [radialProjection, hy]

@[simp] theorem radialProjection_coe_sphere
    (x : SphereTwo) :
    radialProjection x = x := by
  apply Subtype.ext
  rw [coe_radialProjection_of_ne_zero x (ne_zero_of_mem_unit_sphere x)]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (norm_eq_of_mem_sphere x)

theorem contDiffAt_normalize
    (y : EuclideanThree) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize y := by
  change ContDiffAt ℝ ∞ (fun z ↦ ‖z‖⁻¹ • z) y
  exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul
    contDiffAt_id

theorem contDiffAt_coe_radialProjection
    (y : EuclideanThree) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞
      (fun z ↦ (radialProjection z :
        EuclideanThree)) y := by
  apply (contDiffAt_normalize y hy).congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton hy] with z hz
  exact coe_radialProjection_of_ne_zero z hz


noncomputable def puncturedEuclideanThree : TopologicalSpace.Opens
    EuclideanThree :=
  ⟨{y | y ≠ 0}, isOpen_compl_singleton⟩


noncomputable def puncturedRadialProjection
    (y : puncturedEuclideanThree) :
    SphereTwo :=
  ⟨NormedSpace.normalize (y :
      EuclideanThree),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize y.property)⟩

theorem contMDiff_punctured_normalize :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞
      (fun y : puncturedEuclideanThree ↦
        NormedSpace.normalize (y :
          EuclideanThree)) := by
  intro y
  exact (contDiffAt_normalize y y.property).contMDiffAt.comp y
    (contMDiff_subtype_val.contMDiffAt)

theorem contMDiff_puncturedRadialProjection :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ∞
      puncturedRadialProjection := by
  let _ : Fact (Module.finrank ℝ
      EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree,
      Module.finrank_fin_fun]⟩
  exact contMDiff_punctured_normalize.codRestrict_sphere _


noncomputable def puncturedRadialExtension
    (e : SphereTwo →
      EuclideanThree) :
    puncturedEuclideanThree →
      EuclideanThree :=
  e ∘ puncturedRadialProjection

theorem contMDiff_puncturedRadialExtension
    {e : SphereTwo →
      EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞ e) :
    ContMDiff (modelWithCornersSelf ℝ
      EuclideanThree)
      (modelWithCornersSelf ℝ
        EuclideanThree) ∞
      (puncturedRadialExtension e) := by
  exact he.contMDiff.comp contMDiff_puncturedRadialProjection


noncomputable def spherePointInPunctured
    (x : SphereTwo) :
    puncturedEuclideanThree :=
  ⟨x, ne_zero_of_mem_unit_sphere x⟩

@[simp] theorem puncturedRadialExtension_spherePoint
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    puncturedRadialExtension e (spherePointInPunctured x) = e x := by
  simp [puncturedRadialExtension, puncturedRadialProjection,
    spherePointInPunctured, NormedSpace.normalize_eq_self_of_norm_eq_one,
    norm_eq_of_mem_sphere]


noncomputable def radialExtensionDerivative
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    EuclideanThree →L[ℝ]
      EuclideanThree :=
  mvfderiv (modelWithCornersSelf ℝ
    EuclideanThree)
    (puncturedRadialExtension e) (spherePointInPunctured x)


noncomputable def embeddedSphereAdjugateNormal
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo) :
    EuclideanThree :=
  euclideanAdjugateNormal (radialExtensionDerivative e x) x

theorem embeddedSphereAdjugateNormal_spec
    (e : SphereTwo →
      EuclideanThree)
    (x : SphereTwo)
    (hker : radialExtensionDerivative e x x = 0)
    (hrank : Module.finrank ℝ
      (LinearMap.range (radialExtensionDerivative e x).toLinearMap) = 2)
    (hrange : LinearMap.range (radialExtensionDerivative e x).toLinearMap =
      embeddedSphereTangentPlane e x) :
    embeddedSphereAdjugateNormal e x ≠ 0 ∧
      embeddedSphereAdjugateNormal e x ∈
        embeddedSphereNormalLine e x := by
  constructor
  · exact euclideanAdjugateNormal_ne_zero _ _
      (ne_zero_of_mem_unit_sphere x) hker hrank
  · rw [embeddedSphereNormalLine, ← hrange]
    exact euclideanAdjugateNormal_mem_orthogonal_range _ _ hker

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/GlobalNormalAdjugate.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/RadialExtensionDerivative.lean ======
section


open Function Set
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Topology.SphereSeparation

theorem mvfderiv_subtypeVal_punctured (y : puncturedEuclideanThree) :
    mvfderiv (modelWithCornersSelf ℝ EuclideanThree)
      ((↑) : puncturedEuclideanThree → EuclideanThree)
      y = ContinuousLinearMap.id ℝ EuclideanThree := by
  have hdiff : MDifferentiableAt
      (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree)
      ((↑) : puncturedEuclideanThree → EuclideanThree)
      y :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  rw [hdiff.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph,
    PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    chartAt_self_eq]
  change fderiv ℝ
      (Subtype.val ∘ ⇑(chartAt EuclideanThree
        y).symm)
      (y : EuclideanThree) = ContinuousLinearMap.id ℝ EuclideanThree
  have heq :
      (Subtype.val ∘ ⇑(chartAt EuclideanThree
        y).symm) =ᶠ[nhds (y : EuclideanThree)]
        id := by
    have hraw :=
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := EuclideanThree) puncturedEuclideanThree
        (x := y)).symm
    have hamb : chartAt EuclideanThree
        (y : EuclideanThree) =
        OpenPartialHomeomorph.refl EuclideanThree :=
      @chartAt_self_eq EuclideanThree _
        (y : EuclideanThree)
    rw [hamb] at hraw
    simpa [OpenPartialHomeomorph.refl_apply, Function.comp_def] using hraw
  rw [heq.fderiv_eq]
  exact fderiv_id

theorem mvfderiv_eq_fderiv_self (f : EuclideanThree → EuclideanThree)
    (x : EuclideanThree) :
    mvfderiv (modelWithCornersSelf ℝ EuclideanThree)
      f x = fderiv ℝ f x := by
  rw [mvfderiv, mfderiv_eq_fderiv]
  ext v
  rfl

theorem mfderiv_subtypeVal_punctured (y : puncturedEuclideanThree) :
    mfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree)
      ((↑) : puncturedEuclideanThree → EuclideanThree)
      y = ContinuousLinearMap.id ℝ EuclideanThree := by
  have h := mvfderiv_subtypeVal_punctured y
  rw [mvfderiv] at h
  ext v
  have hv := congrArg (fun L : EuclideanThree →L[ℝ] EuclideanThree ↦ L v) h
  exact hv

theorem mvfderiv_punctured_normalize (x : SphereTwo) :
    mvfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (fun y : puncturedEuclideanThree ↦
        NormedSpace.normalize (y : EuclideanThree))
      (spherePointInPunctured x) =
        unitSphereTangentProjection (x : EuclideanThree) := by
  let y := spherePointInPunctured x
  have hdiff : MDifferentiableAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree)
      (fun z : puncturedEuclideanThree ↦
        NormedSpace.normalize (z : EuclideanThree)) y :=
    contMDiff_punctured_normalize.contMDiffAt.mdifferentiableAt (by simp)
  rw [hdiff.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph,
    PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    chartAt_self_eq]
  change fderiv ℝ
      (NormedSpace.normalize ∘ Subtype.val ∘
        ⇑(chartAt EuclideanThree y).symm)
      (x : EuclideanThree) =
        unitSphereTangentProjection (x : EuclideanThree)
  have hchart :
      (Subtype.val ∘ ⇑(chartAt EuclideanThree y).symm) =ᶠ[
        nhds (x : EuclideanThree)] id := by
    have hraw :=
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := EuclideanThree) puncturedEuclideanThree (x := y)).symm
    have hamb : chartAt EuclideanThree (y : EuclideanThree) =
        OpenPartialHomeomorph.refl EuclideanThree :=
      @chartAt_self_eq EuclideanThree _ (y : EuclideanThree)
    rw [hamb] at hraw
    simpa [OpenPartialHomeomorph.refl_apply, Function.comp_def,
      y, spherePointInPunctured] using hraw
  have heq :
      (NormedSpace.normalize ∘ Subtype.val ∘
        ⇑(chartAt EuclideanThree y).symm) =ᶠ[
          nhds (x : EuclideanThree)] NormedSpace.normalize := by
    filter_upwards [hchart] with z hz
    exact congrArg NormedSpace.normalize hz
  rw [heq.fderiv_eq,
    fderiv_normalize_of_norm_eq_one (norm_eq_of_mem_sphere x)]

@[simp] theorem puncturedRadialProjection_spherePoint (x : SphereTwo) :
    puncturedRadialProjection (spherePointInPunctured x) = x := by
  apply Subtype.ext
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (norm_eq_of_mem_sphere x)

theorem radialProjectionDerivative_inclusion_comp (x : SphereTwo) :
    (mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      ((↑) : SphereTwo → EuclideanThree) x).comp
        (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
          puncturedRadialProjection (spherePointInPunctured x)) =
      unitSphereTangentProjection (x : EuclideanThree) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  let y := spherePointInPunctured x
  have hcoe : MDifferentiableAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree)
      ((↑) : SphereTwo → EuclideanThree) (puncturedRadialProjection y) :=
    (contMDiff_coe_sphere (E := EuclideanThree) (n := 2) (m := ∞)).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection y :=
    contMDiff_puncturedRadialProjection.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hcoe hp
  have hmvcomp :
      mvfderiv (modelWithCornersSelf ℝ EuclideanThree)
        (((↑) : SphereTwo → EuclideanThree) ∘ puncturedRadialProjection) y =
      (mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
        ((↑) : SphereTwo → EuclideanThree) (puncturedRadialProjection y)).comp
          (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
            (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
            puncturedRadialProjection y) := by
    rw [mvfderiv, hcomp]
    rfl
  rw [puncturedRadialProjection_spherePoint] at hmvcomp
  change _ = unitSphereTangentProjection (x : EuclideanThree)
  rw [← mvfderiv_punctured_normalize x]
  set_option backward.isDefEq.respectTransparency false in
    simpa [y, Function.comp_def, puncturedRadialProjection,
      spherePointInPunctured] using hmvcomp.symm

theorem radialProjectionDerivative_surjective (x : SphereTwo) :
    Function.Surjective
      (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
        puncturedRadialProjection (spherePointInPunctured x)) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  let inc := mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
    ((↑) : SphereTwo → EuclideanThree) x
  let dp := mfderiv (modelWithCornersSelf ℝ EuclideanThree)
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
    puncturedRadialProjection (spherePointInPunctured x)
  intro v
  have hv : inc v ∈ (ℝ ∙ (x : EuclideanThree))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (E := EuclideanThree) (n := 2) x]
    exact ⟨v, rfl⟩
  rw [← range_unitSphereTangentProjection
    (x := (x : EuclideanThree)) (norm_eq_of_mem_sphere x)] at hv
  obtain ⟨z, hz⟩ := hv
  refine ⟨z, ?_⟩
  apply injective_mvfderiv_subtypeVal_sphere (E := EuclideanThree) (n := 2) x
  have hcomp := radialProjectionDerivative_inclusion_comp x
  have happly := congrArg
    (fun L : EuclideanThree →L[ℝ] EuclideanThree ↦ L z) hcomp
  change inc (dp z) = inc v
  set_option backward.isDefEq.respectTransparency false in
    have hfirst := happly
    change inc (dp z) =
      unitSphereTangentProjection (x : EuclideanThree) z at hfirst
    exact hfirst.trans hz

theorem radialProjectionDerivative_apply_self (x : SphereTwo) :
    mfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection (spherePointInPunctured x)
      (x : EuclideanThree) = 0 := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  apply injective_mvfderiv_subtypeVal_sphere (E := EuclideanThree) (n := 2) x
  have hcomp := radialProjectionDerivative_inclusion_comp x
  have happly := congrArg
    (fun L : EuclideanThree →L[ℝ] EuclideanThree ↦ L (x : EuclideanThree)) hcomp
  set_option backward.isDefEq.respectTransparency false in
    let inc := mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      ((↑) : SphereTwo → EuclideanThree) x
    let dp := mfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection (spherePointInPunctured x)
    change inc (dp (x : EuclideanThree)) = inc 0
    change inc (dp (x : EuclideanThree)) =
      unitSphereTangentProjection (x : EuclideanThree) x at happly
    have hproj := unitSphereTangentProjection_apply_self
      (x := (x : EuclideanThree)) (norm_eq_of_mem_sphere x)
    exact happly.trans (hproj.trans (map_zero inc).symm)

theorem radialExtensionDerivative_eq_comp
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    radialExtensionDerivative e x =
      (mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
        e x).comp
        (mfderiv (modelWithCornersSelf ℝ EuclideanThree)
          (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
          puncturedRadialProjection (spherePointInPunctured x)) := by
  let y := spherePointInPunctured x
  have he' : MDifferentiableAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree)
      e (puncturedRadialProjection y) :=
    he.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection y :=
    contMDiff_puncturedRadialProjection.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y he' hp
  rw [puncturedRadialProjection_spherePoint] at hcomp
  rw [radialExtensionDerivative, puncturedRadialExtension]
  rw [mvfderiv, hcomp]
  rfl

theorem radialExtensionDerivative_apply_self
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    radialExtensionDerivative e x (x : EuclideanThree) = 0 := by
  have hcomp := radialExtensionDerivative_eq_comp he x
  have happly := congrArg
    (fun L : EuclideanThree →L[ℝ] EuclideanThree ↦ L (x : EuclideanThree)) hcomp
  have hzero := radialProjectionDerivative_apply_self x
  set_option backward.isDefEq.respectTransparency false in
    let de := mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) e x
    let dp := mfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection (spherePointInPunctured x)
    change radialExtensionDerivative e x x = de (dp (x : EuclideanThree)) at happly
    change dp (x : EuclideanThree) = (0 : TangentSpace
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) x) at hzero
    exact happly.trans ((congrArg de hzero).trans (map_zero de))

theorem range_radialExtensionDerivative
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    LinearMap.range (radialExtensionDerivative e x).toLinearMap =
      embeddedSphereTangentPlane e x := by
  have hcomp := radialExtensionDerivative_eq_comp he x
  have hrange := congrArg
    (fun L : EuclideanThree →L[ℝ] EuclideanThree ↦
      LinearMap.range L.toLinearMap) hcomp
  rw [hrange]
  rw [embeddedSphereTangentPlane]
  set_option backward.isDefEq.respectTransparency false in
    let de := mvfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) e x
    let dp := mfderiv (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      puncturedRadialProjection (spherePointInPunctured x)
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨dp w, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := radialProjectionDerivative_surjective x v
      refine ⟨w, ?_⟩
      change de (dp w) = de v
      exact congrArg de hw

theorem finrank_range_radialExtensionDerivative
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    Module.finrank ℝ
      (LinearMap.range (radialExtensionDerivative e x).toLinearMap) = 2 := by
  rw [range_radialExtensionDerivative he x,
    finrank_embeddedSphereTangentPlane he]

theorem embeddedSphereAdjugateNormal_ne_zero_mem
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    embeddedSphereAdjugateNormal e x ≠ 0 ∧
      embeddedSphereAdjugateNormal e x ∈ embeddedSphereNormalLine e x :=
  embeddedSphereAdjugateNormal_spec e x
    (radialExtensionDerivative_apply_self he x)
    (finrank_range_radialExtensionDerivative he x)
    (range_radialExtensionDerivative he x)

noncomputable def puncturedLiftAt (x : SphereTwo) (z : EuclideanThree) :
    puncturedEuclideanThree :=
  if hz : z ≠ 0 then ⟨z, hz⟩ else spherePointInPunctured x

theorem contMDiffAt_puncturedLiftAt (x : SphereTwo) :
    ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (puncturedLiftAt x) (x : EuclideanThree) := by
  rw [← ContMDiffAt.subtypeVal_comp_iff puncturedEuclideanThree
    (puncturedLiftAt x) (x : EuclideanThree)]
  apply ContDiffAt.contMDiffAt
  apply (contDiffAt_id : ContDiffAt ℝ ∞ id
    (x : EuclideanThree)).congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton
    (ne_zero_of_mem_unit_sphere x)] with z hz
  change z ≠ 0 at hz
  simp [puncturedLiftAt, hz]

theorem contMDiffAt_radialProjection (x : SphereTwo) :
    ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ∞
      radialProjection (x : EuclideanThree) := by
  have hlocal : ContMDiffAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) ∞
      (puncturedRadialProjection ∘ puncturedLiftAt x)
      (x : EuclideanThree) :=
    contMDiff_puncturedRadialProjection.contMDiffAt.comp _
      (contMDiffAt_puncturedLiftAt x)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton
    (ne_zero_of_mem_unit_sphere x)] with z hz
  change z ≠ 0 at hz
  apply Subtype.ext
  simp [puncturedLiftAt, puncturedRadialProjection,
    radialProjection, hz]

noncomputable def totalRadialExtension
    (e : SphereTwo → EuclideanThree) (z : EuclideanThree) : EuclideanThree :=
  e (radialProjection z)

theorem contDiffAt_totalRadialExtension
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    ContDiffAt ℝ ∞ (totalRadialExtension e) (x : EuclideanThree) := by
  apply ContMDiffAt.contDiffAt
  exact he.contMDiff.contMDiffAt.comp _ (contMDiffAt_radialProjection x)

theorem radialExtensionDerivative_eq_fderiv_total
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    radialExtensionDerivative e x =
      fderiv ℝ (totalRadialExtension e) (x : EuclideanThree) := by
  let y := spherePointInPunctured x
  have hdiff : MDifferentiableAt (modelWithCornersSelf ℝ EuclideanThree)
      (modelWithCornersSelf ℝ EuclideanThree)
      (puncturedRadialExtension e) y :=
    (contMDiff_puncturedRadialExtension he).contMDiffAt.mdifferentiableAt
      (by simp)
  rw [radialExtensionDerivative]
  change mvfderiv (modelWithCornersSelf ℝ EuclideanThree)
    (puncturedRadialExtension e) y = _
  rw [hdiff.mvfderiv]
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph,
    PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    chartAt_self_eq]
  change fderiv ℝ
      (puncturedRadialExtension e ∘
        ⇑(chartAt EuclideanThree y).symm)
      (x : EuclideanThree) =
        fderiv ℝ (totalRadialExtension e) (x : EuclideanThree)
  have hchart :
      (Subtype.val ∘ ⇑(chartAt EuclideanThree y).symm) =ᶠ[
        nhds (x : EuclideanThree)] id := by
    have hraw :=
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := EuclideanThree) puncturedEuclideanThree (x := y)).symm
    have hamb : chartAt EuclideanThree (y : EuclideanThree) =
        OpenPartialHomeomorph.refl EuclideanThree :=
      @chartAt_self_eq EuclideanThree _ (y : EuclideanThree)
    rw [hamb] at hraw
    simpa [OpenPartialHomeomorph.refl_apply, Function.comp_def,
      y, spherePointInPunctured] using hraw
  have heq :
      (puncturedRadialExtension e ∘
        ⇑(chartAt EuclideanThree y).symm) =ᶠ[
          nhds (x : EuclideanThree)] totalRadialExtension e := by
    filter_upwards [hchart] with z hz
    have hz' : (((chartAt EuclideanThree y).symm z :
        puncturedEuclideanThree) : EuclideanThree) = z := by
      simpa [Function.comp_def] using hz
    have hz0 : z ≠ 0 := by
      rw [← hz']
      exact (chartAt EuclideanThree y).symm z |>.property
    change e (puncturedRadialProjection
      ((chartAt EuclideanThree y).symm z)) = e (radialProjection z)
    congr 1
    apply Subtype.ext
    rw [coe_radialProjection_of_ne_zero z hz0]
    exact congrArg NormedSpace.normalize hz'
  exact heq.fderiv_eq

theorem contMDiff_radialExtensionDerivative
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ
        (EuclideanThree →L[ℝ] EuclideanThree)) ∞
      (radialExtensionDerivative e) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  intro x
  have hfd : ContDiffAt ℝ ∞
      (fderiv ℝ (totalRadialExtension e)) (x : EuclideanThree) :=
    (contDiffAt_totalRadialExtension he x).fderiv_right (by simp)
  have hcoe : ContMDiffAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      ((↑) : SphereTwo → EuclideanThree) x :=
    (contMDiff_coe_sphere (E := EuclideanThree) (n := 2)
      (m := ∞)).contMDiffAt
  have hcomp : ContMDiffAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ
        (EuclideanThree →L[ℝ] EuclideanThree)) ∞
      (fderiv ℝ (totalRadialExtension e) ∘
        ((↑) : SphereTwo → EuclideanThree)) x :=
    hfd.contMDiffAt.comp x hcoe
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [] with y
  exact radialExtensionDerivative_eq_fderiv_total he y

noncomputable def coordinateMatrixLinearMap :
    (EuclideanThree →L[ℝ] EuclideanThree) →ₗ[ℝ]
      Matrix (Fin 3) (Fin 3) ℝ where
  toFun A := LinearMap.toMatrix' (coordinateLinearMap A)
  map_add' A B := by
    ext i j
    simp [coordinateLinearMap]
  map_smul' c A := by
    ext i j
    simp [coordinateLinearMap]

noncomputable def coordinateMatrix :
    (EuclideanThree →L[ℝ] EuclideanThree) →L[ℝ]
      Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap coordinateMatrixLinearMap

theorem coordinateMatrix_apply
    (A : EuclideanThree →L[ℝ] EuclideanThree) :
    coordinateMatrix A = LinearMap.toMatrix' (coordinateLinearMap A) := rfl

theorem contMDiff_sphereCoordinates : ContMDiff
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
    (modelWithCornersSelf ℝ R3) ∞
    (fun x : SphereTwo ↦ e3coord (x : EuclideanThree)) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  exact e3coord.contDiff.contMDiff.comp
    (contMDiff_coe_sphere (E := EuclideanThree) (n := 2) (m := ∞))

theorem contMDiff_coordinateEmbeddedSphereAdjugateNormal
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) : ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ R3) ∞
      (fun x : SphereTwo ↦ matrixAdjugateNormal
        (coordinateMatrix (radialExtensionDerivative e x))
        (e3coord (x : EuclideanThree))) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  have hentryAmbient : ∀ i j : Fin 3, ContDiff ℝ ∞
      (fun A : EuclideanThree →L[ℝ] EuclideanThree ↦
        coordinateMatrix A i j) := by
    intro i j
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp
      ((contDiff_apply ℝ (fun _ => Fin 3 → ℝ) i).comp coordinateMatrix.contDiff)
  have hadjAmbient : ∀ i j : Fin 3, ContDiff ℝ ∞
      (fun A : EuclideanThree →L[ℝ] EuclideanThree ↦
        (coordinateMatrix A).adjugate i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_three] using
        (hentryAmbient 1 1).mul (hentryAmbient 2 2) |>.sub
          ((hentryAmbient 1 2).mul (hentryAmbient 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentryAmbient 0 1).mul (hentryAmbient 2 2)).neg.add
          ((hentryAmbient 0 2).mul (hentryAmbient 2 1))
    · simpa [Matrix.adjugate_fin_three] using
        (hentryAmbient 0 1).mul (hentryAmbient 1 2) |>.sub
          ((hentryAmbient 0 2).mul (hentryAmbient 1 1))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentryAmbient 1 0).mul (hentryAmbient 2 2)).neg.add
          ((hentryAmbient 1 2).mul (hentryAmbient 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentryAmbient 0 0).mul (hentryAmbient 2 2) |>.sub
          ((hentryAmbient 0 2).mul (hentryAmbient 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentryAmbient 0 0).mul (hentryAmbient 1 2)).neg.add
          ((hentryAmbient 0 2).mul (hentryAmbient 1 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentryAmbient 1 0).mul (hentryAmbient 2 1) |>.sub
          ((hentryAmbient 1 1).mul (hentryAmbient 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        ((hentryAmbient 0 0).mul (hentryAmbient 2 1)).neg.add
          ((hentryAmbient 0 1).mul (hentryAmbient 2 0))
    · simpa [Matrix.adjugate_fin_three] using
        (hentryAmbient 0 0).mul (hentryAmbient 1 1) |>.sub
          ((hentryAmbient 0 1).mul (hentryAmbient 1 0))
  have hadj : ∀ i j : Fin 3, ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ ℝ) ∞
      (fun x : SphereTwo ↦
        (coordinateMatrix (radialExtensionDerivative e x)).adjugate i j) := by
    intro i j
    exact (hadjAmbient i j).comp_contMDiff
      (contMDiff_radialExtensionDerivative he)
  have hx := contMDiff_sphereCoordinates
  rw [contMDiff_pi_space]
  intro i
  change ContMDiff
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
    (modelWithCornersSelf ℝ ℝ) ∞
    (fun x : SphereTwo ↦
      ∑ j, (coordinateMatrix (radialExtensionDerivative e x)).adjugate j i *
        e3coord (x : EuclideanThree) j)
  exact ContMDiff.sum fun j _ ↦
    (hadj j i).mul ((contDiff_apply ℝ (fun _ => ℝ) j).contMDiff.comp hx)

theorem contMDiff_embeddedSphereAdjugateNormal
    {e : SphereTwo → EuclideanThree}
    (he : Manifold.IsSmoothEmbedding
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (embeddedSphereAdjugateNormal e) := by
  let _ : Fact (Module.finrank ℝ EuclideanThree = 2 + 1) := ⟨by
    norm_num [EuclideanThree, Module.finrank_fin_fun]⟩
  have htransport : ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
      (modelWithCornersSelf ℝ EuclideanThree) ∞
      (fun x : SphereTwo ↦ e3coord.symm (matrixAdjugateNormal
        (coordinateMatrix (radialExtensionDerivative e x))
        (e3coord (x : EuclideanThree)))) := by
    exact e3coord.symm.contDiff.contMDiff.comp
      (contMDiff_coordinateEmbeddedSphereAdjugateNormal he)
  apply htransport.congr
  intro x
  rfl

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/RadialExtensionDerivative.lean ======
