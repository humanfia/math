-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckAlgebra.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereOrthogonalFixedPoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderFreeGroupClassification.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderDeckClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.Normed.Affine.Isometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderDeckRepresentation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckAlgebra.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

local notation "CylinderAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : CylinderAmbient) 1

theorem cylinderDeck_involution_eq_neg_of_sphere_free
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hinvolution : Function.Involutive (A : CylinderAmbient → CylinderAmbient))
    (hfree : ∀ y : SphereTwo, A (y : CylinderAmbient) ≠ (y : CylinderAmbient)) :
    A = LinearIsometryEquiv.neg ℝ := by
  classical
  apply LinearIsometryEquiv.ext
  intro v
  change A v = -v
  let w : CylinderAmbient := v + A v
  have hwfixed : A w = w := by
    change A (v + A v) = v + A v
    rw [map_add, hinvolution v]
    exact add_comm _ _
  have hwzero : w = 0 := by
    by_contra hwne
    have hnorm : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := norm_smul_inv_norm hwne
    let y : SphereTwo := ⟨(‖w‖⁻¹ : ℝ) • w, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
    apply hfree y
    change A ((‖w‖⁻¹ : ℝ) • w) = (‖w‖⁻¹ : ℝ) • w
    rw [map_smul, hwfixed]
  apply (add_eq_zero_iff_eq_neg).mp
  change v + A v = 0 at hwzero
  rw [add_comm]
  exact hwzero

theorem cylinderDeck_not_square_neg
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient) :
    ¬ ∀ v : CylinderAmbient, A (A v) = -v := by
  intro hsquare
  let L : CylinderAmbient →ₗ[ℝ] CylinderAmbient := A.toLinearEquiv.toLinearMap
  have hlinear : L.comp L = (-1 : ℝ) • (LinearMap.id :
      CylinderAmbient →ₗ[ℝ] CylinderAmbient) := by
    apply LinearMap.ext
    intro v
    change A (A v) = (-1 : ℝ) • v
    simpa only [neg_one_smul] using hsquare v
  have hdet := congrArg
    (fun B : CylinderAmbient →ₗ[ℝ] CylinderAmbient => LinearMap.det B) hlinear
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id] at hdet
  norm_num [finrank_euclideanSpace_fin] at hdet
  nlinarith [sq_nonneg (LinearMap.det L)]

theorem cylinderDeck_reflection_eq_neg_of_free
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hsquare : Function.Involutive (A : CylinderAmbient → CylinderAmbient) ∨
      ∀ v : CylinderAmbient, A (A v) = -v)
    (hfree : ∀ p : SphereTwo × ℝ,
      (A (p.1 : CylinderAmbient), -p.2) ≠ ((p.1 : CylinderAmbient), p.2)) :
    A = LinearIsometryEquiv.neg ℝ := by
  have hinvolution : Function.Involutive (A : CylinderAmbient → CylinderAmbient) :=
    hsquare.resolve_right (cylinderDeck_not_square_neg A)
  apply cylinderDeck_involution_eq_neg_of_sphere_free A hinvolution
  intro y hy
  apply hfree (y, 0)
  exact Prod.ext hy (neg_zero : -(0 : ℝ) = 0)

theorem cylinderDeck_antipodal_comp_reflection_fixes_central
    (A : CylinderAmbient ≃ₗᵢ[ℝ] CylinderAmbient)
    (hsquare : Function.Involutive (A : CylinderAmbient → CylinderAmbient) ∨
      ∀ v : CylinderAmbient, A (A v) = -v)
    (hfree : ∀ p : SphereTwo × ℝ,
      (A (p.1 : CylinderAmbient), -p.2) ≠ ((p.1 : CylinderAmbient), p.2))
    (y : SphereTwo) :
    ((fun p : CylinderAmbient × ℝ => (-p.1, p.2)) ∘
      (fun p : CylinderAmbient × ℝ => (A p.1, -p.2)))
        ((y : CylinderAmbient), 0) = ((y : CylinderAmbient), 0) := by
  have hA := cylinderDeck_reflection_eq_neg_of_free A hsquare hfree
  change (-A (y : CylinderAmbient), -(0 : ℝ)) = ((y : CylinderAmbient), 0)
  rw [hA]
  simp only [LinearIsometryEquiv.coe_neg, neg_neg, neg_zero]

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderDeckAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereOrthogonalFixedPoint.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient

theorem sphereOrthogonal_exists_nonzero_square_fixed (A : OrthogonalThree) :
    ∃ v : SphereAmbient, v ≠ 0 ∧ A (A v) = v := by
  classical
  let L : SphereAmbient →ₗ[ℝ] SphereAmbient := A.toLinearMap - A.symm.toLinearMap
  have hadj : LinearMap.adjoint L = -L := by
    simp only [L, map_sub, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
      LinearIsometryEquiv.symm_symm, neg_sub]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let B : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis L
  have htranspose : B.transpose = -B := by
    have ht := LinearMap.toMatrix_adjoint b b L
    rw [hadj, map_neg] at ht
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using ht.symm
  have hdet := congrArg Matrix.det htranspose
  rw [Matrix.det_transpose, Matrix.det_neg] at hdet
  norm_num at hdet
  have hzero : Matrix.det B = 0 := by linarith
  have hdetL : LinearMap.det L = 0 :=
    (LinearMap.det_toMatrix b.toBasis L).symm.trans hzero
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdetL
  obtain ⟨v, hvker, hv⟩ := (LinearMap.ker L).ne_bot_iff.mp hker
  have hLv : L v = 0 := hvker
  change A v - A.symm v = 0 at hLv
  have hAv : A v = A.symm v := sub_eq_zero.mp hLv
  refine ⟨v, hv, ?_⟩
  rw [hAv, A.apply_symm_apply]

theorem sphereOrthogonal_square_has_fixed_point (A : OrthogonalThree) :
    ∃ y : SphereTwo, A (A (y : SphereAmbient)) = (y : SphereAmbient) := by
  obtain ⟨v, hv, hfixed⟩ := sphereOrthogonal_exists_nonzero_square_fixed A
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  let y : SphereTwo := ⟨(‖v‖⁻¹ : ℝ) • v, by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  refine ⟨y, ?_⟩
  change A (A ((‖v‖⁻¹ : ℝ) • v)) = (‖v‖⁻¹ : ℝ) • v
  simp only [map_smul, hfixed]

theorem sphereOrthogonal_square_eq_one_of_mem_free_subgroup
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient))
    (A : OrthogonalThree) (hA : A ∈ G) : A * A = 1 := by
  by_contra hne
  obtain ⟨y, hy⟩ := sphereOrthogonal_square_has_fixed_point A
  apply hfree (A * A) (G.mul_mem hA hA) hne y
  exact hy

theorem sphereOrthogonal_eq_one_or_neg_of_mem_free_subgroup
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient))
    (A : OrthogonalThree) (hA : A ∈ G) :
    A = 1 ∨ A = LinearIsometryEquiv.neg ℝ := by
  classical
  by_cases hne : A = 1
  · exact Or.inl hne
  right
  have hsquare := sphereOrthogonal_square_eq_one_of_mem_free_subgroup G hfree A hA
  have hinvolution : Function.Involutive (A : SphereAmbient → SphereAmbient) := by
    intro v
    exact congrArg (fun B : OrthogonalThree => B v) hsquare
  exact cylinderDeck_involution_eq_neg_of_sphere_free A hinvolution (hfree A hA hne)

theorem sphereOrthogonal_free_subgroup_eq_bot_or_antipodal
    (G : Subgroup OrthogonalThree)
    (hfree : ∀ A : OrthogonalThree, A ∈ G → A ≠ 1 →
      ∀ y : SphereTwo, A (y : SphereAmbient) ≠ (y : SphereAmbient)) :
    G = ⊥ ∨ G = Subgroup.zpowers (LinearIsometryEquiv.neg ℝ : OrthogonalThree) := by
  classical
  by_cases hneg : (LinearIsometryEquiv.neg ℝ : OrthogonalThree) ∈ G
  · right
    apply le_antisymm
    · intro A hA
      rcases sphereOrthogonal_eq_one_or_neg_of_mem_free_subgroup G hfree A hA with
        h | h
      · rw [h]
        exact Subgroup.one_mem _
      · rw [h]
        exact Subgroup.mem_zpowers _
    · exact Subgroup.zpowers_le.mpr hneg
  · left
    apply (Subgroup.eq_bot_iff_forall G).mpr
    intro A hA
    rcases sphereOrthogonal_eq_one_or_neg_of_mem_free_subgroup G hfree A hA with
      h | h
    · exact h
    · exact False.elim (hneg (h ▸ hA))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereOrthogonalFixedPoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderFreeGroupClassification.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient
local notation "LineIsometry" => ℝ ≃ᵃⁱ[ℝ] ℝ
local notation "CylinderIsometry" => OrthogonalThree × LineIsometry

private theorem cylinderFree_line_translation_or_reflection (b : LineIsometry) :
    (∃ c : ℝ, b = AffineIsometryEquiv.vaddConst ℝ c) ∨
      ∃ c : ℝ, b = AffineIsometryEquiv.pointReflection ℝ c := by
  let epsilon : ℝ := b.linearIsometryEquiv 1
  have hformula (s : ℝ) : b s = epsilon * s + b 0 := by
    have hv := b.map_vadd (0 : ℝ) s
    change b (s + 0) = b.linearIsometryEquiv s + b 0 at hv
    rw [add_zero] at hv
    have hlin : b.linearIsometryEquiv s = s * epsilon := by
      have h := LinearIsometryEquiv.map_smul (e := b.linearIsometryEquiv) s (1 : ℝ)
      simpa only [smul_eq_mul, mul_one] using h
    rw [hv, hlin, mul_comm s epsilon]
  have hsquare : epsilon ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (b.linearIsometryEquiv.norm_map (1 : ℝ))
    simpa only [Real.norm_eq_abs, abs_one, one_pow, sq_abs] using h
  rcases sq_eq_one_iff.mp hsquare with hplus | hminus
  · left
    refine ⟨b 0, ?_⟩
    apply AffineIsometryEquiv.ext
    intro s
    change b s = s + b 0
    rw [hformula, hplus, one_mul]
  · right
    refine ⟨b 0 / 2, ?_⟩
    apply AffineIsometryEquiv.ext
    intro s
    change b s = (b 0 / 2 - s) + b 0 / 2
    rw [hformula, hminus]
    ring

private theorem cylinderFree_line_square_and_fixed (b : LineIsometry)
    (hb : b = 1 ∨ ∃ c : ℝ, b = AffineIsometryEquiv.pointReflection ℝ c) :
    b * b = 1 ∧ ∃ s : ℝ, b s = s := by
  rcases hb with h | ⟨c, h⟩
  · subst b
    exact ⟨one_mul 1, 0, rfl⟩
  · subst b
    constructor
    · apply AffineIsometryEquiv.ext
      intro s
      change AffineIsometryEquiv.pointReflection ℝ c
        (AffineIsometryEquiv.pointReflection ℝ c s) = s
      exact AffineIsometryEquiv.pointReflection_involutive c s
    · exact ⟨c, AffineIsometryEquiv.pointReflection_self c⟩

variable (G : Subgroup CylinderIsometry)
  (hfree : ∀ gamma : CylinderIsometry, gamma ∈ G → gamma ≠ 1 →
    ∀ p : SphereTwo × ℝ,
      (gamma.1 (p.1 : SphereAmbient), gamma.2 p.2) ≠ ((p.1 : SphereAmbient), p.2))
  (hnoTranslation : ∀ gamma : CylinderIsometry, gamma ∈ G → ∀ c : ℝ,
    gamma.2 = AffineIsometryEquiv.vaddConst ℝ c → c = 0)

include hnoTranslation

theorem cylinderFreeGroup_line_eq_one_or_reflection
    (gamma : CylinderIsometry) (hgamma : gamma ∈ G) :
    gamma.2 = 1 ∨ ∃ c : ℝ, gamma.2 = AffineIsometryEquiv.pointReflection ℝ c := by
  rcases cylinderFree_line_translation_or_reflection gamma.2 with ⟨c, hc⟩ | hreflection
  · left
    have hz := hnoTranslation gamma hgamma c hc
    rw [hc, hz]
    apply AffineIsometryEquiv.ext
    intro s
    change s + 0 = s
    exact add_zero s
  · exact Or.inr hreflection

include hfree

theorem cylinderFreeGroup_square_eq_one (gamma : CylinderIsometry) (hgamma : gamma ∈ G) :
    gamma * gamma = 1 := by
  by_contra hne
  have hline := (cylinderFree_line_square_and_fixed gamma.2
    (cylinderFreeGroup_line_eq_one_or_reflection G hnoTranslation gamma hgamma)).1
  obtain ⟨y, hy⟩ := sphereOrthogonal_square_has_fixed_point gamma.1
  apply hfree (gamma * gamma) (G.mul_mem hgamma hgamma) hne (y, 0)
  refine Prod.ext hy ?_
  exact congrArg (fun b : LineIsometry => b 0) hline

theorem cylinderFreeGroup_sphere_eq_antipodal
    (gamma : CylinderIsometry) (hgamma : gamma ∈ G) (hne : gamma ≠ 1) :
    gamma.1 = LinearIsometryEquiv.neg ℝ := by
  have hsquare := cylinderFreeGroup_square_eq_one G hfree hnoTranslation gamma hgamma
  obtain ⟨s, hs⟩ := (cylinderFree_line_square_and_fixed gamma.2
    (cylinderFreeGroup_line_eq_one_or_reflection G hnoTranslation gamma hgamma)).2
  apply cylinderDeck_involution_eq_neg_of_sphere_free gamma.1
  · intro v
    exact congrArg (fun delta : CylinderIsometry => delta.1 v) hsquare
  · intro y hy
    apply hfree gamma hgamma hne (y, s)
    exact Prod.ext hy hs

theorem cylinderFreeGroup_nonidentity_unique
    (gamma delta : CylinderIsometry) (hgamma : gamma ∈ G) (hdelta : delta ∈ G)
    (hgamma_ne : gamma ≠ 1) (hdelta_ne : delta ≠ 1) : gamma = delta := by
  have hg := cylinderFreeGroup_sphere_eq_antipodal G hfree hnoTranslation
    gamma hgamma hgamma_ne
  have hd := cylinderFreeGroup_sphere_eq_antipodal G hfree hnoTranslation
    delta hdelta hdelta_ne
  have hproduct : gamma * delta = 1 := by
    by_contra hne
    obtain ⟨s, hs⟩ := (cylinderFree_line_square_and_fixed (gamma * delta).2
      (cylinderFreeGroup_line_eq_one_or_reflection G hnoTranslation
        (gamma * delta) (G.mul_mem hgamma hdelta))).2
    obtain ⟨y, -⟩ := sphereOrthogonal_square_has_fixed_point (1 : OrthogonalThree)
    apply hfree (gamma * delta) (G.mul_mem hgamma hdelta) hne (y, s)
    refine Prod.ext ?_ hs
    change gamma.1 (delta.1 (y : SphereAmbient)) = (y : SphereAmbient)
    rw [hg, hd]
    simp only [LinearIsometryEquiv.coe_neg, neg_neg]
  have hdSquare := cylinderFreeGroup_square_eq_one G hfree hnoTranslation delta hdelta
  calc
    gamma = gamma * (delta * delta) := by rw [hdSquare, mul_one]
    _ = (gamma * delta) * delta := (mul_assoc gamma delta delta).symm
    _ = delta := by rw [hproduct, one_mul]

theorem cylinderFreeGroup_eq_zpowers_and_two_elements
    (gamma : CylinderIsometry) (hgamma : gamma ∈ G) (hne : gamma ≠ 1) :
    G = Subgroup.zpowers gamma ∧ gamma * gamma = 1 ∧
      ∀ delta : CylinderIsometry, delta ∈ G ↔ delta = 1 ∨ delta = gamma := by
  classical
  have hmembers (delta : CylinderIsometry) : delta ∈ G ↔ delta = 1 ∨ delta = gamma := by
    constructor
    · intro hdelta
      by_cases hd : delta = 1
      · exact Or.inl hd
      · exact Or.inr (cylinderFreeGroup_nonidentity_unique G hfree hnoTranslation
          delta gamma hdelta hgamma hd hne)
    · rintro (rfl | rfl)
      · exact G.one_mem
      · exact hgamma
  refine ⟨?_, cylinderFreeGroup_square_eq_one G hfree hnoTranslation gamma hgamma, hmembers⟩
  apply le_antisymm
  · intro delta hdelta
    rcases (hmembers delta).mp hdelta with h | h
    · rw [h]
      exact Subgroup.one_mem _
    · rw [h]
      exact Subgroup.mem_zpowers gamma
  · exact Subgroup.zpowers_le.mpr hgamma

theorem cylinderFreeGroup_classification :
    G = ⊥ ∨
      G = Subgroup.zpowers
        ((LinearIsometryEquiv.neg ℝ : OrthogonalThree), (1 : LineIsometry)) ∨
      ∃ c : ℝ, G = Subgroup.zpowers
        ((LinearIsometryEquiv.neg ℝ : OrthogonalThree),
          AffineIsometryEquiv.pointReflection ℝ c) := by
  classical
  by_cases hexists : ∃ gamma : CylinderIsometry, gamma ∈ G ∧ gamma ≠ 1
  · obtain ⟨gamma, hgamma, hne⟩ := hexists
    have hcyclic := (cylinderFreeGroup_eq_zpowers_and_two_elements
      G hfree hnoTranslation gamma hgamma hne).1
    have hsphere := cylinderFreeGroup_sphere_eq_antipodal
      G hfree hnoTranslation gamma hgamma hne
    rcases cylinderFreeGroup_line_eq_one_or_reflection G hnoTranslation gamma hgamma with
      hline | ⟨c, hline⟩
    · right
      left
      have hgammaEq : gamma =
          ((LinearIsometryEquiv.neg ℝ : OrthogonalThree), (1 : LineIsometry)) :=
        Prod.ext hsphere hline
      rw [hgammaEq] at hcyclic
      exact hcyclic
    · right
      right
      refine ⟨c, ?_⟩
      have hgammaEq : gamma =
          ((LinearIsometryEquiv.neg ℝ : OrthogonalThree),
            AffineIsometryEquiv.pointReflection ℝ c) := Prod.ext hsphere hline
      rw [hgammaEq] at hcyclic
      exact hcyclic
  · left
    apply (Subgroup.eq_bot_iff_forall G).mpr
    intro gamma hgamma
    by_contra hne
    exact hexists ⟨gamma, hgamma, hne⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CylinderFreeGroupClassification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderDeckClassification.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereAmbient" => EuclideanSpace ℝ (Fin 3)
local notation "SphereTwo" => Metric.sphere (0 : SphereAmbient) 1
private abbrev CylinderI := (𝓡 2).prod (𝓘(ℝ, ℝ))
local notation "OrthogonalThree" => SphereAmbient ≃ₗᵢ[ℝ] SphereAmbient
local notation "LineIsometry" => ℝ ≃ᵃⁱ[ℝ] ℝ
local notation "CylinderIsometry" => OrthogonalThree × LineIsometry
local notation "sphereMetric" => roundMetric (E := SphereAmbient) (n := 2)
local notation "antipodal" => sphereDiffeo (n := 2)
  (LinearIsometryEquiv.neg ℝ : OrthogonalThree)

private local instance ancientDeckClassificationSphereDimension :
    Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp⟩

private theorem ancientDeck_identity_action (p : SphereTwo × ℝ) :
    (sphereDiffeo (n := 2) (1 : CylinderIsometry).1 p.1,
      (1 : CylinderIsometry).2 p.2) = p := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · rfl

section ActualFibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

omit [IsManifold I ∞ M] in
private theorem ancientDeck_proj_eq_iff_exists
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (rho : FundamentalGroup M (default : M) →* CylinderIsometry)
    (hdeck : ∀ (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s))
    (p q : SphereTwo × ℝ) :
    UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
      ∃ gamma : FundamentalGroup M (default : M),
        q = (sphereDiffeo (n := 2) (rho gamma).1 p.1, (rho gamma).2 p.2) := by
  constructor
  · intro h
    obtain ⟨gamma, hgamma⟩ := (UniversalCover.proj_eq_iff_smul (Psi p) (Psi q)).mp h
    refine ⟨gamma, ?_⟩
    exact (Psi.injective ((hdeck gamma p.1 p.2).symm.trans hgamma)).symm
  · rintro ⟨gamma, hgamma⟩
    apply (UniversalCover.proj_eq_iff_smul (Psi p) (Psi q)).mpr
    refine ⟨gamma, ?_⟩
    rw [hgamma]
    exact hdeck gamma p.1 p.2

omit [IsManifold I ∞ M] in
private theorem ancientDeck_proj_eq_iff_two_elements
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover M)
    (rho : FundamentalGroup M (default : M) →* CylinderIsometry)
    (hdeck : ∀ (gamma : FundamentalGroup M (default : M)) (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (sphereDiffeo (n := 2) (rho gamma).1 x, (rho gamma).2 s))
    (gamma₀ : FundamentalGroup M (default : M))
    (helements : ∀ gamma : FundamentalGroup M (default : M), gamma = 1 ∨ gamma = gamma₀)
    (p q : SphereTwo × ℝ) :
    UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
      q = p ∨ q = (sphereDiffeo (n := 2) (rho gamma₀).1 p.1, (rho gamma₀).2 p.2) := by
  rw [ancientDeck_proj_eq_iff_exists Psi rho hdeck p q]
  constructor
  · rintro ⟨gamma, hgamma⟩
    rcases helements gamma with rfl | rfl
    · left
      simpa only [map_one, ancientDeck_identity_action] using hgamma
    · exact Or.inr hgamma
  · rintro (h | h)
    · refine ⟨1, ?_⟩
      simpa only [map_one, ancientDeck_identity_action] using h
    · exact ⟨gamma₀, h⟩

end ActualFibres

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientDeckClassificationBaseTopology : TopologicalSpace F.M := F.topology
local instance ancientDeckClassificationBaseCharted : ChartedSpace H F.M := F.charted
local instance ancientDeckClassificationBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientDeckClassificationBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance ancientDeckClassificationBaseT2 : T2Space F.M := F.t2
local instance ancientDeckClassificationBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientDeckClassificationBaseLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance ancientDeckClassificationBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

theorem ancientKappa_fixed_cylinder_deck_fibres {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (T : ℝ) (hT : 0 < T)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M)
    (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
          (mfderiv CylinderI I Psi (x, s) (v, a))
          (mfderiv CylinderI I Psi (x, s) (w, b)) =
        (2 * (T - t)) * (sphereMetric).inner x v w + a * b) :
    Function.Surjective (fun p : SphereTwo × ℝ => UniversalCover.proj (Psi p)) ∧
      (((∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1) ∧
        ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
      ((∃ gamma₀ : FundamentalGroup F.M (default : F.M),
          gamma₀ ≠ 1 ∧ gamma₀ * gamma₀ = 1 ∧
            ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1 ∨ gamma = gamma₀) ∧
        ((∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, p.2)) ∨
        ∃ c : ℝ, ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, 2 * c - p.2)))) := by
  classical
  let _ : ConnectedSpace F.M := hF.connected
  let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨rho, hinjective, hdeck, hfree, hnoTranslation⟩ :=
    ancientKappa_exists_cylinderDeckRepresentation F hF hdim T hT Psi hproduct
  constructor
  · intro y
    let _ : PathConnectedSpace F.M := PathConnectedSpace.of_locallyPathConnectedSpace
    let y' : UniversalCover F.M :=
      ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : F.M) y)⟩
    refine ⟨Psi.symm y', ?_⟩
    change UniversalCover.proj (Psi (Psi.symm y')) = y
    rw [Psi.apply_symm_apply]
    rfl
  · by_cases htrivial : ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1
    · left
      refine ⟨htrivial, ?_⟩
      intro p q
      rw [ancientDeck_proj_eq_iff_exists Psi rho hdeck p q]
      constructor
      · rintro ⟨gamma, hgamma⟩
        simpa only [htrivial gamma, map_one, ancientDeck_identity_action] using hgamma
      · intro h
        refine ⟨1, ?_⟩
        simpa only [map_one, ancientDeck_identity_action] using h
    · push Not at htrivial
      obtain ⟨gamma₀, hgamma₀⟩ := htrivial
      have hmem : rho gamma₀ ∈ rho.range := MonoidHom.mem_range.mpr ⟨gamma₀, rfl⟩
      have hne : rho gamma₀ ≠ 1 := by
        intro h
        exact hgamma₀ (hinjective (h.trans rho.map_one.symm))
      have htwo := cylinderFreeGroup_eq_zpowers_and_two_elements
        rho.range hfree hnoTranslation (rho gamma₀) hmem hne
      have hsquare : gamma₀ * gamma₀ = 1 := by
        apply hinjective
        rw [map_mul, map_one]
        exact htwo.2.1
      have helements (gamma : FundamentalGroup F.M (default : F.M)) :
          gamma = 1 ∨ gamma = gamma₀ := by
        rcases (htwo.2.2 (rho gamma)).mp (MonoidHom.mem_range.mpr ⟨gamma, rfl⟩) with h | h
        · exact Or.inl (hinjective (h.trans rho.map_one.symm))
        · exact Or.inr (hinjective h)
      have hsphere := cylinderFreeGroup_sphere_eq_antipodal
        rho.range hfree hnoTranslation (rho gamma₀) hmem hne
      have hfibres := ancientDeck_proj_eq_iff_two_elements Psi rho hdeck gamma₀ helements
      right
      refine ⟨⟨gamma₀, hgamma₀, hsquare, helements⟩, ?_⟩
      rcases cylinderFreeGroup_line_eq_one_or_reflection
        rho.range hnoTranslation (rho gamma₀) hmem with hline | ⟨c, hline⟩
      · left
        intro p q
        simpa [hsphere, hline] using hfibres p q
      · right
        refine ⟨c, ?_⟩
        have hreflection (s : ℝ) : AffineIsometryEquiv.pointReflection ℝ c s = 2 * c - s := by
          change (c - s) + c = 2 * c - s
          ring
        intro p q
        simpa only [hsphere, hline, hreflection] using hfibres p q

theorem ancientKappa_null_plane_fixed_cylinder_deck_fibres {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (x₀ : F.M) (v₀ w₀ : TangentSpace I x₀)
    (hplane : 0 <
      (F.S.family.metric t₀).inner x₀ v₀ v₀ *
        (F.S.family.metric t₀).inner x₀ w₀ w₀ -
          ((F.S.family.metric t₀).inner x₀ v₀ w₀) ^ 2)
    (hnull : F.S.base.rm04 t₀ x₀ (vec4 (I := I) v₀ w₀ w₀ v₀) = 0) :
    ∃ T : ℝ, 0 < T ∧ ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮CylinderI, I⟯ UniversalCover F.M,
      (∀ t : ℝ, t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
        (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
        (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
            (mfderiv CylinderI I Psi (x, s) (v, a))
            (mfderiv CylinderI I Psi (x, s) (w, b)) =
          (2 * (T - t)) * (sphereMetric).inner x v w + a * b) ∧
      Function.Surjective (fun p : SphereTwo × ℝ => UniversalCover.proj (Psi p)) ∧
      (((∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1) ∧
        ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔ q = p) ∨
      ((∃ gamma₀ : FundamentalGroup F.M (default : F.M),
          gamma₀ ≠ 1 ∧ gamma₀ * gamma₀ = 1 ∧
            ∀ gamma : FundamentalGroup F.M (default : F.M), gamma = 1 ∨ gamma = gamma₀) ∧
        ((∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, p.2)) ∨
        ∃ c : ℝ, ∀ p q : SphereTwo × ℝ,
          UniversalCover.proj (Psi p) = UniversalCover.proj (Psi q) ↔
            q = p ∨ q = (antipodal p.1, 2 * c - p.2)))) := by
  obtain ⟨T, hT, Psi, hproduct⟩ := ancientKappa_null_plane_fixed_round_cylinder
    F hF hdim t₀ ht₀ x₀ v₀ w₀ hplane hnull
  exact ⟨T, hT, Psi, hproduct,
    ancientKappa_fixed_cylinder_deck_fibres F hF hdim T hT Psi hproduct⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCylinderDeckClassification.lean ======
