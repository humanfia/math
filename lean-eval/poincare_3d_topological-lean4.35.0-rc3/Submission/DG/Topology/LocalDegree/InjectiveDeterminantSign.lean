-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/SphereMapHomotopy.lean, DifferentialGeometry/Topology/LocalDegree/BoundaryHomotopy.lean, DifferentialGeometry/Topology/LocalDegree/LinearDegreePath.lean, DifferentialGeometry/Topology/LocalDegree/LinearDegree.lean, DifferentialGeometry/Topology/LocalDegree/LinearizationHomotopy.lean, DifferentialGeometry/Topology/LocalDegree/EuclideanLinearization.lean, DifferentialGeometry/Topology/LocalDegree/Determinant.lean, DifferentialGeometry/Topology/LocalDegree/InjectiveDeterminantSign.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.SphereMap
import Submission.DG.Topology.LocalDegree.Euclidean
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Path
import Submission.DG.Topology.LocalDegree.OrthogonalDegree
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Group.Int.Units
import Submission.DG.Topology.LocalDegree.LinearSphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/SphereMapHomotopy.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped unitInterval
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


def sphereMapHomotopyOfFamily {f g : E → F} {x : E} {R : ℝ}
    (hf : ContinuousOn f (closedBall x R)) (hg : ContinuousOn g (closedBall x R))
    (hfzero : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0)
    (hgzero : ∀ y ∈ closedBall x R, y ≠ x → g y ≠ 0) (r : Ioc (0 : ℝ) R)
    (H : I × sphere (0 : E) 1 → F) (hH : Continuous H) (hn : ∀ p, H p ≠ 0)
    (h₀ : ∀ v, H (0, v) = f (x + (r : ℝ) • (v : E)))
    (h₁ : ∀ v, H (1, v) = g (x + (r : ℝ) • (v : E))) :
    (sphereMap f x R hf hfzero r).Homotopy (sphereMap g x R hg hgzero r) where
  toFun p := (homeomorphUnitSphereProd F ⟨H p, hn p⟩).1
  continuous_toFun := (homeomorphUnitSphereProd F).continuous.fst.comp (hH.subtype_mk hn)
  map_zero_left v := by
    apply Subtype.ext
    simp only [homeomorphUnitSphereProd_apply_fst_coe, h₀, sphereMap_apply]
  map_one_left v := by
    apply Subtype.ext
    simp only [homeomorphUnitSphereProd_apply_fst_coe, h₁, sphereMap_apply]


@[simp]
theorem sphereMapHomotopyOfFamily_apply {f g : E → F} {x : E} {R : ℝ}
    (hf : ContinuousOn f (closedBall x R)) (hg : ContinuousOn g (closedBall x R))
    (hfzero : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0)
    (hgzero : ∀ y ∈ closedBall x R, y ≠ x → g y ≠ 0) (r : Ioc (0 : ℝ) R)
    (H : I × sphere (0 : E) 1 → F) (hH : Continuous H) (hn : ∀ p, H p ≠ 0)
    (h₀ : ∀ v, H (0, v) = f (x + (r : ℝ) • (v : E)))
    (h₁ : ∀ v, H (1, v) = g (x + (r : ℝ) • (v : E)))
    (t : I) (v : sphere (0 : E) 1) :
    (sphereMapHomotopyOfFamily hf hg hfzero hgzero r H hH hn h₀ h₁ (t, v) : F) =
      ‖H (t, v)‖⁻¹ • H (t, v) :=
  homeomorphUnitSphereProd_apply_fst_coe F _

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/SphereMapHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/BoundaryHomotopy.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped unitInterval
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem boundaryPoint_mem {x : E} {R : ℝ} (hR : 0 < R)
    (v : sphere (0 : E) 1) : x + R • (v : E) ∈ sphere x R := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere v, mul_one]

def sphereMapHomotopyOfBoundary {f g : E → F} {x : E} {R : ℝ}
    (hf : IsolatingRadius f x R) (hg : IsolatingRadius g x R)
    (H : I × E → F) (hH : ContinuousOn H (univ ×ˢ sphere x R))
    (hn : ∀ t y, y ∈ sphere x R → H (t, y) ≠ 0)
    (h₀ : ∀ y ∈ sphere x R, H (0, y) = f y)
    (h₁ : ∀ y ∈ sphere x R, H (1, y) = g y) :
    (sphereMap f x R hf.continuousOn hf.nonzero ⟨R, hf.pos, le_rfl⟩).Homotopy
      (sphereMap g x R hg.continuousOn hg.nonzero ⟨R, hg.pos, le_rfl⟩) :=
  sphereMapHomotopyOfFamily hf.continuousOn hg.continuousOn hf.nonzero hg.nonzero
    ⟨R, hf.pos, le_rfl⟩ (fun p => H (p.1, x + R • (p.2 : E)))
    (hH.comp_continuous
      (continuous_fst.prodMk
        (continuous_const.add (continuous_const.smul (continuous_subtype_val.comp continuous_snd))))
      (fun p => ⟨mem_univ _, boundaryPoint_mem hf.pos p.2⟩))
    (fun p => hn p.1 _ (boundaryPoint_mem hf.pos p.2))
    (fun v => h₀ _ (boundaryPoint_mem hf.pos v))
    (fun v => h₁ _ (boundaryPoint_mem hf.pos v))


@[simp]
theorem sphereMapHomotopyOfBoundary_apply {f g : E → F} {x : E} {R : ℝ}
    (hf : IsolatingRadius f x R) (hg : IsolatingRadius g x R)
    (H : I × E → F) (hH : ContinuousOn H (univ ×ˢ sphere x R))
    (hn : ∀ t y, y ∈ sphere x R → H (t, y) ≠ 0)
    (h₀ : ∀ y ∈ sphere x R, H (0, y) = f y)
    (h₁ : ∀ y ∈ sphere x R, H (1, y) = g y) (t : I) (v : sphere (0 : E) 1) :
    (sphereMapHomotopyOfBoundary hf hg H hH hn h₀ h₁ (t, v) : F) =
      ‖H (t, x + R • (v : E))‖⁻¹ • H (t, x + R • (v : E)) :=
  sphereMapHomotopyOfFamily_apply _ _ _ _ _ _ _ _ _ _ _ _

theorem euclideanLocalDegree_eq_of_boundaryHomotopy {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hf : IsolatingRadius f x R) (hg : IsolatingRadius g x R)
    (H : I × EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (hH : ContinuousOn H (univ ×ˢ sphere x R))
    (hn : ∀ t y, y ∈ sphere x R → H (t, y) ≠ 0)
    (h₀ : ∀ y ∈ sphere x R, H (0, y) = f y)
    (h₁ : ∀ y ∈ sphere x R, H (1, y) = g y) :
    euclideanLocalDegree f x ⟨R, hf⟩ = euclideanLocalDegree g x ⟨R, hg⟩ := by
  erw [euclideanLocalDegree_eq_sphereDegree _ hf ⟨R, hf.pos, le_rfl⟩,
    euclideanLocalDegree_eq_sphereDegree _ hg ⟨R, hg.pos, le_rfl⟩]
  exact euclideanSphereDegree_eq_of_homotopy (sphereMapHomotopyOfBoundary hf hg H hH hn h₀ h₁)

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/BoundaryHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/LinearDegreePath.lean ======
section


set_option autoImplicit false
noncomputable section
open InnerProductSpace Module
namespace DifferentialGeometry.LocalDegree
variable {n : ℕ}

private theorem gs_diag (f : Fin n → EuclideanSpace ℝ (Fin n))
    (hf : LinearIndependent ℝ f) (i : Fin n) :
    0 < inner ℝ (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) f i) (f i) := by
  have hn : 0 < ‖gramSchmidt ℝ f i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hf)
  have hnorm : gramSchmidtNormed ℝ f i ≠ 0 := by
    intro h
    have := gramSchmidtNormed_unit_length i hf
    rw [h, norm_zero] at this
    norm_num at this
  have hi : inner ℝ (gramSchmidt ℝ f i) (f i) = ‖gramSchmidt ℝ f i‖ ^ 2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ f i]
    rw [inner_add_right, inner_sum]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, add_eq_left]
    apply Finset.sum_eq_zero
    intro j hj
    rw [gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne', mul_zero]
  rw [gramSchmidtOrthonormalBasis_apply _ hnorm, gramSchmidtNormed,
    real_inner_smul_left, hi]
  exact mul_pos (inv_pos.mpr hn) (sq_pos_of_pos hn)

private def reductionBasis
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp)
    (fun i => A (EuclideanSpace.basisFun (Fin n) ℝ i))


def orthogonalReduction
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).equiv (reductionBasis A) (Equiv.refl _)

private theorem ortho_repr
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr ((orthogonalReduction A).symm x) i =
      (reductionBasis A).repr x i := by
  simp [orthogonalReduction, OrthonormalBasis.equiv]

def orthogonalReductionPath
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Path A.toContinuousLinearMap
      (orthogonalReduction A).toContinuousLinearEquiv.toContinuousLinearMap where
  toFun t := (1 - (t : ℝ)) • A.toContinuousLinearMap +
    (t : ℝ) • (orthogonalReduction A).toContinuousLinearEquiv.toContinuousLinearMap
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by
    apply ContinuousLinearMap.ext
    intro x
    change (1 - (1 : ℝ)) • A x + (1 : ℝ) • orthogonalReduction A x = _
    simp


theorem orthogonalReductionPath_apply
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalReductionPath A t x =
      (1 - (t : ℝ)) • A x + (t : ℝ) • orthogonalReduction A x := rfl

private def triangularPart
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :=
  (orthogonalReduction A).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (orthogonalReductionPath A t)

private theorem triangularPart_matrix
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (triangularPart A t).toLinearMap i j =
      (1 - (t : ℝ)) * (reductionBasis A).repr (A (EuclideanSpace.basisFun (Fin n) ℝ j)) i +
        (t : ℝ) * (if i = j then 1 else 0) := by
  classical
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr
    ((orthogonalReduction A).symm (orthogonalReductionPath A t
      (EuclideanSpace.basisFun (Fin n) ℝ j))) i = _
  rw [ortho_repr, orthogonalReductionPath_apply,
    show orthogonalReduction A (EuclideanSpace.basisFun (Fin n) ℝ j) = reductionBasis A j from
      (EuclideanSpace.basisFun (Fin n) ℝ).equiv_apply_basis (reductionBasis A) (Equiv.refl _) j]
  simp [OrthonormalBasis.repr_self, PiLp.single_apply]

private theorem triangularPart_pos
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    0 < LinearMap.det (triangularPart A t).toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have htri : (LinearMap.toMatrix b b (triangularPart A t).toLinearMap).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [triangularPart_matrix]
    have hz := gramSchmidtOrthonormalBasis_inv_triangular' (𝕜 := ℝ) (by simp)
      (fun k => A (EuclideanSpace.basisFun (Fin n) ℝ k)) hij
    change (1 - (t : ℝ)) * (reductionBasis A).repr
      (A (EuclideanSpace.basisFun (Fin n) ℝ j)) i + _ = 0
    rw [show (reductionBasis A).repr (A (EuclideanSpace.basisFun (Fin n) ℝ j)) i = 0 from hz]
    simp [ne_of_gt hij]
  rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_pos
  intro i _
  rw [triangularPart_matrix, ite_eq_left rfl, mul_one]
  have hli : LinearIndependent ℝ
      (fun k => A (EuclideanSpace.basisFun (Fin n) ℝ k)) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A.toLinearEquiv).linearIndependent
  have hd := gs_diag _ hli i
  change 0 < inner ℝ (reductionBasis A i) (A (EuclideanSpace.basisFun (Fin n) ℝ i)) at hd
  rw [OrthonormalBasis.repr_apply_apply]
  have hnonneg := mul_nonneg (sub_nonneg.mpr t.property.2) hd.le
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hd
  · exact add_pos_of_nonneg_of_pos hnonneg (lt_of_le_of_ne t.property.1 (Ne.symm ht))

private theorem reductionPath_det_factor
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    LinearMap.det (orthogonalReductionPath A t).toLinearMap =
      LinearMap.det (orthogonalReduction A).toLinearMap *
        LinearMap.det (triangularPart A t).toLinearMap := by
  rw [← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact ((orthogonalReduction A).apply_symm_apply _).symm


theorem orthogonalReductionPath_det_ne_zero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    LinearMap.det (orthogonalReductionPath A t).toLinearMap ≠ 0 := by
  rw [reductionPath_det_factor]
  exact mul_ne_zero ((orthogonalReduction A).toLinearEquiv.isUnit_det'.ne_zero)
    (triangularPart_pos A t).ne'


theorem orthogonalReductionPath_det_sign
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    SignType.sign (LinearMap.det (orthogonalReductionPath A t).toLinearMap) =
      SignType.sign (LinearMap.det A.toLinearMap) := by
  have h (s : unitInterval) :
      SignType.sign (LinearMap.det (orthogonalReductionPath A s).toLinearMap) =
        SignType.sign (LinearMap.det (orthogonalReduction A).toLinearMap) := by
    rw [reductionPath_det_factor, sign_mul, sign_pos (triangularPart_pos A s), mul_one]
  exact (h t).trans (by simpa using (h 0).symm)


theorem orthogonalReduction_det_sign
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    SignType.sign (LinearMap.det (orthogonalReduction A).toLinearMap) =
      SignType.sign (LinearMap.det A.toLinearMap) := by
  have hQ : (orthogonalReductionPath A 1).toLinearMap =
      (orthogonalReduction A).toLinearMap := by
    apply LinearMap.ext
    intro x
    simp
  simpa only [hQ] using orthogonalReductionPath_det_sign A 1


def orthogonalReductionPathEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (orthogonalReductionPath A t).toContinuousLinearEquivOfDetNeZero
    (orthogonalReductionPath_det_ne_zero A t)


@[simp]
theorem orthogonalReductionPathEquiv_apply
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalReductionPathEquiv A t x = orthogonalReductionPath A t x := rfl


theorem orthogonalReductionPath_bijective
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval) :
    Function.Bijective (orthogonalReductionPath A t) :=
  (orthogonalReductionPathEquiv A t).bijective


theorem orthogonalReductionPath_nonzero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (t : unitInterval)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    orthogonalReductionPath A t x ≠ 0 :=
  mt (orthogonalReductionPathEquiv A t).map_eq_zero_iff.mp hx

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/LinearDegreePath.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/LinearDegree.lean ======
section


set_option autoImplicit false
open Metric
noncomputable section
namespace DifferentialGeometry.LocalDegree

variable {n : ℕ}

private theorem reduction_sphere_nonzero
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthogonalReductionPath A t v ≠ 0 := by
  apply orthogonalReductionPath_nonzero
  intro hv
  have hn := norm_eq_of_mem_sphere v
  rw [hv, norm_zero] at hn
  exact zero_ne_one hn

def linearSphereOrthogonalHomotopy
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (linearSphereMap A).Homotopy
      (linearSphereMap (orthogonalReduction A).toContinuousLinearEquiv) where
  toFun p := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))
    ⟨orthogonalReductionPath A p.1 p.2, reduction_sphere_nonzero A p.1 p.2⟩).1
  continuous_toFun := by
    have hc : Continuous (fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        orthogonalReductionPath A p.1 p.2) :=
      ((orthogonalReductionPath A).continuous.comp continuous_fst).clm_apply
        (continuous_subtype_val.comp continuous_snd)
    exact (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).continuous.fst.comp
      (hc.subtype_mk (fun p => reduction_sphere_nonzero A p.1 p.2))
  map_zero_left v := by
    apply Subtype.ext
    simp [homeomorphUnitSphereProd_apply_fst_coe]
  map_one_left v := by
    apply Subtype.ext
    simp [homeomorphUnitSphereProd_apply_fst_coe]


theorem linearSphereOrthogonalHomotopy_apply
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : unitInterval) (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (linearSphereOrthogonalHomotopy A (t, v) : EuclideanSpace ℝ (Fin n)) =
      ‖orthogonalReductionPath A t v‖⁻¹ • orthogonalReductionPath A t v :=
  homeomorphUnitSphereProd_apply_fst_coe _ _

theorem euclideanSphereDegree_linearEquiv {d : ℕ}
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSphereDegree (linearSphereMap A) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) := by
  rw [euclideanSphereDegree_eq_of_homotopy (linearSphereOrthogonalHomotopy A),
    euclideanSphereDegree_linearIsometryEquiv, orthogonalReduction_det_sign]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/LinearDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/LinearizationHomotopy.lean ======
section


set_option autoImplicit false

open Filter Metric Set
open scoped Topology unitInterval

noncomputable section

namespace DifferentialGeometry.LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_uniform_linearization_error {f : E → F} {x : E}
    (A : E ≃L[ℝ] F) (hz : f x = 0) (hd : HasFDerivAt f A.toContinuousLinearMap x) :
    ∃ R > 0, ∀ v : E, ‖v‖ ≤ R → ‖f (x + v) - A v‖ ≤ ‖A v‖ / 2 := by
  let C : ℝ := ‖A.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound
    (show 0 < (2 * C)⁻¹ by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε / 2, by positivity, ?_⟩
  intro v hv
  have herr : ‖f (x + v) - A v‖ ≤ (2 * C)⁻¹ * ‖v‖ := by
    have hvball : v ∈ ball (0 : E) ε := by
      rw [mem_ball, dist_zero_right]
      linarith
    simpa [hz] using hball hvball
  have hbound : ‖v‖ ≤ C * ‖A v‖ := by
    have hi := A.symm.toContinuousLinearMap.le_opNorm (A v)
    simp only [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply] at hi
    dsimp [C]
    nlinarith [norm_nonneg (A v)]
  calc
    ‖f (x + v) - A v‖ ≤ (2 * C)⁻¹ * ‖v‖ := herr
    _ ≤ (2 * C)⁻¹ * (C * ‖A v‖) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ‖A v‖ / 2 := by field_simp

private theorem linearization_ne_zero {f : E → F} {x v : E}
    (A : E ≃L[ℝ] F) (hv : v ≠ 0)
    (herr : ‖f (x + v) - A v‖ ≤ ‖A v‖ / 2) (t : I) :
    (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0 := by
  have hAv : 0 < ‖A v‖ := norm_pos_iff.mpr (by simpa using A.injective.ne hv)
  have hscale : ‖(1 - (t : ℝ)) • (f (x + v) - A v)‖ ≤ ‖A v‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    calc
      (1 - (t : ℝ)) * ‖f (x + v) - A v‖ ≤ ‖f (x + v) - A v‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.property.1])
      _ ≤ ‖A v‖ / 2 := herr
  intro heq
  have hid : (1 - (t : ℝ)) • (f (x + v) - A v) = -A v := by
    calc
      (1 - (t : ℝ)) • (f (x + v) - A v) =
          ((1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v) - A v := by module
      _ = -A v := by rw [heq, zero_sub]
  rw [hid, norm_neg] at hscale
  linarith

theorem exists_pos_linearization_nonzero {f : E → F} {x : E}
    (A : E ≃L[ℝ] F) (hz : f x = 0) (hd : HasFDerivAt f A.toContinuousLinearMap x) :
    ∃ R > 0, ∀ v : E, ‖v‖ ≤ R → v ≠ 0 → ∀ t : I,
      (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0 := by
  obtain ⟨R, hR, herr⟩ := exists_uniform_linearization_error A hz hd
  exact ⟨R, hR, fun v hv hv0 t ↦ linearization_ne_zero A hv0 (herr v hv) t⟩

private theorem nonzero_of_linearization {f : E → F} {x : E} {R : ℝ}
    {A : E ≃L[ℝ] F}
    (hn : ∀ v : E, ‖v‖ ≤ R → v ≠ 0 → ∀ t : I,
      (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0) :
    ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0 := by
  intro y hy hyx
  have hv : ‖y - x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hy
  simpa using hn (y - x) hv (sub_ne_zero.mpr hyx) 0

private theorem norm_sphere_smul {R : ℝ} (r : Ioc (0 : ℝ) R)
    (v : sphere (0 : E) 1) : ‖(r : ℝ) • (v : E)‖ = (r : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg r.property.1.le, norm_eq_of_mem_sphere v, mul_one]

private theorem sphere_linearization_nonzero {f : E → F} {x : E} {R : ℝ}
    {A : E ≃L[ℝ] F}
    (hn : ∀ v : E, ‖v‖ ≤ R → v ≠ 0 → ∀ t : I,
      (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0)
    (r : Ioc (0 : ℝ) R) (t : I) (v : sphere (0 : E) 1) :
    (1 - (t : ℝ)) • f (x + (r : ℝ) • (v : E)) +
      (t : ℝ) • A ((r : ℝ) • (v : E)) ≠ 0 := by
  apply hn
  · rw [norm_sphere_smul]
    exact r.property.2
  · apply norm_pos_iff.mp
    rw [norm_sphere_smul]
    exact r.property.1

private def normalizedLinearizationHomotopy {f : E → F} {x : E} {R : ℝ}
    (A : E ≃L[ℝ] F) (hf : ContinuousOn f (closedBall x R))
    (hn : ∀ v : E, ‖v‖ ≤ R → v ≠ 0 → ∀ t : I,
      (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0)
    (r : Ioc (0 : ℝ) R) :
    (sphereMap f x R hf (nonzero_of_linearization hn) r).Homotopy
      (sphereMap A 0 R A.continuous.continuousOn
        (fun _ _ hy ↦ mt A.map_eq_zero_iff.mp hy) r) where
  toFun p := (homeomorphUnitSphereProd F
    ⟨(1 - (p.1 : ℝ)) • f (x + (r : ℝ) • (p.2 : E)) +
      (p.1 : ℝ) • A ((r : ℝ) • (p.2 : E)), sphere_linearization_nonzero hn r p.1 p.2⟩).1
  continuous_toFun := by
    have hq : Continuous (fun p : I × sphere (0 : E) 1 ↦ (r : ℝ) • (p.2 : E)) :=
      continuous_const.smul (continuous_subtype_val.comp continuous_snd)
    have harg : Continuous (fun p : I × sphere (0 : E) 1 ↦
        x + (r : ℝ) • (p.2 : E)) := continuous_const.add hq
    have hfp := hf.comp_continuous harg (fun p ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_sphere_smul]
      exact r.property.2)
    have ht : Continuous (fun p : I × sphere (0 : E) 1 ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hcont : Continuous (fun p : I × sphere (0 : E) 1 ↦
        (1 - (p.1 : ℝ)) • f (x + (r : ℝ) • (p.2 : E)) +
          (p.1 : ℝ) • A ((r : ℝ) • (p.2 : E))) :=
      ((continuous_const.sub ht).smul hfp).add (ht.smul (A.continuous.comp hq))
    exact (homeomorphUnitSphereProd F).continuous.fst.comp
      (hcont.subtype_mk (fun p ↦ sphere_linearization_nonzero hn r p.1 p.2))
  map_zero_left v := by
    apply Subtype.ext
    simp [homeomorphUnitSphereProd_apply_fst_coe]
  map_one_left v := by
    apply Subtype.ext
    simp [homeomorphUnitSphereProd_apply_fst_coe]

theorem exists_sphereMap_linearization_homotopy {f : E → F} {x : E} {s : Set E}
    (A : E ≃L[ℝ] F) (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s)
    (hz : f x = 0) (hd : HasFDerivAt f A.toContinuousLinearMap x) :
    ∃ R > 0, ∃ hc : ContinuousOn f (closedBall x R),
      ∃ hzero : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0,
        ∀ r : Ioc (0 : ℝ) R,
          ∃ H : (sphereMap f x R hc hzero r).Homotopy
            (sphereMap A 0 R A.continuous.continuousOn
              (fun _ _ hy ↦ mt A.map_eq_zero_iff.mp hy) r),
            ∀ t : I, ∀ v : sphere (0 : E) 1,
              (H (t, v) : F) =
                ‖(1 - (t : ℝ)) • f (x + (r : ℝ) • (v : E)) +
                  (t : ℝ) • A ((r : ℝ) • (v : E))‖⁻¹ •
                ((1 - (t : ℝ)) • f (x + (r : ℝ) • (v : E)) +
                  (t : ℝ) • A ((r : ℝ) • (v : E))) := by
  obtain ⟨R₀, hR₀, hn₀⟩ := exists_pos_linearization_nonzero A hz hd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let R := min R₀ (ε / 2)
  have hR : 0 < R := lt_min hR₀ (by positivity)
  have hc : ContinuousOn f (closedBall x R) := hf.mono (fun y hy ↦
    hball (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hy))
  have hn : ∀ v : E, ‖v‖ ≤ R → v ≠ 0 → ∀ t : I,
      (1 - (t : ℝ)) • f (x + v) + (t : ℝ) • A v ≠ 0 :=
    fun v hv ↦ hn₀ v (hv.trans (min_le_left _ _))
  refine ⟨R, hR, hc, nonzero_of_linearization hn, fun r ↦
    ⟨normalizedLinearizationHomotopy A hc hn r, fun t v ↦ ?_⟩⟩
  exact homeomorphUnitSphereProd_apply_fst_coe F _

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/LinearizationHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/EuclideanLinearization.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped Topology
noncomputable section
namespace DifferentialGeometry.LocalDegree

theorem isolatedZero_of_hasFDerivAt_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {s : Set E}
    (A : E ≃L[ℝ] F) (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s)
    (hz : f x = 0) (hd : HasFDerivAt f A.toContinuousLinearMap x) : isolatedZero f x := by
  obtain ⟨R, hR, hc, hn, _⟩ := exists_sphereMap_linearization_homotopy A hs hf hz hd
  refine ⟨R, hR, hc, fun y hy => ⟨?_, ?_⟩⟩
  · intro hfy
    by_contra hne
    exact hn y hy hne hfy
  · intro hyx
    exact hyx ▸ hz

variable {d : ℕ}
  {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
  {x : EuclideanSpace ℝ (Fin (d + 1))} {s : Set (EuclideanSpace ℝ (Fin (d + 1)))}

theorem euclideanLocalDegree_eq_linear_of_hasFDerivAt
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hz : f x = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap x) (h : isolatedZero f x) :
    euclideanLocalDegree f x h = euclideanSphereDegree (linearSphereMap A) := by
  obtain ⟨R, hR, hc, hn, hH⟩ := exists_sphereMap_linearization_homotopy A hs hf hz hd
  have hi : IsolatingRadius f x R := ⟨hR, hc, fun y hy => ⟨fun hfy => by
    by_contra hne
    exact hn y hy hne hfy, fun hyx => hyx ▸ hz⟩⟩
  rw [euclideanLocalDegree_eq_sphereDegree h hi ⟨R, hR, le_rfl⟩]
  obtain ⟨H, _⟩ := hH ⟨R, hR, le_rfl⟩
  exact (euclideanSphereDegree_eq_of_homotopy H).trans
    (congrArg euclideanSphereDegree (sphereMap_linear_eq A R ⟨R, hR, le_rfl⟩))


theorem euclideanLocalDegree_isUnit_of_hasFDerivAt
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hz : f x = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap x) (h : isolatedZero f x) :
    IsUnit (euclideanLocalDegree f x h) := by
  rw [euclideanLocalDegree_eq_linear_of_hasFDerivAt A hs hf hz hd h]
  exact euclideanSphereDegree_isUnit (linearSphereHomeomorph A).toHomotopyEquiv


theorem euclideanLocalDegree_eq_one_or_neg_one_of_hasFDerivAt
    (A : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hz : f x = 0)
    (hd : HasFDerivAt f A.toContinuousLinearMap x) (h : isolatedZero f x) :
    euclideanLocalDegree f x h = 1 ∨ euclideanLocalDegree f x h = -1 :=
  Int.isUnit_iff.mp (euclideanLocalDegree_isUnit_of_hasFDerivAt A hs hf hz hd h)

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/EuclideanLinearization.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/Determinant.lean ======
section


set_option autoImplicit false
open Metric Set
open scoped Topology
noncomputable section
namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}
  {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
  {x : EuclideanSpace ℝ (Fin (d + 1))}

theorem isolatedZero_of_det_fderiv_ne_zero
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s) (hz : f x = 0)
    (hd : DifferentiableAt ℝ f x) (hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    isolatedZero f x := by
  let A := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  exact isolatedZero_of_hasFDerivAt_equiv A hs hc hz hd.hasFDerivAt

theorem euclideanLocalDegree_eq_sign_det_fderiv
    (h : isolatedZero f x) (hd : DifferentiableAt ℝ f x)
    (hdet : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    euclideanLocalDegree f x h = (SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : ℤ) := by
  let A := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet
  have hR := h.choose_spec
  rw [euclideanLocalDegree_eq_linear_of_hasFDerivAt A
    (closedBall_mem_nhds _ hR.pos) hR.continuousOn hR.zero hd.hasFDerivAt h,
    euclideanSphereDegree_linearEquiv]
  rfl

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/Determinant.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/InjectiveDeterminantSign.lean ======
section


open Metric Set Filter
open scoped Topology unitInterval

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

theorem isolatingRadius_sub_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hf : ContinuousOn f U) (hinj : InjOn f U)
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (hR : 0 < R) (hxU : closedBall x R ⊆ U) :
    IsolatingRadius (fun y => f y - f x) x R where
  pos := hR
  continuousOn := (hf.mono hxU).sub continuousOn_const
  zero_iff y hy := by
    rw [sub_eq_zero]
    exact ⟨fun h => hinj (hxU hy) (hxU (mem_closedBall_self hR.le)) h, fun h => h ▸ rfl⟩

theorem isolatedZero_sub_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ U) :
    isolatedZero (fun y => f y - f x) x := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  exact ⟨R, isolatingRadius_sub_of_injOn hf hinj hR hRU⟩

theorem euclideanLocalDegree_sub_eq_of_mem_ball
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hf : ContinuousOn f U) (hinj : InjOn f U)
    {x x' : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (hR : 0 < R)
    (hxU : closedBall x (2 * R) ⊆ U) (hx' : x' ∈ ball x R)
    (h : isolatedZero (fun y => f y - f x) x) (h' : isolatedZero (fun y => f y - f x') x') :
    euclideanLocalDegree (fun y => f y - f x) x h =
      euclideanLocalDegree (fun y => f y - f x') x' h' := by
  set v := x' - x with hvdef
  have hvR : ‖v‖ < R := by rw [hvdef, ← dist_eq_norm]; exact mem_ball.mp hx'
  have hsub : closedBall x R ⊆ closedBall x (2 * R) :=
    closedBall_subset_closedBall (by linarith)
  have hball' : closedBall x' R ⊆ closedBall x (2 * R) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have := dist_triangle y x' x
    rw [dist_comm x' x] at this
    have hx'x : dist x x' < R := by rw [dist_comm]; exact mem_ball.mp hx'
    linarith
  have hshift : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y ∈ closedBall x R,
      y + t • v ∈ closedBall x (2 * R) := by
    intro t ht0 ht1 y hy
    rw [mem_closedBall] at hy ⊢
    have htv : ‖t • v‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg v]
    calc dist (y + t • v) x ≤ dist (y + t • v) y + dist y x := dist_triangle _ _ _
      _ = ‖t • v‖ + dist y x := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ 2 * R := by linarith
  have hfx := isolatingRadius_sub_of_injOn hf hinj hR (hsub.trans hxU)
  have hfx' := isolatingRadius_sub_of_injOn hf hinj hR (hball'.trans hxU)
  let g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun y => f (y + v) - f x'
  have hg : IsolatingRadius g x R := by
    refine ⟨hR, ?_, ?_⟩
    · refine ((hf.comp (continuous_id.add continuous_const).continuousOn ?_)).sub
        continuousOn_const
      intro y hy
      have := hshift 1 zero_le_one le_rfl y hy
      rw [one_smul] at this
      exact hxU this
    · intro y hy
      have hy1 := hshift 1 zero_le_one le_rfl y hy
      rw [one_smul] at hy1
      have hx'1 : x' ∈ closedBall x (2 * R) := by
        have := hshift 1 zero_le_one le_rfl x (mem_closedBall_self hR.le)
        rwa [one_smul, hvdef, add_sub_cancel] at this
      change f (y + v) - f x' = 0 ↔ y = x
      rw [sub_eq_zero]
      constructor
      · intro hyx
        have := hinj (hxU hy1) (hxU hx'1) hyx
        rw [hvdef] at this
        have h2 : y = x' - (x' - x) := eq_sub_of_add_eq this
        rw [h2, sub_sub_cancel]
      · intro hyx
        rw [hyx, hvdef, add_sub_cancel]
  have hstep1 : euclideanLocalDegree (fun y => f y - f x) x ⟨R, hfx⟩ =
      euclideanLocalDegree g x ⟨R, hg⟩ := by
    apply euclideanLocalDegree_eq_of_boundaryHomotopy hfx hg
      (fun p => f (p.2 + (p.1 : ℝ) • v) - f (x + (p.1 : ℝ) • v))
    · refine ContinuousOn.sub ?_ ?_
      · refine hf.comp (continuous_snd.add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).continuousOn ?_
        rintro ⟨t, y⟩ ⟨-, hy⟩
        exact hxU (hshift t t.2.1 t.2.2 y (sphere_subset_closedBall hy))
      · refine hf.comp (continuous_const.add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).continuousOn ?_
        rintro ⟨t, y⟩ -
        exact hxU (hshift t t.2.1 t.2.2 x (mem_closedBall_self hR.le))
    · intro t y hy hzero
      rw [sub_eq_zero] at hzero
      have hyx := hinj (hxU (hshift t t.2.1 t.2.2 y (sphere_subset_closedBall hy)))
        (hxU (hshift t t.2.1 t.2.2 x (mem_closedBall_self hR.le))) hzero
      have hyx' : y = x := add_right_cancel hyx
      rw [hyx', mem_sphere, dist_self] at hy
      exact hR.ne' hy.symm
    · intro y _
      simp
    · intro y _
      change f (y + (1 : ℝ) • v) - f (x + (1 : ℝ) • v) = f (y + v) - f x'
      rw [one_smul, hvdef, add_sub_cancel]
  have hstep2 : euclideanLocalDegree g x ⟨R, hg⟩ =
      euclideanLocalDegree (fun y => f y - f x') x' ⟨R, hfx'⟩ := by
    rw [euclideanLocalDegree_eq_sphereDegree ⟨R, hg⟩ hg ⟨R, hR, le_rfl⟩,
      euclideanLocalDegree_eq_sphereDegree ⟨R, hfx'⟩ hfx' ⟨R, hR, le_rfl⟩]
    congr 1
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    simp only [sphereMap_apply]
    have hpt : x + R • (w : EuclideanSpace ℝ (Fin (d + 1))) + v =
        x' + R • (w : EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [hvdef]
      abel
    change ‖f (x + R • (w : EuclideanSpace ℝ (Fin (d + 1))) + v) - f x'‖⁻¹ •
        (f (x + R • (w : EuclideanSpace ℝ (Fin (d + 1))) + v) - f x') = _
    rw [hpt]
  exact hstep1.trans hstep2

theorem sign_det_fderiv_eq_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) {x y : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ U) (hy : y ∈ U) (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y)
    (hx0 : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0)
    (hy0 : LinearMap.det (fderiv ℝ f y).toLinearMap ≠ 0) :
    SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) =
      SignType.sign (LinearMap.det (fderiv ℝ f y).toLinearMap) := by
  let D : U → ℤ := fun z =>
    euclideanLocalDegree (fun w => f w - f z) z (isolatedZero_sub_of_injOn hU hf hinj z.2)
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds z.2)
    have hR2 : 0 < R / 2 := half_pos hR
    have hsub : closedBall (z : EuclideanSpace ℝ (Fin (d + 1))) (2 * (R / 2)) ⊆ U := by
      rw [mul_div_cancel₀ R two_ne_zero]
      exact hRU
    have hball : ∀ᶠ w : U in 𝓝 z, (w : EuclideanSpace ℝ (Fin (d + 1))) ∈
        ball (z : EuclideanSpace ℝ (Fin (d + 1))) (R / 2) :=
      (continuous_subtype_val.tendsto z).eventually (ball_mem_nhds _ hR2)
    filter_upwards [hball] with w hw
    exact (euclideanLocalDegree_sub_eq_of_mem_ball hf hinj hR2 hsub hw _ _).symm
  have hpre : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  have hxy : D ⟨x, hx⟩ = D ⟨y, hy⟩ := hD.apply_eq_of_preconnectedSpace _ _
  have hsign : ∀ z (hz : z ∈ U), DifferentiableAt ℝ f z →
      LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0 →
      D ⟨z, hz⟩ = (SignType.sign (LinearMap.det (fderiv ℝ f z).toLinearMap) : ℤ) := by
    intro z hz hdz hz0
    have hfd : fderiv ℝ (fun w => f w - f z) z = fderiv ℝ f z := fderiv_sub_const _
    change euclideanLocalDegree (fun w => f w - f z) z _ = _
    rw [euclideanLocalDegree_eq_sign_det_fderiv _ (hdz.sub_const _) (by rwa [hfd]), hfd]
  have hcast : ((SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) : SignType) : ℤ) =
      ((SignType.sign (LinearMap.det (fderiv ℝ f y).toLinearMap) : SignType) : ℤ) := by
    rw [← hsign x hx hdx hx0, ← hsign y hy hdy hy0, hxy]
  generalize SignType.sign (LinearMap.det (fderiv ℝ f x).toLinearMap) = s at hcast
  generalize SignType.sign (LinearMap.det (fderiv ℝ f y).toLinearMap) = t at hcast
  cases s <;> cases t <;> first | rfl | (norm_num at hcast)

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/InjectiveDeterminantSign.lean ======
