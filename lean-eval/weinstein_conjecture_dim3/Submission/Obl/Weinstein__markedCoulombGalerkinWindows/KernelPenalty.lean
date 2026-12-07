-- Adapted from this LOT tree, o070/x0171 at deb4397, KernelPenalty.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedIndex

/-! Adding a radial height on the kernel of the real Hessian lifts its
zero modes while preserving its strictly negative index. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.KernelPenalty

open Function Module
open scoped RealInnerProductSpace

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At the bottom of the radial potential its Hessian is the physical
Gram form of the harmonic projection, in any system of coordinates. -/
theorem height_hessian (P : U →L[ℝ] V) (x : U) (hx : P x = 0) (v w : U) :
    fderiv ℝ (fderiv ℝ (fun y => HarmonicPenalty.height (P y))) x v w = ⟪P v,P w⟫ := by
  have eqn : fderiv ℝ (fun y => HarmonicPenalty.height (P y)) =
      fun y => (innerSL ℝ (HarmonicPenalty.force (P y))).comp P := by
    funext y
    exact ((HarmonicPenalty.height_derivative (P y)).comp y P.hasFDerivAt).fderiv
  let B : V →L[ℝ] U →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ U V ℝ).flip P).comp (innerSL ℝ (E := V))
  have h := B.hasFDerivAt.comp x ((HarmonicPenalty.force_derivative (P x)).comp x P.hasFDerivAt)
  rw [eqn]
  change fderiv ℝ (B ∘ HarmonicPenalty.force ∘ P) x v w = _
  rw [h.fderiv,hx]
  simp [HarmonicPenalty.height,HarmonicPenalty.force,B]

theorem injective_lift (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric) (μ : ℝ) (hμ : μ ≠ 0) :
    Injective (A + μ • A.ker.starProjection.toLinearMap) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have killed : A.ker.orthogonalProjectionOnto (A v) = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    intro k hk
    rw [← hA,show A k = 0 from hk,inner_zero_left]
  have proj := congrArg A.ker.orthogonalProjectionOnto hv
  change A.ker.orthogonalProjectionOnto (A v + μ • (A.ker.orthogonalProjectionOnto v : V)) = _ at proj
  rw [map_add,killed,zero_add,map_smul,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    map_zero] at proj
  have zero := (smul_eq_zero.mp proj).resolve_left hμ
  change A v + μ • (A.ker.orthogonalProjectionOnto v : V) = 0 at hv
  rw [zero,Submodule.coe_zero,smul_zero,add_zero] at hv
  have same := A.ker.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v,hv⟩
  exact (congrArg Subtype.val (same.symm.trans zero) : v = 0)

/-- The reverse signature comparison uses the complementary projection.
It discards the positive penalty without changing the old quadratic form. -/
theorem signature_lift (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric) (μ : ℝ) (hμ : 0 ≤ μ)
    (Q T : QuadraticForm ℝ V) (hq : ∀ v, Q v = ⟪A v,v⟫)
    (ht : ∀ v, T v = Q v + μ * ‖A.ker.orthogonalProjectionOnto v‖^2) :
    sigNeg T = sigNeg Q := by
  let K := A.ker
  let P := K.orthogonalProjectionOnto
  let i : V →ₗ[ℝ] V := LinearMap.id - K.starProjection.toLinearMap
  apply StabilizedIndex.signature_stabilized LinearMap.id i
  · intro v
    rw [LinearMap.id_apply,ht]
    exact le_add_of_nonneg_right (mul_nonneg hμ (sq_nonneg _))
  · intro v
    have killed : A (P v : V) = 0 := (P v).property
    have inner_zero : ⟪A v,(P v : V)⟫ = 0 := by rw [hA,killed,inner_zero_right]
    have pi : P (i v) = 0 := by
      change P (v-(P v : V)) = 0
      rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self]
    rw [ht,show K.orthogonalProjectionOnto (i v) = 0 from pi,norm_zero,zero_pow (by decide),mul_zero,
      add_zero,hq,hq]
    change ⟪A (v-(P v : V)),v-(P v : V)⟫ = _
    rw [map_sub,killed,sub_zero,inner_sub_right,inner_zero,sub_zero]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.KernelPenalty
