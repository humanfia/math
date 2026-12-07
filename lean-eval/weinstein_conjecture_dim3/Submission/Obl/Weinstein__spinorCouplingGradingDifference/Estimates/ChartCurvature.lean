-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/ChartCurvature.lean.
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Background

/-! # Contact frame calculations in a Reeb box -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebFlow Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

variable [FiniteDimensional ℝ E] [T2Space M]

-- The bracket calculation is adapted from x0008's ChartPrimitives.lean on o004.
set_option backward.isDefEq.respectTransparency false in
/-- In smooth coordinates the intrinsic exterior derivative is the antisymmetric
part of the coordinate derivative. -/
theorem chartForm_curvature {e : BoxSpace → M} {s : Set BoxSpace} (hs : IsOpen s)
    (he : ∀ p ∈ s, ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e p)
    (hinv : ∀ p ∈ s, (mfderiv 𝓘(ℝ,BoxSpace) I e p).IsInvertible)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) (hPsm : ∀ p ∈ s, ContDiffAt ℝ ∞ (chartForm I e P) p) {p : BoxSpace} (hp : p ∈ s) (v w : BoxSpace) :
    curv (chartForm I e P) p v w = F (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p v) (mfderiv 𝓘(ℝ,BoxSpace) I e p w) := by
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  let A := chartForm I e P
  let U (X : SmoothVectorField I (M := M)) : BoxSpace → BoxSpace := VectorField.mpullback 𝓘(ℝ,BoxSpace) I e X
  have hP := (hPsm p hp).differentiableAt (by simp)
  have hU (X : SmoothVectorField I (M := M)) : DifferentiableAt ℝ (U X) p := by
    have h := ((X.contMDiff (e p)).mdifferentiableAt (by simp)).mpullback_vectorField
      (he p hp) (hinv p hp) (by simp)
    exact (((contMDiff_snd_tangentBundle_modelSpace BoxSpace 𝓘(ℝ,BoxSpace) (n := ∞)).contMDiffAt.mdifferentiableAt
      (by simp)).comp p h).differentiableAt
  have happ (X : SmoothVectorField I (M := M)) (u : BoxSpace) :
      mfderiv I 𝓘(ℝ,ℝ) (fun y ↦ P y (X y)) (e p) (D u) =
        A p (fderiv ℝ (U X) p u) + fderiv ℝ A p u (U X p) := by
    let f (y : M) := P y (X y)
    have hch := mfderiv_comp p ((contMDiff_oneForm_apply P X (e p)).mdifferentiableAt (by simp))
      ((he p hp).mdifferentiableAt (by simp))
    have hder : mfderiv I 𝓘(ℝ,ℝ) f (e p) (D u) = fderiv ℝ (f ∘ e) p u := by
      have h := DFunLike.congr_fun hch u
      rw [mfderiv_eq_fderiv] at h
      exact h.symm
    have heq : f ∘ e =ᶠ[𝓝 p] fun y ↦ A y (U X y) := by
      filter_upwards [hs.mem_nhds hp] with y hy
      exact congrArg (P (e y)) ((hinv y hy).self_apply_inverse (X (e y))).symm
    rw [hder, heq.fderiv_eq]
    exact DFunLike.congr_fun (hP.hasFDerivAt.clm_apply (hU X).hasFDerivAt).fderiv u
  obtain ⟨X, hX⟩ := exists_smoothVectorField_apply_eq (D v)
  obtain ⟨Y, hY⟩ := exists_smoothVectorField_apply_eq (D w)
  have hX' : U X p = v := by
    change D.inverse (X (e p)) = v
    rw [hX]
    exact (hinv p hp).inverse_apply_self v
  have hY' : U Y p = w := by
    change D.inverse (Y (e p)) = w
    rw [hY]
    exact (hinv p hp).inverse_apply_self w
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hbr := VectorField.mpullback_mlieBracket
    ((X.contMDiff (e p)).mdifferentiableAt (by simp)) ((Y.contMDiff (e p)).mdifferentiableAt (by simp))
    (he p hp) (by simp)
  have hcoord : VectorField.mlieBracket 𝓘(ℝ,BoxSpace) (U X) (U Y) p =
      fderiv ℝ (U Y) p v - fderiv ℝ (U X) p w := by
    erw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ, VectorField.lieBracket, hX', hY']
  have hbr' := congrArg D (hbr.trans hcoord)
  change D (D.inverse _) = _ at hbr'
  rw [(hinv p hp).self_apply_inverse] at hbr'
  have h := hd X Y (e p)
  dsimp only at h
  erw [hX, hY, happ Y v, happ X w, hX', hY', hbr'] at h
  change _ = _ + _ - (_ + _) - A p (_ - _) at h
  rw [map_sub] at h
  change fderiv ℝ A p v w - fderiv ℝ A p w v = F (e p) (D v) (D w)
  linarith


end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
