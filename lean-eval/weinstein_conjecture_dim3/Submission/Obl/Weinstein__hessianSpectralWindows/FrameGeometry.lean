-- Adapted from this LOT tree, o008/x0023 at cdadef8, FrameGeometry.lean.
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactFrame

/-! # Contact frame calculations in a Reeb box -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebFlow Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne pullOne_smoothAt chart_inverse_derivatives)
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
theorem curv_pullOne_on {e : BoxSpace → M} {s : Set BoxSpace} (hs : IsOpen s)
    (he : ∀ p ∈ s, ContMDiffAt 𝓘(ℝ,BoxSpace) I ∞ e p)
    (hinv : ∀ p ∈ s, (mfderiv 𝓘(ℝ,BoxSpace) I e p).IsInvertible)
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hd : IsExteriorDerivative I P F) {p : BoxSpace} (hp : p ∈ s) (v w : BoxSpace) :
    curv (pullOne I e P) p v w = F (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p v) (mfderiv 𝓘(ℝ,BoxSpace) I e p w) := by
  let D := mfderiv 𝓘(ℝ,BoxSpace) I e p
  let A := pullOne I e P
  let U (X : SmoothVectorField I (M := M)) : BoxSpace → BoxSpace := VectorField.mpullback 𝓘(ℝ,BoxSpace) I e X
  have hP := (pullOne_smoothAt P (he p hp)).differentiableAt (by simp)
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


omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- The smooth chart derivative is invertible up to the edge of the double box. -/
theorem reebChart_invertible {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {p : BoxSpace} (hp : p ∈ closedBall 0 2) : (mfderiv IB I e p).IsInvertible := by
  obtain ⟨h₁, h₂, h₃⟩ := he p hp
  obtain ⟨h, h'⟩ := chart_inverse_derivatives h₁ h₂ h₃
  exact .of_inverse h h'

def frameVector (f : Frame I M) (x : M) (b : Fin 3 → ℝ) : TangentSpace I x :=
  ∑ j, b j • f.vec j x

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem frame_magnetic_curl (f : Frame I M) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hF : IsExteriorDerivative I P F) (x : M) (j : Fin 3) :
    f.magnetic F x j = f.curl (f.components P) x j := by
  let V := VectorField.mlieBracket I (⇑(f.vec (j+1))) (⇑(f.vec (j+2))) x
  have h := congrArg (P x) (f.expand x V)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change F x _ _ = _ - _ - _
  rw [hF, ← h]
  rfl

/-- Evaluation on two framed vectors is the dot product of magnetic curvature
with the cyclic cross product of their coefficient vectors. -/
theorem frame_twoForm_cross (f : Frame I M) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hF : IsExteriorDerivative I P F) (x : M) (b c : Fin 3 → ℝ) :
    F x (frameVector f x b) (frameVector f x c) =
      ∑ j, (b (j+1) * c (j+2) - b (j+2) * c (j+1)) * f.magnetic F x j := by
  let v := fun j => f.vec j x
  have hs (i : Fin 3) := exteriorDerivative_apply_self hF x (v i)
  have ha (i j : Fin 3) := exteriorDerivative_skew hF x (v i) (v j)
  change F x (∑ j, b j • v j) (∑ j, c j • v j) =
    ∑ j, (b (j+1) * c (j+2) - b (j+2) * c (j+1)) * F x (v (j+1)) (v (j+2))
  simp only [Fin.sum_univ_succ]
  norm_num [ha 1 0, ha 2 1, ha 0 2, hs]
  ring

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  {da : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x}

/-- In an adapted background the unit contact covector is the metric dual of the Reeb field. -/
theorem reeb_eq_frameVector [Fact (Module.finrank ℝ E = 3)] (g : Background a c)
    (hc : IsContactForm3 I a da) (hR : IsReebVectorField I a da R) :
    R = fun x => frameVector g.frame x (g.frame.components a x) := by
  apply reeb_unique hc hR
  intro x
  constructor
  · simpa [frameVector, Frame.components, map_sum, mul_pow, pow_two, smul_eq_mul] using g.unit x
  · intro v
    let n := g.frame.components a x
    have h := frame_twoForm_cross g.frame hc.1 x n (fun j => g.frame.covec j x v)
    rw [show frameVector g.frame x (fun j => g.frame.covec j x v) = v from g.frame.expand x v] at h
    rw [h]
    simp_rw [frame_magnetic_curl g.frame hc.1, g.adapted]
    change ∑ j, _ * (2 * n j) = 0
    norm_num [Fin.sum_univ_succ]
    ring

end Submission.Obl.Weinstein__hessianSpectralWindows
