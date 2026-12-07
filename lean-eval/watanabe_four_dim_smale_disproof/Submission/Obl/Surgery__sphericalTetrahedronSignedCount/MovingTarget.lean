import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.DegreeStokes

/-!
# Transport of a test volume form

Translating a smooth test density along a parameter path gives a closed
pullback form on the cylinder. Its time-slice integral is the test density
against the oriented determinant.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory
open Submission.Lib.CubicalGraphStokes
open scoped ContDiff

noncomputable section

variable {n : ℕ}

private def coordinateVolume : Coord n [⋀^Fin n]→L[ℝ] ℝ := by
  refine { (Pi.basisFun ℝ (Fin n)).det with cont := ?_ }
  change Continuous fun v ↦ ((Pi.basisFun ℝ (Fin n)).toMatrix v).det
  simp only [Matrix.det_apply,Module.Basis.toMatrix_apply,Pi.basisFun_repr]
  fun_prop

private theorem coordinateVolume_derivative (L : Coord n →L[ℝ] Coord n) :
    coordinateVolume (fun i ↦ L (coordinateFrame i)) = L.det := by
  change (Pi.basisFun ℝ (Fin n)).det (L.toLinearMap ∘ coordinateFrame) = _
  rw [show @coordinateFrame n = (Pi.basisFun ℝ (Fin n) : Fin n → Coord n) from
    funext fun i ↦ (Pi.basisFun_apply ℝ (Fin n) i).symm]
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

private def spatialProjection : Coord (n+1) →L[ℝ] Coord n :=
  .pi (fun i ↦ .proj i.succ)

private def movingMap (f : Coord n → Coord n) (c : ℝ → Coord n) (q : Coord (n+1)) :=
  f (spatialProjection q) - c (q 0)

private theorem smoothAt_movingMap {f : Coord n → Coord n} {c : ℝ → Coord n} {q : Coord (n+1)}
    (hf : ContDiffAt ℝ ∞ f (Fin.tail q)) (hc : ContDiff ℝ ∞ c) :
    ContDiffAt ℝ ∞ (movingMap f c) q :=
  (hf.comp q spatialProjection.contDiff.contDiffAt).sub
    (hc.contDiffAt.comp q (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℝ) 0).contDiff.contDiffAt)

private theorem spatialProjection_frame (i : Fin n) :
    spatialProjection (coordinateFrame i.succ) = coordinateFrame i := by
  funext j
  simp [spatialProjection,coordinateFrame,Pi.single_apply]

private theorem movingMap_spatial {f : Coord n → Coord n} {c : ℝ → Coord n} {q : Coord (n+1)}
    (hf : DifferentiableAt ℝ f (Fin.tail q)) (hc : Differentiable ℝ c) (i : Fin n) :
    fderiv ℝ (movingMap f c) q (coordinateFrame i.succ) = fderiv ℝ f (Fin.tail q) (coordinateFrame i) := by
  let time := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℝ) 0
  have hd := (hf.hasFDerivAt.comp q spatialProjection.hasFDerivAt).sub
    ((hc (q 0)).hasFDerivAt.comp q time.hasFDerivAt)
  rw [show fderiv ℝ (movingMap f c) q = _ from hd.fderiv]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,spatialProjection_frame,
    show time (coordinateFrame i.succ) = 0 from by simp [time,coordinateFrame], map_zero,sub_zero]

def testIntegral (D : Set (Coord n)) (f : Coord n → Coord n) (b : Coord n → ℝ) (c : Coord n) : ℝ :=
  ∫ x in D, b (f x - c) * (fderiv ℝ f x).det

private theorem sliceIntegral_movingMap {D : Set (Coord n)} (hD : IsOpen D)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x)
    (b : Coord n → ℝ) {c : ℝ → Coord n} (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    sliceIntegral (cylinderPull D (movingMap f c) (fun u ↦ b u • coordinateVolume)) t =
      testIntegral D f b (c t) := by
  classical
  unfold sliceIntegral testIntegral
  rw [← integral_indicator hD.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    simp only [cylinderPull, Fin.tail_cons, hx, ite_true, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hF : DifferentiableAt ℝ f (Fin.tail (Fin.cons t x : Coord (n+1))) := (hf x hx).differentiableAt (by simp)
    simp only [Function.comp_def,movingMap_spatial hF (hc.differentiable (by simp)),
      coordinateVolume_derivative]
    rfl
  · simp [cylinderPull,Fin.tail_cons,hx]

theorem testIntegral_move {D K : Set (Coord n)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x)
    {b : Coord n → ℝ} (hb : ContDiff ℝ ∞ b) {c : ℝ → Coord n} (hc : ContDiff ℝ ∞ c)
    (hsupp : ∀ t x, x ∈ D → b (f x - c t) ≠ 0 → x ∈ K) :
    testIntegral D f b (c 1) = testIntegral D f b (c 0) := by
  have h := sliceIntegral_cylinderPull_eq hD hK hKD (H := movingMap f c)
    (fun q hq ↦ smoothAt_movingMap (hf _ hq) hc)
    (η := fun u ↦ b u • coordinateVolume) (hb.smul contDiff_const) (by
      intro q hq hn
      apply hsupp (q 0) _ hq
      intro hz
      exact hn (by simp only [movingMap,show spatialProjection q = Fin.tail q from rfl,hz,zero_smul]))
  simpa only [sliceIntegral_movingMap hD hf b hc] using h

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
