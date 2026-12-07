import Submission.Obl.Weinstein__perturbedRampUpperLimit.WeakElectric

/-! # The gain at a limit of extended fields -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The gain written in terms of the spatial and temporal curvature. -/
def gain (ρ : ℝ → ℝ) (F : ℝ × M → Variation) := ∫ t in (0:ℝ)..1, ∫ x,
  -(∑ j, (electric g.frame F (t,x) j)^2) + deriv ρ t / 2 *
    ∑ j, g.frame.components a x j * g.frame.curl (fun y => (F (t,y)).1) x j ∂g.vol

omit [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem gain_gauged (ρ : ℝ → ℝ) (Q : Lorenz.Angle I M) (u : Cylinder I M) :
    gain g ρ (gauged g Q u) = u.gain g ρ := by
  simp only [gain,electric_gauged]
  dsimp only [gauged,Cylinder.gain,Cylinder.curl]
  simp only [Q.curl_translate g.frame u.smoothB]

omit [I.Boundaryless] in
theorem gain_eq {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) :
    gain g ρ F = slabPair g.vol (fun p => (F p).1) (contactTest g ρ) -
      slabPair g.vol (electric g.frame F) (electric g.frame F) :=
  gain_integral_eq_test g (B := fun p => (F p).1) (V := electric g.frame F) (formPart.contDiff.contMDiff.comp hF) (smooth_electric g.frame hF).continuous hρ

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem smooth_contactTest {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : TimePath.Smooth I (contactTest g ρ) :=
  contMDiff_pi_module_iff.mpr fun j => ((contDiff_infty_iff_deriv.mp hρ).2.contMDiff.comp contMDiff_fst).mul
    ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).comp contMDiff_snd)

omit [I.Boundaryless] in
/-- The gain has the required upper semicontinuity in the topology supplied by
compactness of the full physical field, including the time component. -/
theorem gain_eventually {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : TendstoUniformlyOn (fun n => path g (hF n)) (path g hW) atTop (Icc (0:ℝ) 1)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, gain g ρ (F n) ≤ gain g ρ W + η := by
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hp := potential_tendsto g hF hW hc (smooth_contactTest g hρ)
  have he := electric_tendsto g hF hW hc (smooth_electric g.frame hW)
  have h := (hp.sub ((tendsto_const_nhds (x := (2:ℝ))).mul he)).add
    (tendsto_const_nhds (x := slabPair g.vol (electric g.frame W) (electric g.frame W)))
  have H := h.eventually_lt (tendsto_const_nhds (x := gain g ρ W + η)) (by rw [gain_eq g hρ hW]; linarith)
  filter_upwards [H] with n hn
  rw [gain_eq g hρ (hF n)]
  have ht := slabPair_tangent g.vol (smooth_electric g.frame (hF n)).continuous (smooth_electric g.frame hW).continuous
  linarith only [hn,ht]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Extended
