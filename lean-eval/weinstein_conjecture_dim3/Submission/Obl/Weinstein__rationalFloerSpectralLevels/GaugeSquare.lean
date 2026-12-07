-- Adapted from this LOT tree, o020/x0041 at 25a548f, WindowTransport.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeGrading
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows

-- Adapted from o008, origin/split/s005, WindowTransport.lean.

/-! # Transport for the spectral windows of the framed Hessian -/

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Set Filter SpectralWindows
open Submission.Obl.Weinstein__framedPrimitivePairing (continuous_frame_component)
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- A continuous family of coefficients gives compatible gap covers on the parameter square. -/
theorem regular_hessian_square (r : ℝ) (u : ℝ × ℝ → Configuration I M) (k : ℝ × ℝ → ℝ)
    (hu : ∀ z, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u z).spinor)
    (hB : Continuous (fun z : (ℝ × ℝ) × M => g.frame.components (u z.1).potential z.2))
    (hψ : Continuous (fun z : (ℝ × ℝ) × M => (u z.1).spinor z.2)) (hk : Continuous k) :
    WindowData.RegularSquare (fun x y => hessianWindow g r (u (x,y)) (k (x,y))) := by
  obtain ⟨localCut, band⟩ := Weinstein.hessianSpectralWindows E H I M a c g r u k hu hB hψ hk
  have along (γ : ℝ → ℝ × ℝ) (hγ : Continuous γ) :
      WindowData.Transport (fun x => hessianWindow g r (u (γ x)) (k (γ x))) := by
    intro s t w v hst cuts
    have atStart := cuts s (left_mem_Icc.mpr hst)
    have eq := band γ s t v w hγ hst atStart.2.1 atStart.1.1
      (fun x hx => ⟨(cuts x hx).2.2.1, (cuts x hx).1.2.1⟩)
    dsimp only [hessianWindow]
    omega
  refine ⟨?_, fun y _ => along (fun x => (x,y)) (continuous_id.prodMk continuous_const),
    fun x _ => along (fun y => (x,y)) (continuous_const.prodMk continuous_id)⟩
  intro z
  let embed (p : unitInterval × unitInterval) : ℝ × ℝ := (p.1,p.2)
  have he : Continuous embed :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨w, hw, hcut⟩ := localCut (embed z)
  exact ⟨w, ((he.tendsto z).eventually hcut).mono (fun _ hy => ⟨hw,hy⟩)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M] in
theorem frame_components_continuous (P : OneForm I (M := M)) :
    Continuous (g.frame.components P) :=
  continuous_pi fun j => continuous_frame_component g P j

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
