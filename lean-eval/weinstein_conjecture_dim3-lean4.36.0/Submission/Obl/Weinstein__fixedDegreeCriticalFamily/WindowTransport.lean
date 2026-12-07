import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnitGrading
import Submission.Obl.Weinstein__hessianSpectralWindows

/-! # Transport for the spectral windows of the framed Hessian -/

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Filter SpectralWindows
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

/-- Both the pure-phase reference deformation and the rescaled interpolation to the unit
spinor have jointly continuous coefficients and admit transport of spectral windows. -/
theorem near_unit_transport : NearUnitTransport g := by
  constructor
  · intro r u hu q hq h1
    let U (z : ℝ × ℝ) := gaugeSquare hq u z.1 z.2
    have hψ : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => q x • u.spinor x) :=
      (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
        (hq.prodMk_space hu)
    apply regular_hessian_square g r U (fun _ => 1)
    · intro z
      exact ((z.2 • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hψ)
    · change Continuous (fun p : (ℝ × ℝ) × M =>
        p.1.2 • g.frame.components u.potential p.2 +
        (p.1.2 + p.1.1*(1-p.1.2)) • g.frame.components (phaseConnection hq) p.2)
      have hU := frame_components_continuous g u.potential
      have hP := frame_components_continuous g (phaseConnection hq)
      fun_prop
    · change Continuous (fun p : (ℝ × ℝ) × M => p.1.2 • (q p.2 • u.spinor p.2))
      exact (continuous_snd.comp continuous_fst).smul (hψ.continuous.comp continuous_snd)
    · exact continuous_const
  · intro σ lift k s u _ _ hu
    let U (p : ℝ × ℝ) := NearUnit.interpolate σ u p.1
    apply regular_hessian_square g (s^2) U (fun p => p.2*((1-p.1)*(k/s)+p.1))
    · intro z
      have scale (b : ℝ) {f : M → Spinor} (hf : ContMDiff I 𝓘(ℝ,Spinor) ∞ f) :
          ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => b • f x) :=
        (b • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hf
      exact (scale (1-z.1) lift.smooth).add (scale z.1 hu)
    · change Continuous (fun p : (ℝ × ℝ) × M => p.1.1 • g.frame.components u.potential p.2)
      exact (continuous_fst.comp continuous_fst).smul ((frame_components_continuous g _).comp continuous_snd)
    · change Continuous (fun p : (ℝ × ℝ) × M => (1-p.1.1) • σ p.2 + p.1.1 • u.spinor p.2)
      have h₁ := lift.smooth.continuous
      have h₂ := hu.continuous
      fun_prop
    · fun_prop

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
