-- Adapted from this LOT tree, o060/x0157 at 85118ab, MagneticGauge.lean.
-- The temporal-gauge realization adapts this LOT tree's o058/x0142 RampSource.lean.
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.ForcedSpinor
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge
import Submission.Lib.FramedExterior

/-! # Spinor confinement in a spatial gauge -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedExterior Submission.Lib.FramedRampEstimate
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

/-- An arbitrary bounded magnetic source controls the physical spinor on the full cylinder. -/
theorem temporal_bound (D : ℝ) :
    ∃ S : ℝ, ∀ (F : ℝ → M → Fin 3 → ℝ) (P : ℝ × M → Fin 3 → ℝ) (ψ : ℝ × M → Spinor),
      (∀ s x, ∑ j, |F s x j| ≤ D) →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ P →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Spinor) ∞ ψ →
      (∀ s x j, deriv (fun t => P (t,x) j) s = -g.frame.curl (fun y => P (s,y)) x j+
        moment j (ψ (s,x))/2-F s x j+g.frame.curl (g.frame.components h) x j) →
      (∀ s x, deriv (fun t => ψ (t,x)) s = -g.frame.dirac (fun y => P (s,y)) (fun y => ψ (s,y)) x) →
      ∀ s x, realPair (ψ (s,x)) (ψ (s,x)) ≤ S := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C,_,uniform⟩ := MagneticJet.entire_bound g h
  refine ⟨2*D+C,?_⟩
  intro F P ψ hF hP hψ conn spi
  let dh := frameExteriorDerivative g.frame h
  have hh : IsExteriorDerivative I h dh := isExteriorDerivative_frame g.frame h
  have comp (j : Fin 3) := (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hP
  let A (s : ℝ) := ContactSpinConnection.oneFormOfComponents g.frame (fun x => P (s,x))
    (fun j => (comp j).comp (contMDiff_const.prodMk contMDiff_id))
  have hA (s : ℝ) : g.frame.components (A s) = fun x => P (s,x) :=
    ContactSpinConnection.components_oneFormOfComponents ..
  let w (s : ℝ) : Configuration I M := ⟨A s,frameExteriorDerivative g.frame (A s),fun x => ψ (s,x)⟩
  let v (p : ℝ × M) := deriv (fun t => ψ (t,p.2)) p.1
  have dv (s : ℝ) (x : M) : HasDerivAt (fun t => ψ (t,x)) (v (s,x)) s :=
    ((hψ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) s).hasDerivAt
  have cv := smooth_time_derivative ψ hψ
  let traj : MagneticJet.ForcedTrajectory g dh F := {
    field := w
    velocity := fun s x => v (s,x)
    continuous := hψ.continuous
    smooth := fun _ => hψ.comp (contMDiff_const.prodMk contMDiff_id)
    curvature := fun s => isExteriorDerivative_frame g.frame (A s)
    time_derivative := dv
    mixed_derivative := fun s x j => hasDerivAt_frame_deriv_time g.frame j ψ v hψ
      (fun _ => cv.comp (contMDiff_const.prodMk contMDiff_id)) dv s x
    spinor_eq := fun s x => by change _ = -g.frame.dirac (g.frame.components (A s)) _ x; rw [hA]; exact spi s x
    connection_eq := fun s x j => by
      simp only [w,hA,magneticResidual,magnetic_eq_curl g.frame (isExteriorDerivative_frame g.frame (A s)),
        magnetic_eq_curl g.frame hh]
      have ht : ContDiff ℝ ∞ (fun t => P (t,x) j) := ((comp j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
      have hd := (ht.differentiable (by simp) s).hasDerivAt
      apply hd.congr_deriv
      change deriv (fun t => P (t,x) j) s = _
      rw [conn]; ring }
  exact uniform hh traj hF


/-- The same constant applies in a moving gauge. The scalar is unrestricted; its
gradient in the connection equation cancels when passing to temporal gauge. -/
theorem coulomb_bound (D : ℝ) :
    ∃ S : ℝ, ∀ (F : ℝ → M → Fin 3 → ℝ)
      (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor) (z : ℝ × M → ℝ),
      (∀ s x, ∑ j, |F s x j| ≤ D) →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Fin 3 → ℝ) ∞ B →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,Spinor) ∞ Φ →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,ℝ) ∞ z →
      (∀ t x j, deriv (fun s => B (s,x) j) t =
        -g.frame.curl (fun y => B (t,y)) x j + moment j (Φ (t,x))/2 - F t x j +
          g.frame.curl (g.frame.components h) x j + g.frame.deriv j (fun y => z (t,y)) x) →
      (∀ t x, HasDerivAt (fun s => Φ (s,x))
        (-g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x -
          (Complex.I*(z (t,x):ℂ)) • Φ (t,x)) t) →
      ∀ t x, realPair (Φ (t,x)) (Φ (t,x)) ≤ S := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨S,mass⟩ := temporal_bound g h D
  refine ⟨S,?_⟩
  intro F B Φ z hF hB hΦ hz conn spin
  obtain ⟨P,ψ,hP,hψ,hcurl,hd,hDirac,hm,hmom⟩ := TemporalGauge.to_temporal g.frame hB hΦ hz spin
  have h := mass F P ψ hF hP hψ (fun t x j => by rw [hd,conn,hcurl,hmom]; ring) hDirac
  exact fun t x => (hm (t,x)).symm.trans_le (h t x)

end Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticGauge
