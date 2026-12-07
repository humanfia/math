-- Adapted from this LOT tree, o008/x0023 at 6af30d4, CoulombGauge.lean.
import Submission.Obl.Weinstein__boundedCoulombGauge.SmoothFredholm

/-! # Smooth Coulomb representatives of framed connections -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows (framed_divergence_curl_zero frameExterior)
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection (oneFormOfComponents components_oneFormOfComponents)
open Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy (smooth_curl_coefficients)
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert (Domain field ofSmooth operator field_smooth operator_field)
open Submission.Lib.FramedWeitzenbock (frame_deriv_add)
open MeasureTheory
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem divergence_add (f : Frame I M) {b c : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) (hc : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => c x j)) (x : M) :
    f.divergence (b+c) x = f.divergence b x + f.divergence c x := by
  have D (j : Fin 3) : f.deriv j (fun y => b y j + c y j) x =
      f.deriv j (fun y => b y j) x + f.deriv j (fun y => c y j) x :=
    frame_deriv_add f (hb j) (hc j) j x
  simp only [Frame.divergence,Pi.add_apply,D,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [IsManifold I ∞ M] in
private theorem form_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (v x).1 j) :=
  (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff).comp hv

omit [IsManifold I ∞ M] in
private theorem scalar_smooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (v x).2.2) :=
  (((ContinuousLinearMap.snd ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff).comp hv

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Remove the divergence of a one-form by adding a smooth exact form. -/
theorem coulomb_potential (P : OneForm I (M := M)) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      ∀ x, g.frame.divergence (fun y j => g.frame.components P y j + g.frame.deriv j φ y) x = 0 := by
  let u : Configuration I M := ⟨P,frameExterior g.frame P,0⟩
  have hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor := contMDiff_const
  let B := g.frame.components P
  let hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B := contMDiff_pi_module_iff.mpr
    (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j))
  let src := ofSmooth g (hB.prodMk_space (contMDiff_const (c := ((0:Spinor),(0:ℝ)))))
  let A := operator g hu 0 0
  obtain ⟨v,z,hz,eq⟩ := SmoothFredholm.preimage_mod_kernel g hu 0 0 src
  let b (x : M) := (field g v x).1
  let h (x : M) := (field g z x).1
  let φ (x : M) := (field g v x).2.2
  have hb (j) := form_smooth (field_smooth g v) j
  have hh (j) := form_smooth (field_smooth g z) j
  let Q := oneFormOfComponents g.frame b hb
  have hQ : g.frame.components Q = b := components_oneFormOfComponents ..
  have cl (j : Fin 3) : cliff j 0 = 0 :=
    (Submission.Lib.SpinorFrame.cliffL_apply j 0).symm.trans (map_zero _)
  have form (d : Domain g) (x : M) (j : Fin 3) : (field g (A d) x).1 j =
      g.frame.curl (fun y => (field g d y).1) x j - g.frame.deriv j (fun y => (field g d y).2.2) x := by
    change (hessian g 0 u 0 (field g d) x).1 j = _
    simp [hessian,realPair,cl]
  have scalar (d : Domain g) (x : M) : (field g (A d) x).2.2 =
      g.frame.divergence (fun y => (field g d y).1) x := by
    change (hessian g 0 u 0 (field g d) x).2.2 = _
    simp [hessian,realPair]
  have dh (x : M) : g.frame.divergence h x = 0 := by
    rw [← scalar z x]
    change (field g (operator g hu 0 0 z) x).2.2 = 0
    rw [hz,map_zero]
    rfl
  have part (x : M) (j : Fin 3) : B x j + g.frame.deriv j φ x = g.frame.curl b x j + h x j := by
    have he := congrArg (fun d => (field g d x).1 j) eq
    change (field g (A v) x).1 j + h x j = B x j at he
    rw [form] at he
    change g.frame.curl b x j - g.frame.deriv j φ x + h x j = B x j at he
    linarith
  refine ⟨φ, scalar_smooth (field_smooth g v), ?_⟩
  intro x
  have eqf : (fun y j => B y j + g.frame.deriv j φ y) = g.frame.curl b + h :=
    funext fun y => funext (part y)
  change g.frame.divergence (fun y j => B y j + g.frame.deriv j φ y) x = _
  rw [eqf, divergence_add g.frame (smooth_curl_coefficients g.frame hb) hh, dh, add_zero]
  simpa only [hQ] using framed_divergence_curl_zero g Q x

end Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
