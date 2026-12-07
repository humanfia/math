-- Adapted from this LOT tree, o008/x0017 at 141762c, SmoothSlice.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.MonopoleResidual
import Submission.Lib.MonopoleActionArcs.Coupling
import Submission.Lib.MonopoleCoulomb

/-! # Smooth monopoles in the affine Coulomb slice -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCoulomb Submission.Lib.MonopoleActionArcs
open MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a h k : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u w : Configuration I M} {r s : ℝ}

/-- The displacement uses the physical spinor at each endpoint. -/
def displacement (r : ℝ) (u : Configuration I M) (s : ℝ) (w : Configuration I M) (x : M) : Variation :=
  (g.frame.components w.potential x - g.frame.components u.potential x,
   Real.sqrt (2*s) • w.spinor x - Real.sqrt (2*r) • u.spinor x, 0)

theorem displacement_smooth (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (displacement g r u s w) := by
  have hB (P : OneForm I (M := M)) : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components P) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (g.frame.vec j)
  exact ((hB w.potential).sub (hB u.potential)).prodMk_space
    (((((Real.sqrt (2*s)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hw).sub
      (((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu)).prodMk_space contMDiff_const)

variable [FiniteDimensional ℝ E]

/-- For two solutions at nonnegative couplings the magnetic row is the difference of their
magnetic perturbations, the Dirac row vanishes, and the last row is the center's affine gauge condition. -/
theorem sliceResidual_displacement (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : Solves g h r u)
    (hw : Solves g k s w) (x : M) :
    sliceResidual g (u := u) r (displacement g r u s w) (s-r) x =
      (g.frame.curl (g.frame.components k) x - g.frame.curl (g.frame.components h) x,
       0,(hessian g r u 1 (displacement g r u s w) x).2.2) := by
  let f := g.frame
  let b := fun y => f.components w.potential y - f.components u.potential y
  let Φ := (Real.sqrt (2*r)) • u.spinor
  let Ψ := (Real.sqrt (2*s)) • w.spinor
  have recoverB : (fun y j => f.components u.potential y j + b y j) = f.components w.potential := by
    funext y j
    dsimp [b]
    abel
  have recoverS : (fun y => Φ y + (Ψ y - Φ y)) = Ψ := by funext y; abel
  have hb : b = f.components (w.potential + (-1:ℝ) • u.potential) := by
    funext y j
    change f.components w.potential y j - f.components u.potential y j =
      f.components w.potential y j + (-1:ℝ)*f.components u.potential y j
    ring
  have hcurl (j : Fin 3) : f.curl b x j = f.magnetic w.curvature x j - f.magnetic u.curvature x j := by
    rw [hb,curl_add_smul,← frame_magnetic_curl f hw.2.1,← frame_magnetic_curl f hu.2.1]
    ring
  have dΦ : f.dirac (f.components u.potential) Φ x = 0 := by
    rw [dirac_const_smul _ _ hu.1,hu.2.2.1,smul_zero]
  have dΨ : f.dirac (f.components w.potential) Ψ x = 0 := by
    rw [dirac_const_smul _ _ hw.1,hw.2.2.1,smul_zero]
  have dz (j : Fin 3) : f.deriv j (fun _ : M => (0:ℝ)) x = 0 := by
    rw [Frame.deriv,mfderiv_const]
    rfl
  apply Prod.ext
  · funext j
    change f.curl b x j - (moment j ((fun y => Φ y + (Ψ y-Φ y)) x) - moment j (Φ x))/2 +
      (s-r)*f.components a x j - f.deriv j (fun _ => (0:ℝ)) x =
        f.curl (f.components k) x j - f.curl (f.components h) x j
    rw [recoverS,hcurl,hw.2.2.2,hu.2.2.2,dz]
    simp only [Ψ,Φ,Pi.smul_apply,Submission.Lib.SpinorFrame.moment_real_smul,
      Real.sq_sqrt (show 0 ≤ 2*s by positivity),Real.sq_sqrt (show 0 ≤ 2*r by positivity)]
    ring
  · apply Prod.ext
    · change f.dirac (fun y j => f.components u.potential y j + b y j) (fun y => Φ y + (Ψ y-Φ y)) x -
        f.dirac (f.components u.potential) Φ x + (Complex.I*((0:ℝ):ℂ)) • _ = 0
      rw [recoverB,recoverS,dΨ,dΦ]
      simp
    · simp [sliceResidual,hessian,displacement]

variable [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless]

omit [T2Space M] [I.Boundaryless] in
/-- The smooth graph norm is the physical integral in `InGraphSlice`. -/
theorem testGraph_norm_sq (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (v : Domain g) :
    ‖GraphHilbert.testGraph (operator g hu r 1) v‖^2 =
      ∫ x, ‖fiberEquiv (field g v x)‖^2 + ‖fiberEquiv (hessian g r u 1 (field g v) x)‖^2 ∂g.vol := by
  let A := operator g hu r 1
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hint (w : Domain g) : Integrable (fun x => ‖fiberEquiv (field g w x)‖^2) g.vol :=
    ((fiberEquiv.continuous.comp (field_smooth g w).continuous).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,
    UniformSpace.Completion.norm_coe,UniformSpace.Completion.norm_coe,norm_sq_eq,norm_sq_eq,
    ← operator_field g hu r 1 v,integral_add (hint v) (hint (A v))]
  simp only [physical_norm_sq,A]

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
