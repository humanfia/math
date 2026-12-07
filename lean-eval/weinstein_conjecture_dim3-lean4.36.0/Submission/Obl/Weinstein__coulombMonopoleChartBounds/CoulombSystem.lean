-- Adapted from this LOT tree, o041/x0078 at a31048f, CoulombSystem.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.EllipticGain
import Submission.Obl.Weinstein__hessianSpectralWindows.FrameGeometry

/-! # The semilinear Hodge–Dirac system in Coulomb gauge -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open HessianGradient MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The physical fields embedded in the extended Hodge–Dirac bundle. -/
def monopoleVariation (f : Frame I M) (w : Configuration I M) (x : M) : Variation :=
  (f.components w.potential x, w.spinor x, 0)

theorem monopoleVariation_smooth (f : Frame I M) {w : Configuration I M}
    (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) : ContMDiff I 𝓘(ℝ,Variation) ∞ (monopoleVariation f w) :=
  (contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply w.potential (f.vec j)).prodMk_space
    (hw.prodMk_space contMDiff_const)

/-- The magnetic quadratic term in the principal equation. -/
def magneticQuadratic : Variation →L[ℝ] Variation →L[ℝ] Variation :=
  ((ContinuousLinearMap.compL ℝ Variation Variation Variation) (-(formPart.prod 0))).comp (spinorMassForm.comp spinPart)

/-- The connection-spinor product in the Dirac row of the principal equation. -/
def diracQuadratic : Variation →L[ℝ] Variation →L[ℝ] Variation :=
  ((ContinuousLinearMap.compL ℝ Variation Variation Variation)
    (-((0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod (spinPart.prod 0)))).comp (spinorMassForm.comp spinPart)

theorem magneticQuadratic_apply (b : Fin 3 → ℝ) (s : Spinor) :
    magneticQuadratic (b,s,0) (b,s,0) = (fun j => moment j s, 0, 0) := by
  apply Prod.ext
  · funext j
    change -realPair (Complex.I • cliff j s) s = realPair ((-Complex.I) • cliff j s) s
    simp only [neg_smul, ← spinPair_value, map_neg, neg_apply]
  · change -(0 : Spinor × ℝ) = (0,0)
    rw [neg_zero]
    rfl

theorem diracQuadratic_apply (b : Fin 3 → ℝ) (s : Spinor) :
    diracQuadratic (b,s,0) (b,s,0) = (0, -(∑ j, b j • (Complex.I • cliff j s)),0) := by
  change (-(0 : Fin 3 → ℝ), -((∑ j : Fin 3, (0:ℝ) • (Complex.I • cliff j s)) +
    (∑ j, b j • (Complex.I • cliff j s)) + (Complex.I * ((0:ℝ) : ℂ)) • s), -(0:ℝ)) = _
  simp

omit [IsManifold I ∞ M] in
private theorem smooth_family_of_columns {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : M → V →L[ℝ] W)
    (h : ∀ v, ContMDiff I 𝓘(ℝ,W) ∞ fun x => A x v) : ContMDiff I 𝓘(ℝ,V →L[ℝ] W) ∞ A := by
  let d := Module.finrank ℝ V
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq (E := V) hd
  let e₂ := (e₁.arrowCongr (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have he : ContMDiff I 𝓘(ℝ,Fin d → W) ∞ (fun x => e₂ (A x)) := contMDiff_pi_module_iff.mpr fun i => h _
  have hid : (⇑e₂.symm ∘ fun x => e₂ (A x)) = A := funext fun x => e₂.symm_apply_apply (A x)
  exact hid ▸ e₂.symm.contDiff.contMDiff.comp he

/-- The geometric frame correction as a smooth matrix potential. -/
def frameCorrection (f : Frame I M) (x : M) : Variation →L[ℝ] Variation :=
  LinearMap.toContinuousLinearMap (⟨⟨hessianFrameTerm f x, by
    intro v w
    apply Prod.ext
    · funext j
      simp [hessianFrameTerm,mul_add,Finset.sum_add_distrib, add_comm]
    · apply Prod.ext
      · exact (diracCorrection f x).map_add _ _
      · simp [hessianFrameTerm,mul_add,Finset.sum_add_distrib, add_comm]⟩,frameTerm_smul f x⟩ : Variation →ₗ[ℝ] Variation)

theorem frameCorrection_smooth [FiniteDimensional ℝ E] (f : Frame I M) :
    ContMDiff I 𝓘(ℝ,Variation →L[ℝ] Variation) ∞ (frameCorrection f) := by
  let := FiniteDimensional.completeSpace ℝ E
  apply smooth_family_of_columns
  intro v
  change ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => (fun j => -∑ k, f.bracket (j+1) (j+2) k x * v.1 k,
    diracCorrection f x v.2.1, -∑ j, ∑ k, f.christoffel j j k x * v.1 k))
  exact (contMDiff_pi_module_iff.mpr fun j => (ContMDiff.sum fun k _ => (frame_bracket_smooth f _ _ k).mul contMDiff_const).neg).prodMk_space
    ((spinEval_smooth (smooth_diracCorrection f) contMDiff_const).prodMk_space
      (ContMDiff.sum fun j _ => ContMDiff.sum fun k _ => (ChartAxes.smooth_christoffel f j j k).mul contMDiff_const).neg)

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- On a Coulomb monopole, the principal operator is a sum of two quadratic products,
two fixed forcing fields and the fixed smooth matrix potential. -/
theorem coulomb_principal_eq (h : OneForm I (M := M)) {r : ℝ} {w : Configuration I M} (hw : Solves g h r w)
    (hdiv : ∀ x, g.frame.divergence (g.frame.components w.potential) x = 0) (x : M) :
    let U := monopoleVariation g.frame w
    framePrincipal g.frame U x = r • magneticQuadratic (U x) (U x) + diracQuadratic (U x) (U x) +
      r • (-g.frame.components a x, 0, 0) + (g.frame.curl (g.frame.components h) x, 0, 0) - frameCorrection g.frame x (U x) := by
  let U := monopoleVariation g.frame w
  let b := g.frame.components w.potential
  have hc := fun j => (frame_magnetic_curl g.frame hw.2.1 x j).symm.trans (hw.2.2.2 x j)
  have hd := frame_dirac_perturb g.frame (fun _ _ => 0) b w.spinor 1 x
  simp only [one_mul, zero_add, one_smul] at hd
  have hz : g.frame.dirac (fun _ _ => 0) w.spinor x = -(∑ j, b x j • (Complex.I • cliff j (w.spinor x))) :=
    eq_neg_of_add_eq_zero_left (hd.symm.trans (hw.2.2.1 x))
  have href := hessian_reference_expansion g r w (monopoleVariation_smooth g.frame hw.1) x
  rw [hessian_at_zero] at href
  change framePrincipal g.frame U x = _
  apply eq_sub_of_add_eq
  change framePrincipal g.frame U x + hessianFrameTerm g.frame x (U x) = _
  rw [show framePrincipal g.frame U x + hessianFrameTerm g.frame x (U x) = _ from href.symm]
  dsimp only [monopoleVariation,U]
  rw [magneticQuadratic_apply,diracQuadratic_apply,hz,hdiv]
  apply Prod.ext
  · funext j
    change g.frame.curl b x j - g.frame.deriv j (fun _ => 0) x = r * moment j (w.spinor x) + 0 + r * (-g.frame.components a x j) + g.frame.curl (g.frame.components h) x j
    have hzero : g.frame.deriv j (fun _ => (0:ℝ)) x = 0 := by simp [Frame.deriv]
    rw [hzero, sub_zero, hc j]
    ring
  · simp [b]

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
