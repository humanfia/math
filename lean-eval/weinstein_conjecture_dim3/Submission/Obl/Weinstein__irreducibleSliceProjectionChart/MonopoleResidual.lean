-- Adapted from this LOT tree, o008/x0017 at 4866f50, MonopoleResidual.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ParameterColumn
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.GraphSobolev

/-! # The analytic monopole equation in a physical spinor and a fixed gauge slice -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve
open HessianGradient MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

/-- The bilinear form of the quadratic terms in the magnetic and spinor
equations, with a linear gauge condition. -/
def quadraticFiber : Variation →L[ℝ] Variation →L[ℝ] Fiber :=
  let out : Variation →L[ℝ] Variation := ((1/2:ℝ) • formPart).prod (spinPart.prod 0)
  ((fiberEquiv.toContinuousLinearMap.comp out).postcomp Variation).comp (spinorMassForm.comp spinPart)

theorem quadraticFiber_apply (v w : Variation) :
    quadraticFiber v w = fiberEquiv
      (fun j => (1/2:ℝ)*realPair (Complex.I • cliff j v.2.1) w.2.1,
       (∑ j, w.1 j • (Complex.I • cliff j v.2.1)) + (Complex.I*(w.2.2:ℂ)) • v.2.1,0) := by
  apply congrArg fiberEquiv
  change ((1/2 : ℝ) • (hessianPotential 0 v.2.1 w).1,(hessianPotential 0 v.2.1 w).2.1,0) = _
  simp [hessianPotential]
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

/-- Differences of the two monopole equations in the physical spinor
coordinates, together with the gauge condition at the center. -/
def sliceResidual (v : M → Variation) (η : ℝ) (x : M) : Variation :=
  let Φ := fun y => Real.sqrt (2*r) • u.spinor y
  let ψ := fun y => Φ y + (v y).2.1
  (fun j => g.frame.curl (fun y => (v y).1) x j -
      (moment j (ψ x)-moment j (Φ x))/2 + η*g.frame.components a x j -
      g.frame.deriv j (fun y => (v y).2.2) x,
   g.frame.dirac (fun y j => g.frame.components u.potential y j+(v y).1 j) ψ x -
      g.frame.dirac (g.frame.components u.potential) Φ x + (Complex.I*((v x).2.2:ℂ)) • ψ x,
   g.frame.divergence (fun y => (v y).1) x + realPair (Complex.I • Φ x) (v x).2.1)

private theorem moment_difference (j : Fin 3) (Φ s : Spinor) :
    (moment j (Φ+s)-moment j Φ)/2 =
      -realPair (Complex.I • cliff j Φ) s - (1/2:ℝ)*realPair (Complex.I • cliff j s) s := by
  fin_cases j <;> norm_num [moment,cliff,realPair,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,smul_eq_mul] <;> ring

include hu in
omit [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem sliceResidual_eq {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (η : ℝ) (x : M) :
    fiberEquiv (sliceResidual g (u := u) r v η x) = fiberEquiv (hessian g r u 1 v x) +
      η • fiberEquiv (g.frame.components a x,0,0) + quadraticFiber (v x) (v x) := by
  let f := g.frame
  let B := f.components u.potential
  let b := fun y => (v y).1
  let s := fun y => (v y).2.1
  let Φ := fun y => Real.sqrt (2*r) • u.spinor y
  let z := (v x).2.2
  let ψ := fun y => Φ y + s y
  let A (j : Fin 3) : C^∞⟮I,M;ℝ⟯ := ⟨fun y => B y j,
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (f.vec j)⟩
  let D := Submission.Lib.FramedDiracContinuation.dirac f A
  let S : Submission.Lib.FramedDiracContinuation.Section I M := ⟨s,spinPart.contDiff.contMDiff.comp hv⟩
  let P : Submission.Lib.FramedDiracContinuation.Section I M := ⟨Φ,
    ((Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu⟩
  have hadd : f.dirac B ψ x = f.dirac B Φ x + f.dirac B s x := by
    calc
      _ = D (P+S) x := (Submission.Lib.FramedDiracContinuation.dirac_apply f A (P+S) x).symm
      _ = D P x + D S x := congrArg (fun w : Submission.Lib.FramedDiracContinuation.Section I M => w x) (D.map_add P S)
      _ = _ := congrArg₂ (· + ·) (Submission.Lib.FramedDiracContinuation.dirac_apply f A P x)
        (Submission.Lib.FramedDiracContinuation.dirac_apply f A S x)
  have hshift := frame_dirac_perturb f B b ψ 1 x
  simp only [one_mul,one_smul] at hshift
  have hcl (j : Fin 3) : cliff j (ψ x) = cliff j (Φ x)+cliff j (s x) :=
    by simpa only [Submission.Lib.SpinorFrame.cliffL_apply] using (Submission.Lib.SpinorFrame.cliffL j).map_add (Φ x) (s x)
  rw [quadraticFiber_apply,← fiberEquiv.map_smul,← fiberEquiv.map_add,← fiberEquiv.map_add]
  apply congrArg fiberEquiv
  apply Prod.ext
  · funext j
    change f.curl b x j - (moment j (Φ x+s x)-moment j (Φ x))/2 + η * _ - _ =
      (f.curl b x j + realPair (Complex.I • cliff j ((1*Real.sqrt (2*r)) • u.spinor x)) (s x) - _) +
        η * _ + (1/2:ℝ)*realPair (Complex.I • cliff j (s x)) (s x)
    rw [one_mul,moment_difference]
    ring
  · apply Prod.ext
    · change f.dirac (fun y j => B y j + b y j) ψ x - f.dirac B Φ x + (Complex.I*(z:ℂ)) • (Φ x+s x) =
        (f.dirac (fun y j => 1*B y j) s x +
        (∑ j, b x j • (Complex.I • cliff j ((1*Real.sqrt (2*r)) • u.spinor x))) +
        (Complex.I*(z:ℂ)) • ((1*Real.sqrt (2*r)) • u.spinor x)) + η • 0 +
        ((∑ j, b x j • (Complex.I • cliff j (s x))) + (Complex.I*(z:ℂ)) • s x)
      rw [hshift,hadd]
      simp only [one_mul,hcl,smul_add,Finset.sum_add_distrib,smul_zero,add_zero,Φ]
      abel
    · change f.divergence b x + realPair (Complex.I • Φ x) (s x) =
        (f.divergence b x + realPair (Complex.I • ((1*Real.sqrt (2*r)) • u.spinor x)) (s x)) + η*0+0
      simp [Φ]

/-- The centered, gauge-fixed monopole residual on the completed graph. The
last real coordinate changes the physical coupling. -/
def monopoleResidual (p : GraphHilbert.Space (operator g hu r 1) × ℝ) : SectionL2 g :=
  parameterOperator g hu r p + graphBilinear g hu r 1 quadraticFiber p.1 p.1

/-- On the smooth core the Banach residual evaluates almost everywhere to
the actual differences of the magnetic and Dirac equations. -/
theorem monopoleResidual_test (v : Domain g) (η : ℝ) :
    (fun x => monopoleResidual g hu r (GraphHilbert.testGraph _ v,η) x) =ᵐ[g.vol]
      fun x => fiberEquiv (sliceResidual g (u := u) r (field g v) η x) := by
  let xv := GraphHilbert.testGraph (operator g hu r 1) v
  let av := smoothAsLp g (ofSmooth g (v := fun x => (g.frame.components a x,0,0))
    ((contMDiff_pi_module_iff.mpr (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))).prodMk_space
      (contMDiff_const.prodMk_space contMDiff_const)))
  have ha : (fun x => av x) =ᵐ[g.vol] fun x => fiberEquiv (g.frame.components a x,0,0) := smoothAsLp_ae g _
  change ⇑((graphAction g hu r 1 xv + η • av) + graphBilinear g hu r 1 quadraticFiber xv xv) =ᵐ[g.vol] _
  rw [show graphAction g hu r 1 xv = _ from (graphAction_test g hu r 1 v).trans (physicalEquiv_coe g _)]
  let W := smoothAsLp g (operator g hu r 1 v)
  let Q := graphBilinear g hu r 1 quadraticFiber xv xv
  filter_upwards [Lp.coeFn_add (W+η • av) Q,Lp.coeFn_add W (η • av),Lp.coeFn_smul η av,
    smoothAsLp_ae g (operator g hu r 1 v),ha,graphBilinear_test g hu r 1 quadraticFiber v v] with x hx h₁ h₂ h₃ h₄ h₅
  rw [sliceResidual_eq g hu r (field_smooth g v)]
  calc
    _ = (W+η • av) x + Q x := hx
    _ = (W x + (η • av) x)+ Q x := congrArg (· + Q x) h₁
    _ = _ := by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h₃ (h₂.trans (congrArg (η • ·) h₄))) h₅

theorem monopoleResidual_zero : monopoleResidual g hu r 0 = 0 := by
  simp [monopoleResidual]

theorem monopoleResidual_analytic (p : GraphHilbert.Space (operator g hu r 1) × ℝ) :
    AnalyticAt ℝ (monopoleResidual g hu r) p := by
  have diag : AnalyticAt ℝ (fun z : GraphHilbert.Space (operator g hu r 1) × ℝ => (z.1,z.1)) p := analyticAt_fst.prod analyticAt_fst
  exact ((parameterOperator g hu r).analyticAt p).add
    (((graphBilinear g hu r 1 quadraticFiber).analyticAt_bilinear (p.1,p.1)).comp (f := fun z : GraphHilbert.Space (operator g hu r 1) × ℝ => (z.1,z.1)) diag)

theorem monopoleResidual_derivative : HasStrictFDerivAt (monopoleResidual g hu r) (parameterOperator g hu r) 0 := by
  let B := graphBilinear g hu r 1 quadraticFiber
  let A := operator g hu r 1
  have h := B.hasStrictFDerivAt_of_bilinear
    ((ContinuousLinearMap.fst ℝ (GraphHilbert.Space A) ℝ).hasStrictFDerivAt (x := 0))
    ((ContinuousLinearMap.fst ℝ (GraphHilbert.Space A) ℝ).hasStrictFDerivAt (x := 0))
  have q : HasStrictFDerivAt (𝕜 := ℝ) (fun z : GraphHilbert.Space A × ℝ => B z.1 z.1) 0 0 := by
    simpa using h
  change HasStrictFDerivAt (⇑(parameterOperator g hu r) + (fun z : GraphHilbert.Space A × ℝ => B z.1 z.1)) _ _
  simpa only [add_zero] using (parameterOperator g hu r).hasStrictFDerivAt.add q

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
