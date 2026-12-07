-- Adapted from this LOT tree, o070/x0183 at fb27250, BasedSpinorBound.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, BasedSpinorBound.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, BasedSpinorBound.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombPeriodFlow
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticGauge

/-! # An a priori spinor bound for the physical based scalar equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedHessian (kernelTest kernelTest_action)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open SpectralBands HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "S" => onSmooth g scalarBlock

/-- Removing the reference kernel from a scalar changes its spatial value
by a constant. In particular its spatial derivative is unchanged. -/
theorem based_scalar_constant (z : Domain g) : ∃ k : ℝ, ∀ x,
    (field g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) x).2.2 = (field g z x).2.2-k := by
  let w := kernelTest g h₀ 0 1 (smoothAsLp g (S z))
  have ker : referenceHessian g (abelianPart g w) = 0 := by
    rw [← reference_abelian_part g h w,show A w = 0 from kernelTest_action g h₀ 0 1 _,map_zero]
  obtain ⟨_,k,hk⟩ := reference_kernel_fields g ker
  refine ⟨k,fun x => ?_⟩
  change (field g z x).2.2-(field g w x).2.2 = _
  exact congrArg ((field g z x).2.2 - ·) (hk x).2

theorem based_scalar_gradient (z : Domain g) (j : Fin 3) (x : M) :
    g.frame.deriv j (fun y => (field g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) y).2.2) x =
      g.frame.deriv j (fun y => (field g z y).2.2) x := by
  obtain ⟨k,eq⟩ := based_scalar_constant g h z
  rw [funext eq]
  have hz := (gaugePart.contDiff.contMDiff.comp (field_smooth g z)).mdifferentiable (by simp) x
  have e := hz.hasMFDerivAt.sub (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) k x)
  change (mfderiv I 𝓘(ℝ) (fun y => (field g z y).2.2-k) x) _ = _
  rw [show mfderiv I 𝓘(ℝ) (fun y => (field g z y).2.2-k) x = _ from e.mfderiv]
  change _ - (0:ℝ) = _
  exact sub_zero _

omit [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] [ConnectedSpace M] in
private theorem affine_curl (v : Domain g) (x : M) (j : Fin 3) :
    g.frame.curl (fun y => g.frame.components h y+(field g v y).1) x j =
      g.frame.curl (g.frame.components h) x j + g.frame.curl (fun y => (field g v y).1) x j := by
  let := FiniteDimensional.completeSpace ℝ E
  let B (y : M) := (field g v y).1
  have hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B := formPart.contDiff.contMDiff.comp (field_smooth g v)
  let P := ContactSpinConnection.oneFormOfComponents g.frame B (contMDiff_pi_module_iff.mp hB)
  have eq : g.frame.components P = B := ContactSpinConnection.components_oneFormOfComponents ..
  have sum : g.frame.components (h+(1:ℝ) • P) = fun y => g.frame.components h y+B y := by
    funext y i
    change g.frame.components h y i + 1*(g.frame.components P y i) = _
    rw [eq,one_mul]
    rfl
  simpa only [sum,eq,one_mul] using curl_add_smul (f := g.frame) h P 1 x j

/-- Any entire smooth based Coulomb path has a common spinor cap depending
only on the magnetic force bound and the background. -/
theorem based_spinor_bound (D : ℝ) : ∃ cap : ℝ, ∀ (u z β : ℝ → Domain g),
    TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) →
    TimePath.Smooth I (fun p : ℝ × M => (field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z p.1))) p.2).2.2) →
    (∀ t x, (field g (u t) x).2.2 = 0) → (∀ t x, (field g (β t) x).2.1 = 0) →
    (∀ t x, ∑ j, |(field g (β t) x).1 j| ≤ D) →
    (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (β t) x) t) →
    ∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ cap := by
  obtain ⟨cap,estimate⟩ := Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticGauge.coulomb_bound g h D
  refine ⟨cap,?_⟩
  intro u z β hu hz scalar pure force ode
  let B (p : ℝ × M) := g.frame.components h p.2+(field g (u p.1) p.2).1
  let ψ (p : ℝ × M) := (field g (u p.1) p.2).2.1
  let ζ (p : ℝ × M) := (field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z p.1))) p.2).2.2
  have hh : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components h) := contMDiff_pi_module_iff.mpr
    fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j)
  have col (t : ℝ) (x : M) : field g (A (S (z t))) x =
      (fun j => -g.frame.deriv j (fun y => (field g (z t) y).2.2) x,0,0) := by
    rw [reference_scalar_column]
    exact Submission.Obl.Weinstein__irreducibleActionHalfArcs.scalar_hessian g
      (u := referenceConfig a) (fun y => (field g (z t) y).2.2) x
  apply estimate (fun t x => (field g (β t) x).1) B ψ ζ force
    ((hh.comp contMDiff_snd).add (formPart.contDiff.contMDiff.comp hu)) (spinPart.contDiff.contMDiff.comp hu) hz
  · intro t x j
    have d := ((((ContinuousLinearMap.proj j).comp formPart).hasFDerivAt.comp_hasDerivAt t (ode t x)).const_add
      (g.frame.components h x j)).deriv
    change deriv (fun s => B (s,x) j) t = (basedVelocity g h (u t) (z t) (β t) x).1 j at d
    rw [d,basedVelocity,col,CoulombAction.reference_rows,quadratic_rows]
    dsimp only [B,ψ,ζ]
    rw [affine_curl,based_scalar_gradient,funext (scalar t)]
    simp only [Frame.deriv,mfderiv_const]
    simp only [Prod.fst_neg,Prod.fst_add,Pi.neg_apply,Pi.add_apply,Pi.zero_apply,zero_apply]
    let a₁ := g.frame.curl (fun y => (field g (u t) y).1) x j
    let a₂ := g.frame.curl (g.frame.components h) x j
    let m := moment j (field g (u t) x).2.1
    let f := (field g (β t) x).1 j
    let dz := g.frame.deriv j (fun y => (field g (z t) y).2.2) x
    change -(a₁-0+(-m/2+f)+ -dz+0) = -(a₂+a₁)+m/2-f+a₂+dz
    ring
  · intro t x
    have d := spinPart.hasFDerivAt.comp_hasDerivAt t (ode t x)
    apply d.congr_deriv
    change (basedVelocity g h (u t) (z t) (β t) x).2.1 = -g.frame.dirac _ _ x - _ • _
    have coupled := twisted_dirac_row g h (u t) x
    change (field g (A (u t)) x).2.1+(field g (quadraticDomain g (u t)) x).2.1 = _ at coupled
    rw [scalar] at coupled
    simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero] at coupled
    dsimp only [basedVelocity]
    change -((field g (A (u t)) x).2.1+((field g (quadraticDomain g (u t)) x).2.1+(field g (β t) x).2.1)+
      (field g (A (S (z t))) x).2.1+ζ (t,x) • (Complex.I • ψ (t,x))) = _
    rw [pure,col,add_zero,add_zero,coupled]
    rw [mul_comm Complex.I,mul_smul]
    let dir := g.frame.dirac (fun y => B (t,y)) (fun y => ψ (t,y)) x
    change -(dir + ζ (t,x) • (Complex.I • ψ (t,x))) = -dir - ζ (t,x) • (Complex.I • ψ (t,x))
    abel

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
