-- Adapted from this LOT tree, o070/x0183 at fb27250, TwistedMagneticFlow.lean.
-- Adapted from this LOT tree, o060/x0157 at 13dd7de, TwistedMagneticFlow.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.BasedSpinorBound
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothIteration

/-! # Translating an interpolated Dirac flow to the fixed-background magnetic equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open SpectralBands HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "S" => onSmooth g scalarBlock
local notation "Q" => testProduct g quadraticVariation

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
private theorem zero_spin_product (d w : Domain g) (hd : ∀ x, (field g d x).2.1 = 0) :
    Q d w = 0 := by
  apply field_injective g
  funext x
  change fiberEquiv.symm (quadraticFiber (field g d x) (field g w x)) = 0
  rw [quadraticFiber_apply,fiberEquiv.symm_apply_apply,hd]
  simp [←cliffL_apply,realPair]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- The interpolation between connections is exactly the linear cross term
of the monopole quadratic after translation by a connection column. -/
theorem quadratic_translate (d u : Domain g) (hd : ∀ x, (field g d x).2.1 = 0) (b : ℝ) :
    quadraticDomain g (u+b • d) = quadraticDomain g u + b • Q u d := by
  change Q (u+b • d) (u+b • d) = Q u u + b • Q u d
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,zero_spin_product g d _ hd,
    smul_zero,add_zero]

theorem translated_velocity (d u z β : Domain g) (hd : ∀ x, (field g d x).2.1 = 0)
    (b v : ℝ) (x : M) :
    basedVelocity g h (u+b • d) z (β-b • A d-v • d) x =
      basedVelocity g h u z (b • Q u d+β) x + v • field g d x := by
  let Z := (field g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) x).2.2
  have sp : (field g (u+b • d) x).2.1 = (field g u x).2.1 := by
    change (field g u x).2.1 + b • (field g d x).2.1 = _
    rw [hd,smul_zero,add_zero]
  rw [basedVelocity,basedVelocity,sp,quadratic_translate g d u hd b]
  simp only [map_add,map_sub,map_smul]
  change -((field g (A u) x+b • field g (A d) x)+
    ((field g (quadraticDomain g u) x+b • field g (Q u d) x)+
      (field g β x-b • field g (A d) x-v • field g d x))+field g (A (S z)) x+
    (0,Z • (Complex.I • (field g u x).2.1),0)) =
    -(field g (A u) x+(field g (quadraticDomain g u) x+(b • field g (Q u d) x+field g β x))+
      field g (A (S z)) x+(0,Z • (Complex.I • (field g u x).2.1),0))+v • field g d x
  abel

theorem translate_twisted_flow (d : Domain g) (hd : ∀ x, (field g d x).2.1 = 0)
    (u z β : ℝ → Domain g) {α : ℝ → ℝ} (hα : Differentiable ℝ α)
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x)
      (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) :
    ∀ t x, HasDerivAt (fun s => field g (u s+α s • d) x)
      (basedVelocity g h (u t+α t • d) (z t) (β t-α t • A d-deriv α t • d) x) t := by
  intro t x
  rw [translated_velocity g h d _ _ _ hd]
  exact (ode t x).add ((hα t).hasDerivAt.smul_const (field g d x))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BorelSpace M] in
private theorem form_row_bound (d : Domain g) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ∑ j, |(field g d x).1 j| ≤ D := by
  let f (x : M) := ∑ j, |(field g d x).1 j|
  have cf : Continuous f := continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_fst.comp (field_smooth g d).continuous)).abs
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max D 0,le_max_right ..,fun x => ?_⟩
  have nonneg : 0 ≤ f x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  simpa only [Real.norm_eq_abs,abs_of_nonneg nonneg] using (hD x (Set.mem_univ x)).trans (le_max_left D 0)

/-- One magnetic-force budget controls spinors for all entire ramps with the
given suprema for the interpolating coefficient and its first derivative. -/
theorem twisted_spinor_bound [ConnectedSpace M] (d : Domain g)
    (hd : ∀ x, (field g d x).2.1 = 0) (sc : ∀ x, (field g d x).2.2 = 0) (D H₀ H₁ : ℝ) :
    ∃ cap : ℝ, ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ), ContDiff ℝ ∞ α →
      (∀ t, |α t| ≤ H₀) → (∀ t, |deriv α t| ≤ H₁) →
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) →
      TimePath.Smooth I (fun p : ℝ × M => (field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z p.1))) p.2).2.2) →
      (∀ t x, (field g (u t) x).2.2 = 0) → (∀ t x, (field g (β t) x).2.1 = 0) →
      (∀ t x, ∑ j, |(field g (β t) x).1 j| ≤ D) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x)
        (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) →
      ∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ cap := by
  obtain ⟨C,hC,bd⟩ := form_row_bound g d
  obtain ⟨C',hC',ba⟩ := form_row_bound g (A d)
  obtain ⟨cap,est⟩ := based_spinor_bound g h (D+H₀*C'+H₁*C)
  refine ⟨cap,?_⟩
  intro u z β α hα bα dv hu hz su pure bound ode
  let U (t : ℝ) := u t+α t • d
  let p (t : ℝ) := β t-α t • A d-deriv α t • d
  have sp (t : ℝ) (x : M) : (field g (U t) x).2.1 = (field g (u t) x).2.1 := by
    change (field g (u t) x).2.1 + α t • (field g d x).2.1 = _
    rw [hd,smul_zero,add_zero]
  have ad (x : M) : (field g (A d) x).2.1 = 0 := by
    rw [CoulombAction.reference_rows,funext hd]
    exact (reference_solves g h).2.2.1 x
  have b (t : ℝ) (x : M) : ∑ j, |(field g (p t) x).1 j| ≤ D+H₀*C'+H₁*C := by
    let f (v : Domain g) (i : Fin 3) := (field g v x).1 i
    change ∑ j, |f (β t) j-α t*f (A d) j-deriv α t*f d j| ≤ _
    calc
      _ ≤ ∑ j, (|f (β t) j|+|α t| * |f (A d) j|+|deriv α t| * |f d j|) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [abs_mul] using (abs_sub (f (β t) j-α t*f (A d) j) (deriv α t*f d j)).trans (add_le_add_left
          (abs_sub (f (β t) j) (α t*f (A d) j)) _)
      _ = (∑ j, |f (β t) j|)+|α t| * (∑ j, |f (A d) j|)+|deriv α t| * (∑ j, |f d j|) := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add (add_le_add (bound t x) (mul_le_mul (bα t) (ba x)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (bα t))))
        (mul_le_mul (dv t) (bd x) (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (dv t)))
  have cs : TimePath.Smooth I (fun q : ℝ × M => field g (U q.1) q.2) :=
    hu.add ((hα.contMDiff.comp contMDiff_fst).smul ((field_smooth g d).comp contMDiff_snd))
  have res := est U z p cs hz (fun t x => by
      change (field g (u t) x).2.2+α t*(field g d x).2.2 = 0
      rw [su,sc,mul_zero,add_zero]) (fun t x => by
      change (field g (β t) x).2.1-α t • (field g (A d) x).2.1-deriv α t • (field g d x).2.1 = 0
      rw [pure,ad,hd,smul_zero,smul_zero,sub_zero,sub_zero]) b
    (translate_twisted_flow g h d hd u z β (hα.differentiable (by simp)) ode)
  simpa only [sp] using res

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
