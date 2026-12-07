-- Adapted from this LOT tree, o060/x0157 at 0451a09, CoulombPeriodFlow.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.SmoothCoulombSlab
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.PeriodAction

/-! # Static period gauges for the based spatial Coulomb flow -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open ActionConfinement MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "S" => onSmooth g scalarBlock

/-- The time derivative transforms by the linear part of a static gauge. -/
def phaseTangent (q : ℂ) : Variation →L[ℝ] Variation :=
  (ContinuousLinearMap.id ℝ _).prodMap
    (((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)) q).prodMap (ContinuousLinearMap.id ℝ ℝ))

/-- The twisted reference agrees with the original abelian operator. -/
theorem reference_abelian_part [ConnectedSpace M] (v : Domain g) :
    abelianPart g (A v) = referenceHessian g (abelianPart g v) := by
  rw [← abelianPart_commutes]
  apply field_injective g
  funext x
  change ((field g (A v) x).1,0,(field g (A v) x).2.2) =
    ((field g (referenceHessian g v) x).1,0,(field g (referenceHessian g v) x).2.2)
  rw [CoulombAction.reference_rows,referenceHessian_blocks]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
private theorem abelian_shift (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (u : Domain g) : abelianPart g (periodShift g p hq u) = abelianPart g u-harmonicDomain g p := by
  apply field_injective g
  funext x
  change ((field g (periodShift g p hq u) x).1,(0:Spinor),(field g (periodShift g p hq u) x).2.2) =
    ((field g u x).1-p.val x,0-0,(field g u x).2.2-0)
  rw [periodShift_rows]
  simp

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- The nonlinear Dirac row includes the full background and scalar. -/
theorem twisted_dirac_row (u : Domain g) (x : M) :
    (field g (A u+quadraticDomain g u) x).2.1 =
      g.frame.dirac (fun y j => g.frame.components h y j+(field g u y).1 j)
        (fun y => (field g u y).2.1) x + (Complex.I*((field g u x).2.2:ℂ)) • (field g u x).2.1 := by
  change (field g (A u) x).2.1+(field g (quadraticDomain g u) x).2.1 = _
  rw [CoulombAction.reference_rows,quadratic_rows]
  have twist := frame_dirac_perturb g.frame (g.frame.components h) (fun y => (field g u y).1)
    (fun y => (field g u y).2.1) 1 x
  simp only [one_mul,one_smul] at twist
  rw [twist]
  abel_nf

variable [ConnectedSpace M]

/-- The full nonlinear monopole source with background h is equivariant
under period translation, even away from an equilibrium. -/
theorem period_source (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) (u : Domain g) (x : M) :
    let w := periodShift g p hq u
    phaseTangent (q x) (field g (A u+quadraticDomain g u) x) =
      field g (A w+quadraticDomain g w) x := by
  intro w
  have same : abelianPart g (A w) = abelianPart g (A u) := by
    rw [reference_abelian_part,reference_abelian_part,show abelianPart g w = _ from abelian_shift g p hq u,
      map_sub,referenceHessian_harmonic,sub_zero]
  have conn := congrArg (fun v : Domain g => (field g v x).1) same
  have sc := congrArg (fun v : Domain g => (field g v x).2.2) same
  change (field g (A w) x).1 = (field g (A u) x).1 at conn
  change (field g (A w) x).2.2 = (field g (A u) x).2.2 at sc
  have spin : (field g w x).2.1 = q x • (field g u x).2.1 :=
    congrArg (fun v : Variation => v.2.1) (periodShift_rows g p hq u x)
  have z : (field g w x).2.2 = (field g u x).2.2 := by
    change (field g (periodShift g p hq u) x).2.2 = _
    rw [periodShift_rows]
  apply Prod.ext
  · change (field g (A u) x).1+(field g (quadraticDomain g u) x).1 =
      (field g (A w) x).1+(field g (quadraticDomain g w) x).1
    rw [conn,quadratic_rows,quadratic_rows,spin]
    simp only [moment_unit_phase (unit x)]
  · apply Prod.ext
    · change q x • (field g (A u+quadraticDomain g u) x).2.1 = (field g (A w+quadraticDomain g w) x).2.1
      rw [twisted_dirac_row,twisted_dirac_row,period_dirac g h p hq dq u x,spin,z,smul_add,smul_comm (q x)]
    · change (field g (A u) x).2.2+(field g (quadraticDomain g u) x).2.2 =
        (field g (A w) x).2.2+(field g (quadraticDomain g w) x).2.2
      rw [sc,quadratic_rows,quadratic_rows]

/-- Pointwise velocity of the spatial equation with external field β and
the based spinor phase of the actual scalar column. -/
def basedVelocity (u z β : Domain g) (x : M) : Variation :=
  -(field g (A u) x+(field g (quadraticDomain g u) x+field g β x)+field g (A (S z)) x+
    (0,(field g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) x).2.2 • (Complex.I • (field g u x).2.1),0))

/-- The same scalar and pure connection force drive the period-shifted path.
This holds for arbitrary size of the nonlinear correction. -/
theorem period_velocity (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) (u z β : Domain g)
    (pure : ∀ x, (field g β x).2.1 = 0) (x : M) :
    phaseTangent (q x) (basedVelocity g h u z β x) = basedVelocity g h (periodShift g p hq u) z β x := by
  let w := periodShift g p hq u
  let U := phaseTangent (q x)
  have ext : U (field g β x) = field g β x := by
    refine Prod.ext (by rfl) (Prod.ext ?_ (by rfl))
    change q x • (field g β x).2.1 = (field g β x).2.1
    rw [pure,smul_zero]
  have col : U (field g (A (S z)) x) = field g (A (S z)) x := by
    rw [reference_scalar_column]
    have rows := Submission.Obl.Weinstein__irreducibleActionHalfArcs.scalar_hessian g
      (u := referenceConfig a) (fun y => (field g z y).2.2) x
    change field g (referenceHessian g (S z)) x = _ at rows
    rw [rows]
    refine Prod.ext (by rfl) (Prod.ext ?_ (by rfl))
    change q x • (0:Spinor) = 0
    exact smul_zero _
  let ζ := (field g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) x).2.2
  have phase : U (0,ζ • (Complex.I • (field g u x).2.1),0) =
      (0,ζ • (Complex.I • (field g w x).2.1),0) := by
    refine Prod.ext (by rfl) (Prod.ext ?_ (by rfl))
    change q x • (ζ • (Complex.I • (field g u x).2.1)) = _
    rw [show (field g w x).2.1 = _ from congrArg (fun v : Variation => v.2.1) (periodShift_rows g p hq u x),
      smul_comm (q x) ζ,smul_comm (q x) Complex.I]
  have eq : ∀ v, basedVelocity g h v z β x =
      -(field g (A v+quadraticDomain g v) x+field g β x+field g (A (S z)) x+
        (0,ζ • (Complex.I • (field g v x).2.1),0)) := by
    intro v
    simp only [basedVelocity,map_add,Pi.add_apply,ζ,add_assoc]
  change U (basedVelocity g h u z β x) = basedVelocity g h w z β x
  rw [eq,eq,map_neg,map_add,map_add,map_add,ext,col,phase,show U (field g (A u+quadraticDomain g u) x) =
    field g (A w+quadraticDomain g w) x from period_source g h p hq unit dq u x]

/-- Differentiation of the affine, time-independent action of a period gauge. -/
theorem period_differential (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (u : ℝ → Domain g) (t : ℝ) (x : M) {v : Variation}
    (vel : HasDerivAt (fun s => field g (u s) x) v t) :
    HasDerivAt (fun s => field g (periodShift g p hq (u s)) x) (phaseTangent (q x) v) t := by
  let U := phaseTangent (q x)
  have d := (U.hasFDerivAt.comp_hasDerivAt t vel).sub_const ((p.val x,0,0):Variation)
  have row (s : ℝ) : U (field g (u s) x) - (p.val x,0,0) = field g (periodShift g p hq (u s)) x := by
    rw [periodShift_rows]
    change ((field g (u s) x).1-p.val x, (q x • (field g (u s) x).2.1)-0, (field g (u s) x).2.2-0) = _
    simp
  have e : (fun s => U (field g (u s) x)-(p.val x,0,0)) = _ := funext row
  rw [← e]
  exact d

/-- Spatial period gauges preserve the full time-dependent equation. -/
theorem period_flow (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) (u z β : ℝ → Domain g)
    (pure : ∀ t x, (field g (β t) x).2.1 = 0)
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (β t) x) t)
    (t : ℝ) (x : M) : HasDerivAt (fun s => field g (periodShift g p hq (u s)) x)
      (basedVelocity g h (periodShift g p hq (u t)) (z t) (β t) x) t := by
  rw [← period_velocity g h p hq unit dq (u t) (z t) (β t) (pure t) x]
  exact period_differential g p hq u t x (ode t x)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
