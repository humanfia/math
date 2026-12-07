-- Adapted from this LOT tree, o060/x0157 at 31e04a5, TwistedPeriod.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedConfinement

/-! # Period covariance and absolute action bounds during Dirac interpolation -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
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
local notation "S₀" => onSmooth g scalarBlock

local notation "Q" => testProduct g quadraticVariation

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- A fixed connection column is unchanged by the tangent action of a
period, so its translation commutes with the affine period action. -/
theorem period_translate (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (u d : Domain g) (hd : ∀ x, (field g d x).2.1 = 0) (b : ℝ) :
    periodShift g p hq (u+b • d) = periodShift g p hq u+b • d := by
  apply field_injective g
  funext x
  change field g (periodShift g p hq (u+b • d)) x = field g (periodShift g p hq u) x+b • field g d x
  rw [periodShift_rows,periodShift_rows]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (field g u x).1+b • (field g d x).1-p.val x = (field g u x).1-p.val x+b • (field g d x).1
    abel
  · change q x • ((field g u x).2.1+b • (field g d x).2.1) = q x • (field g u x).2.1+b • (field g d x).2.1
    rw [hd,smul_zero,add_zero,add_zero]
  · rfl

variable [ConnectedSpace M]

theorem period_twisted_velocity (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x)
    (d u z β : Domain g) (hd : ∀ x, (field g d x).2.1 = 0) (b : ℝ)
    (pure : ∀ x, (field g β x).2.1 = 0) (x : M) :
    phaseTangent (q x) (basedVelocity g h u z (b • Q u d+β) x) =
      basedVelocity g h (periodShift g p hq u) z (b • Q (periodShift g p hq u) d+β) x := by
  have tr (v : Domain g) : basedVelocity g h (v+b • d) z (β-b • A d) x =
      basedVelocity g h v z (b • Q v d+β) x := by
    simpa only [zero_smul,sub_zero,add_zero] using translated_velocity g h d v z β hd b 0 x
  have cp (y : M) : (field g (β-b • A d) y).2.1 = 0 := by
    change (field g β y).2.1-b • (field g (A d) y).2.1 = 0
    have ad : (field g (A d) y).2.1 = 0 := by
      rw [CoulombAction.reference_rows,funext hd]
      exact (reference_solves g h).2.2.1 y
    rw [pure,ad,smul_zero,sub_zero]
  have cov := period_velocity g h p hq unit dq (u+b • d) z (β-b • A d) cp x
  rwa [tr,period_translate g p hq u d hd b,tr] at cov

variable [Fact (Module.finrank ℝ E = 3)]

/-- Uniform absolute action at every time, including times when the harmonic
coordinate is far from the central lift. The bounding graph radius applies
in a genuine period gauge with its actual gauge phase. -/
theorem twisted_period_confinement (d : Domain g) (hd : ∀ x, (field g d x).2.1 = 0)
    (S : ℝ) (K D H₀ H₁ L : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ),
      TimePath.Smooth I (fun w : ℝ × M => field g (u w.1) w.2) →
      LipschitzWith D (fun t => smoothAsLp g (β t)) → (∀ t, ‖β t‖ ≤ K) →
      LipschitzWith H₁ α → (∀ t, |α t| ≤ H₀) → (∀ t x, (field g (β t) x).2.1 = 0) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) →
      (∃ b, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ b) →
      ∀ t, ∃ (p : periodLattice g) (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
        (∀ x, q x * star (q x) = 1) ∧ (∀ j x, g.frame.deriv j q x = Complex.I*(p.val.val x j:ℂ)*q x) ∧
          ‖G (periodShift g p.val hq (u t))‖ ≤ R ∧
            ∀ s : ℝ, |s| ≤ L → |CoulombAction.action g h₀ 0 s (G (u t))| ≤ C := by
  obtain ⟨B,hB,near⟩ := twisted_normalization g h d S K H₀
  let M₀ : ℝ≥0 := ⟨max B K,hB.trans (le_max_left ..)⟩
  let S₁ : ℝ≥0 := ⟨Real.sqrt S,Real.sqrt_nonneg _⟩
  obtain ⟨R,graph⟩ := pointwise_twisted_graph_bound g h d S₁ M₀ D H₀ H₁
  let R₁ : ℝ≥0 := ⟨max R 0,le_max_right ..⟩
  obtain ⟨C,hC,action⟩ := action_bound g h L R₁
  refine ⟨R₁,R₁.coe_nonneg,C,hC,?_⟩
  intro u z β α hu lp bp la ba pure scalar div spin ode individual t
  obtain ⟨p,q,hq,unit,dq,slab⟩ := near u z β α hu bp ba scalar div spin ode individual t
  let w (s : ℝ) := periodShift g p.val hq (u s)
  have sw (s : ℝ) (x : M) : (field g (w s) x).2.2 = 0 := by
    dsimp only [w]; rw [periodShift_rows]; exact scalar s x
  have dw (s : ℝ) (x : M) : g.frame.divergence (fun y => (field g (w s) y).1) x = 0 := by
    have e := congrArg (fun v : Variation => v.2.2) (period_source g h p.val hq unit dq (u s) x)
    change (field g (A (u s)) x).2.2+(field g (quadraticDomain g (u s)) x).2.2 =
      (field g (A (w s)) x).2.2+(field g (quadraticDomain g (w s)) x).2.2 at e
    rw [quadratic_rows,quadratic_rows,CoulombAction.reference_rows,CoulombAction.reference_rows] at e
    simpa only [div,add_zero] using e.symm
  have vel (s : ℝ) (x : M) : HasDerivAt (fun t => field g (w t) x)
      (basedVelocity g h (w s) (z s) (α s • Q (w s) d+β s) x) s := by
    rw [←period_twisted_velocity g h p.val hq unit dq d (u s) (z s) (β s) hd _ (pure s) x]
    exact period_differential g p.val hq u s x (ode s x)
  have size : ‖G (w t)‖ ≤ R₁ := by
    apply le_trans (graph w z β α (period_smooth g p.val hq u hu) lp la ba sw dw vel t ?_) (le_max_left ..)
    intro s hs
    refine ⟨(slab s hs).trans (le_max_left ..),(bp s).trans (le_max_right ..),?_⟩
    intro x
    apply (spin_norm_le _).trans
    dsimp only [w]
    rw [spinPair_value,periodShift_rows,realPair_unit_phase (unit x)]
    exact Real.sqrt_le_sqrt (spin s x)
  exact ⟨p,q,hq,unit,dq,size,fun s hs => action s p.val hq unit dq (u t) (scalar t) hs size⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
