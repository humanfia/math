import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.WallLimitForcing
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedLimitConfinement
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.ReferenceGraphChange

/-! # Common action and interior bounds for all coupled limiting wall trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock onMeasured)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open CorrectedInterior SpatialFiberMaps Set Filter UniformSpace MorseIndex MeasureTheory
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A" => operator g g₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "L" => graphL4 g g₀ 0 1
local notation "J" => graphValue g g₀ 0 1
local notation "T" => graphAction g g₀ 0 1
local notation "B" => exactProjection g
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "P" => extendedSpatialProjection D S F
local notation "Eₙ" => finiteExactProjection g
local notation "W" => Lp Variation 4 g.vol

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Ω" => LinearMap.range (harmonicDomain g)
local notation "Q" => graphBilinear g g₀ 0 1 quadraticFiber
local notation "d₀" => connectionColumn g h

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have eq : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun t : ℝ≥0 => (t:ℝ≥0∞)) eq

local instance : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

/-- Evaluate the two physical actions on the same unnormalized spatial graph. -/
def mixedGraphAction (θ r : ℝ) (x : X) : ℝ :=
  (1-θ)*CoulombAction.action g g₀ 0 r x+
    θ*CoulombAction.action g (reference_solves g h).1 0 r (referenceGraphChange g h x)

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

set_option maxHeartbeats 1300000 in
/-- The action cap and harmonic margin precede all wall choices. Once a wall is fixed
the raw graph radius can be chosen uniformly over all limiting trajectories. -/
theorem uniform_wall_confinement (r₀ r₁ a₁ : ℝ≥0) :
    ∃ C₀ ≥ (0:ℝ), ∃ Δ : ℝ≥0, ∀ {amp U κ : ℝ}, 5 ≤ amp → 0 ≤ κ → 4*κ ≤ 1 → 5*amp*κ+4*κ*Δ ≤ 1 →
      ∀ p : HarmonicWall.Transition amp U κ, ∃ R ≥ (0:ℝ),
      ∀ (q : C(ℝ,WallProfileSpace Ω)) (v : C(ℝ,X)), WallClockBounds g q r₀ r₁ a₁ →
      WallGraphSolution g h p q v → (∃ b : ℝ, ∀ t, ‖v t‖ ≤ b) →
      (∀ t, (q t).2.2 ∈ Icc (-2:ℝ) 2) →
      LipschitzWith Δ (fun t => HarmonicPenalty.height (q t).2.1) ∧
      (∀ t, (q t).2.2 ∈ Ioo (-2:ℝ) 2 ∧ HarmonicPenalty.height (q t).2.1 < p.outer+Δ ∧ ‖v t‖ ≤ R) ∧
      ∀ (t θ r : ℝ), θ ∈ Icc (0:ℝ) 1 → |r| ≤ r₀ → |mixedGraphAction g h θ r (v t)| ≤ C₀ := by
  obtain ⟨mag,hmag,fieldBound⟩ := wall_field_bounds g r₀ 2
  let size := r₀*‖couplingTest g‖₊+2
  have hd (x : M) : (field g d₀ x).2.1 = 0 := rfl
  obtain ⟨s₀,spinEstimate⟩ := twisted_spinor_bound g 0 d₀ hd (fun _ => rfl) mag 1 a₁
  obtain ⟨Δ,timeEstimate⟩ := twisted_harmonic_time_bounds g 0 d₀ s₀ size 1
  let speed := r₁*‖couplingTest g‖₊ + (3+2*(2*Δ))
  obtain ⟨rp,hrp,_,_,period⟩ := twisted_period_confinement g 0 d₀ hd s₀ size speed 1 a₁ r₀
  obtain ⟨cap,hcap,work⟩ := mixed_action_bound g h r₀ ⟨rp,hrp⟩
  refine ⟨cap,hcap,Δ,?_⟩
  intro amp inner κ hA hκ small sizeDeriv p
  let harmonic := (p.outer+(Δ:ℝ)).toNNReal
  obtain ⟨radius,hRadius,raw⟩ := twisted_raw_graph g 0 d₀ s₀ size speed 1 a₁ harmonic
  refine ⟨radius,hRadius,?_⟩
  intro q v clock sol initial strip
  let ζ (t : ℝ) := (q t).2.2
  let α (t : ℝ) := (q t).1.1
  let r (t : ℝ) := (q t).1.2.1
  let μ (t : ℝ) := (q t).1.2.2
  let b (t : ℝ) := harmonicRead g (J (v t))
  let c₀ (t : ℝ) := μ t+(ζ t+2)*deriv p.k (HarmonicPenalty.height (b t))
  let β (t : ℝ) := limitWallField g p (q t) (v t)
  have coeff (t : ℝ) : |c₀ t| ≤ (2:ℝ≥0) := by
    apply (abs_add_le ..).trans
    have dk := p.slope (HarmonicPenalty.height (b t))
    have corr : |(ζ t+2)*deriv p.k (HarmonicPenalty.height (b t))| ≤ 1 := HarmonicWall.force_bound (strip t)
      (by rw [abs_of_nonneg dk.1]; linarith only [dk.2,small])
    change _ ≤ (2:ℝ)
    linarith only [clock.penalty_size t,corr]
  have fb (t : ℝ) := fieldBound (r t) (c₀ t) (b t) (clock.coupling_size t) (coeff t)
  have magSize (t : ℝ) : ‖β t‖ ≤ size := (fb t).1
  have pure (t : ℝ) (x : M) : (field g (β t) x).2.1 = 0 := (fb t).2.1 x
  obtain ⟨u,z,vu,cu,_,cs,row,ode⟩ := WallGraphSolution.realize g h p sol clock.twist_smooth clock.coupling_smooth clock.penalty_smooth
  have div (t : ℝ) := divergence_of_action_row g 0 (u t) (by rw [vu]; exact (sol.rows t).2)
  have da (t : ℝ) : |deriv α t| ≤ (a₁:ℝ) := by
    simpa only [Real.norm_eq_abs] using ((clock.twist_smooth.differentiable (by simp) t).hasDerivAt.le_of_lipschitz clock.twist_lip)
  have spin := spinEstimate u z β α clock.twist_smooth clock.twist_size da cu cs row pure (fun t => (fb t).2.2) ode
  have ht := timeEstimate u z β α cu magSize clock.twist_size row div spin ode
  have link (t : ℝ) : (b t).val = harmonicCoordinate g (u t) := by
    dsimp only [b]
    rw [←vu]
    exact harmonicRead_graph g _
  have joint := (coupled_wall_lifts g 0 (D).resolution d₀ (harmonicRead g) (Ω).subtype p
    clock.twist_smooth clock.coupling_smooth clock.penalty_smooth v.continuous sol.scalar sol.spatial).1
  have sb : ContDiff ℝ ∞ (fun t => (b t).val) :=
    (Ω).subtypeL.contDiff.comp ((harmonicRead g).contDiff.comp ((J).contDiff.comp (contDiff_fst.comp joint)))
  have lb : LipschitzWith Δ (fun t => (b t).val) := (funext link).symm ▸ ht.1
  have hpos : 0 ≤ amp := by linarith
  have radial := (HarmonicWall.radial_multiplier p hpos hκ ζ μ (fun t => (b t).val) Δ 2 1 sb lb
    clock.penalty_smooth clock.penalty_lip clock.penalty_size strip sol.scalar).2
  have lc : LipschitzWith 3 c₀ := radial.weaken (by change 2+(5*amp*κ+4*κ*Δ) ≤ (3:ℝ); linarith only [sizeDeriv])
  have cov (t : ℝ) : β t = r t • couplingTest g + c₀ t • HarmonicPenalty.force (harmonicCoordinate g (u t)) := by
    rw [←link t]
    rfl
  have lβ : LipschitzWith speed (fun t => smoothAsLp g (β t)) := by
    simp only [cov]
    exact magnetic_columns_lipschitz g clock.coupling_lip ((ht.2 c₀ 3 2 lc coeff))
  have individ : ∃ b' : ℝ, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ b' := by
    obtain ⟨initial,bound⟩ := initial
    refine ⟨initial,fun t => ⟨0,map_zero _,?_⟩⟩
    rw [sub_zero]
    apply (abelianPart_norm_le g _).trans (le_trans ?_ (bound t))
    rw [←vu t]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,Completion.norm_coe]
    linarith only [sq_nonneg ‖GraphHilbert.action (operator g g₀ 0 1) (K (u t))‖]
  have lh : LipschitzWith Δ (fun t => HarmonicPenalty.height (b t)) := by
    change LipschitzWith Δ (HarmonicPenalty.height ∘ fun t => (b t).val)
    simpa only [one_mul] using harmonic_height_lipschitz.comp lb
  have measured (t : ℝ) : (q t).2.1 = b t := sol.read t
  have confined (t : ℝ) := HarmonicWall.interior_of_entire hA Δ.coe_nonneg (fun t => (p.range _).1)
    (fun t => p.outer_eq (HarmonicPenalty.height (b t))) (fun t s => lh.dist_le_mul t s) strip sol.scalar t
  refine ⟨?_,fun t => ?_,fun t θ s hs hr => ?_⟩
  · simpa only [measured] using lh
  · refine ⟨(confined t).1,by rw [measured]; exact (confined t).2,?_⟩
    have hh : ‖harmonicCoordinate g (u t)‖ ≤ harmonic := by
      rw [←link]
      exact (HarmonicPenalty.norm_le_height (b t)).trans ((confined t).2.le.trans (Real.le_coe_toNNReal _))
    rw [←vu]
    exact raw u z β α cu lβ magSize clock.twist_lip clock.twist_size row div spin ode individ t hh
  · obtain ⟨k,f,hf,unit,df,bound,_⟩ := period u z β α cu lβ magSize clock.twist_lip clock.twist_size pure row div spin ode individ t
    change |(1-θ)*CoulombAction.action g g₀ 0 s (v t)+θ*CoulombAction.action g _ 0 s (referenceGraphChange g h (v t))| ≤ cap
    rw [←vu,referenceGraphChange_test]
    exact work s θ k.val hf unit df (u t) (row t) hr hs.1 hs.2 bound

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
