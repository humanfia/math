import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.NativeWallExtraction
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.WallLimitConfinement
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CompactWallClocks

/-! # Uniform finite isolation and action bounds on cofinal native trial windows -/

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

variable {amp U κ : ℝ} (p : HarmonicWall.Transition amp U κ)

/-- The hypothesis on a single translated entire trajectory is precisely the native
spatial/scalar ODE on its graph ball and scalar strip. -/
structure NativeWallTrace (r₀ : ℝ≥0) (Bnd ε : ℝ) (n : ℕ) where
  left : Driver
  right : Driver
  left_mem : left ∈ clockBox r₀
  right_mem : right ∈ clockBox r₀
  shift : ℝ
  spatial : ℝ → C n
  scalar : ℝ → ℝ
  grad : C n → C n
  small : SmallNativeVelocity g n Bnd ε grad
  graph_bound : ∀ t, ‖K (spatial t).val‖ ≤ Bnd
  strip : ∀ t, scalar t ∈ Icc (-2:ℝ) 2
  spatial_ode : ∀ t, HasDerivAt spatial (-tangent (trialPhaseOperator g n (spatial t))
    (wallTrialGradient g h p n (movedClock left right shift t) (scalar t) (spatial t)+grad (spatial t))) t
  scalar_ode : ∀ t, HasDerivAt scalar (HarmonicWall.velocity amp (p.k (trialHeight g n (spatial t))) (scalar t)) t

def NativeWallTrace.translate {r₀ : ℝ≥0} {Bnd ε : ℝ} {n : ℕ}
    (w : NativeWallTrace g h p r₀ Bnd ε n) (s : ℝ) : NativeWallTrace g h p r₀ Bnd ε n where
  left := w.left
  right := w.right
  left_mem := w.left_mem
  right_mem := w.right_mem
  shift := s+w.shift
  spatial := fun t => w.spatial (t+s)
  scalar := fun t => w.scalar (t+s)
  grad := w.grad
  small := w.small
  graph_bound t := w.graph_bound (t+s)
  strip t := w.strip (t+s)
  spatial_ode t := by
    have de := (w.spatial_ode (t+s)).scomp t ((hasDerivAt_id t).add_const s)
    simpa only [Function.comp_def,id_eq,one_smul,movedClock,affineClock,translatedStep,ContinuousMap.coe_mk,add_assoc] using de
  scalar_ode t := by
    simpa only [Function.comp_def,id_eq,one_smul,mul_one] using (w.scalar_ode (t+s)).comp t ((hasDerivAt_id t).add_const s)

theorem continuous_mixedGraphAction : Continuous (fun w : (ℝ × ℝ) × X =>
    mixedGraphAction g h w.1.1 w.1.2 w.2) := by
  unfold mixedGraphAction CoulombAction.action GalerkinAction.energy
  fun_prop

/-- Open tests on a graph state, its scalar coordinate and the pair of parameters
at which the physical action will be evaluated. -/
def wallTests (Bnd outer C₀ : ℝ) : Set ((X × ℝ) × (ℝ × ℝ)) :=
  {w | ‖w.1.1‖ < Bnd ∧ HarmonicPenalty.height (harmonicRead g (J w.1.1)) < outer ∧
    w.1.2 ∈ Ioo (-2:ℝ) 2 ∧ |mixedGraphAction g h w.2.1 w.2.2 w.1.1| < C₀}

theorem wallTests_open (Bnd outer C₀ : ℝ) : IsOpen (wallTests g h Bnd outer C₀) := by
  let Y := (X × ℝ) × ℝ × ℝ
  have cx : Continuous (fun w : Y => w.1.1) := continuous_fst.fst
  have ch := (HarmonicPenalty.smooth_height (n := (∞ : WithTop ℕ∞))).continuous.comp
    ((harmonicRead g).continuous.comp ((J).continuous.comp cx))
  have ca := (continuous_mixedGraphAction g h).comp (continuous_snd.prodMk cx)
  exact (isOpen_lt cx.norm continuous_const).inter ((isOpen_lt ch continuous_const).inter
    ((isOpen_Ioo.preimage continuous_fst.snd).inter (isOpen_lt ca.abs continuous_const)))

theorem BoundedClock.measured {r₀ : ℝ≥0} {f : C(ℝ,Driver)} (clock : BoundedClock r₀ f)
    (q : C(ℝ,WallProfileSpace Ω)) (same : ∀ t, (q t).1 = f t) : WallClockBounds g q r₀ (4*r₀) 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [same]
  · exact contDiff_fst.comp clock.smooth
  · exact contDiff_fst.comp (contDiff_snd.comp clock.smooth)
  · exact contDiff_snd.comp (contDiff_snd.comp clock.smooth)
  · exact clock.twist_lip
  · exact clock.coupling_lip
  · exact clock.penalty_lip
  · intro t
    rw [abs_of_nonneg (clock.box t).1.1]
    exact (clock.box t).1.2
  · intro t
    exact abs_le.mpr (clock.box t).2.1
  · intro t
    rw [abs_of_nonneg (clock.box t).2.2.1]
    exact (clock.box t).2.2.2

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

set_option maxHeartbeats 1600000 in
/-- At every sufficiently large cutoff all entire native small-Morse wall trajectories
stay strictly inside the common graph, harmonic and scalar faces. At every time they
also satisfy the same absolute action estimate for every allowed pair of parameters. -/
theorem cofinal_native_wall_interior (r₀ : ℝ≥0) :
    ∃ C₀ ≥ (1:ℝ), ∃ Δ : ℝ≥0, ∀ (amp U : ℝ), 5 ≤ amp → ∃ κ₀ > (0:ℝ),
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ p : HarmonicWall.Transition amp U κ, ∃ B₀ ≥ (0:ℝ),
      ∀ Bnd : ℝ, B₀ ≤ Bnd → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ w : NativeWallTrace g h p r₀ Bnd (1/((n:ℝ)+1)) n, ∀ t : ℝ, ∀ m ∈ Icc (0:ℝ) 1 ×ˢ Icc (-(r₀:ℝ)) (r₀:ℝ),
        ((K (w.spatial t).val,w.scalar t),m) ∈ wallTests g h Bnd (p.outer+Δ) C₀ := by
  obtain ⟨cap,hcap,Δ,confine⟩ := uniform_wall_confinement g h r₀ (4*r₀) 2
  refine ⟨cap+1,by linarith,Δ,?_⟩
  intro amp inner hA
  have apos : 0 ≤ amp := by linarith
  let denom := 5*amp+4*(Δ:ℝ)+4
  have pos : 0 < denom := by dsimp [denom]; positivity
  refine ⟨1/denom,one_div_pos.mpr pos,?_⟩
  intro κ hκ hk p
  have cutBound := (le_div_iff₀ pos).mp hk
  dsimp only [denom] at cutBound
  have hs : 4*κ ≤ 1 := by nlinarith only [cutBound,mul_nonneg hκ.le apos,mul_nonneg hκ.le Δ.coe_nonneg]
  have hd : 5*amp*κ+4*κ*Δ ≤ 1 := by nlinarith only [cutBound,hκ.le]
  obtain ⟨rad,hrad,full⟩ := confine hA hκ.le hs hd p
  refine ⟨rad+1,by linarith,?_⟩
  intro Bnd hB
  have hR : 0 ≤ Bnd := by linarith
  classical
  by_contra! fail
  choose n hn w time par ins bad using fail
  let a (i : ℕ) := w i |>.left
  let b (i : ℕ) := w i |>.right
  let shift (i : ℕ) := time i+(w i).shift
  let u (i : ℕ) := NativeWallTrace.translate g h p (w i) (time i)
  obtain ⟨θ,_,_,clock,hθ,_,_,clockBounds,cvclock⟩ := compact_moved_clocks r₀ a b shift
    (fun i => (w i).left_mem) (fun i => (w i).right_mem)
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let k := n ∘ θ
  have hk' : Tendsto k atTop atTop := hn'.comp hθ.tendsto_atTop
  let cl (j : ℕ) := movedClock (a (θ j)) (b (θ j)) (shift (θ j))
  have cb (j : ℕ) : BoundedClock r₀ (cl j) := bounded_moved_clock (w (θ j)).left_mem (w (θ j)).right_mem _
  obtain ⟨φ,v,q,hφ,_,qq,cv,cz,sol⟩ := extract_wall_trajectories g h p apos k hk' cl clock cvclock
    (fun j => (cb j).lipschitz) (clockBox_compact r₀) (fun j => (cb j).box)
    (fun j => (u (θ j)).scalar) (fun j => (u (θ j)).spatial) hR (fun j => (u (θ j)).graph_bound)
    (fun j => (u (θ j)).strip) (fun j => (u (θ j)).grad) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk')
    (fun j => by change 1/((k j:ℝ)+1) ≤ 1; exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    (fun j => (u (θ j)).small) (fun j => (u (θ j)).scalar_ode) (fun j => (u (θ j)).spatial_ode)
  have bv (t : ℝ) : ‖v t‖ ≤ Bnd := le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    ((cv {t} isCompact_singleton).tendsto_at (mem_singleton t))) (.of_forall fun j => (u (θ (φ j))).graph_bound t)
  obtain ⟨_,inside,values⟩ := full q v (BoundedClock.measured g clockBounds q (fun t => (qq t).1)) sol
    ⟨Bnd,bv⟩ (fun t => (qq t).2)
  let I₀ := θ ∘ φ
  have pc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-(r₀:ℝ)) (r₀:ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,hz,ψ,hψ,cp⟩ := pc.tendsto_subseq (x := par ∘ I₀) (fun j => ins _)
  have cgraph := ((cv {0} isCompact_singleton).tendsto_at (mem_singleton 0)).comp hψ.tendsto_atTop
  have cscalar := ((cz {0} isCompact_singleton).tendsto_at (mem_singleton 0)).comp hψ.tendsto_atTop
  have lim := (cgraph.prodMk_nhds cscalar).prodMk_nhds cp
  have pass : ((v 0,(q 0).2.2),z) ∈ wallTests g h Bnd (p.outer+Δ) (cap+1) := by
    refine ⟨(inside 0).2.2.trans_lt (by linarith),?_,(inside 0).1,?_⟩
    · rw [←sol.read]
      exact (inside 0).2.1
    · exact (values 0 z.1 z.2 hz.1 (abs_le.mpr hz.2)).trans_lt (by linarith)
  have goodEventually : ∀ᶠ i : ℕ in atTop,
      ((K ((u (I₀ (ψ i))).spatial 0).val,(u (I₀ (ψ i))).scalar 0),par (I₀ (ψ i))) ∈
        wallTests g h Bnd (p.outer+Δ) (cap+1) :=
    lim ((wallTests_open g h Bnd (p.outer+Δ) (cap+1)).mem_nhds pass)
  obtain ⟨j',good⟩ := goodEventually.exists
  exact bad (I₀ (ψ j')) (by simpa only [u,NativeWallTrace.translate,zero_add,Function.comp_apply,I₀] using good)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
