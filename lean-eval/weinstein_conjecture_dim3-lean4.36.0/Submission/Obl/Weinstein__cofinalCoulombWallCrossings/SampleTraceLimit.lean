-- The reference change and finite action comparison adapt MarkedSampleLimit.lean
-- from this LOT tree, o070/x0183 at 8a9418b. The sample clock argument adapts
-- SampleDriverCompactness.lean on that branch at 0e2d2c5.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PresentedSample
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PerturbedGraphCrossing
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ReferenceGraphChange
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeWallExtraction
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SampleWallRealization

/-! Passage to the limit for arbitrary sequences of confined sample paths. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow ReferenceFlow.Picard CorrectedInterior
open Set Filter UniformSpace MeasureTheory MorseIndex CappedProfile HarmonicWall
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (h : OneForm I (M := M))

local notation "V" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "h₀" => And.left (reference_solves g h)
local notation "A₀" => operator g (And.left (reference_solves g 0)) 0 1
local notation "Ah" => operator g h₀ 0 1
local notation "G₀" => GraphHilbert.testGraph A₀
local notation "G" => GraphHilbert.testGraph Ah

variable {a₀ radius κ : ℝ} (p : Transition a₀ radius κ) {η B δ : ℝ}

/-- The pointwise magnetic allowance for the finite harmonic column. -/
def SampleMagneticBound (η δ : ℝ) : Prop :=
  ∀ n (d : V n) (μ s : ℝ), |μ| ≤ η → s ∈ Icc (-2 : ℝ) 2 →
    let z := μ+(s+2)*deriv p.k (trialHeight g n d)
    (∀ x i, |(field g (z • (harmonicGradient g n d).val) x).1 i| ≤ δ) ∧
    ∀ x, (field g (z • (harmonicGradient g n d).val) x).2.1 = 0

variable {r₁ r₂ : ℝ} {cut : ℕ → ℕ} {b lo hi : ℕ → ℝ} {l v : ℝ}
local notation "ρ" => blend r₁ r₂

set_option maxHeartbeats 2000000

omit [ConnectedSpace M] in
theorem forced_of_sample_graph (hB : 0 ≤ B) (cap : SampleMagneticBound g p η δ)
    (tr : ∀ n, SampleTrace g h p η B (b n) (cut n) ρ (lo n) (hi n))
    (hc : Tendsto cut atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hl : Tendsto lo atTop (𝓝 l)) (hv : Tendsto hi atTop (𝓝 v))
    (y : C(ℝ,GraphHilbert.Space A₀)) (cv : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n s => G₀ ((tr n).path s).snd.val) y atTop K)
    (u f : ℝ → Domain g) (core : ∀ t, G₀ (u t) = y t)
    (su : TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2))
    (sf : TimePath.Smooth I (fun q : ℝ × M => field g (f q.1) q.2))
    (col : ∀ s, smoothAsLp g (A₀ (f s)) =
      -exactProjection g (monopoleResidual g h₀ 0 (G (u s),ρ s))) :
    ForcedCrossing g h ρ δ l v := by
  let d (n : ℕ) (s : ℝ) := ((tr n).path s).snd
  let k (n : ℕ) (s : ℝ) := ((tr n).weight+(((tr n).path s).fst+2)*deriv p.k (trialHeight g (cut n) (d n s))) •
    harmonicGradient g (cut n) (d n s)
  let w (n : ℕ) (s : ℝ) := ∇ (tr n).m (d n s)
  let grad (n : ℕ) (s : ℝ) := wallCrossGradient g h p (cut n) (tr n).m (tr n).weight (ρ s,(tr n).path s)
  let z (n : ℕ) (s : ℝ) := scalar (trialPhaseOperator g (cut n) (d n s)) (grad n s)
  let value (n : ℕ) (s : ℝ) := wallCrossValue g h p (cut n) (tr n).m (tr n).weight (ρ s) ((tr n).path s)
  have hd (n : ℕ) : ContDiff ℝ ∞ (d n) :=
    (WithLp.sndL 2 ℝ ℝ (V (cut n))).contDiff.comp (tr n).path_smooth
  have hg (n : ℕ) : ContDiff ℝ ∞ (grad n) :=
    (smooth_wallCrossGradient g h p (cut n) (tr n).m (tr n).m_smooth (tr n).weight).comp
      ((blend_smooth r₁ r₂).prodMk (tr n).path_smooth)
  have weight (n : ℕ) : |(tr n).weight| ≤ η := by
    rw [abs_of_nonneg (tr n).weight_mem.1]
    exact (tr n).weight_mem.2
  have polar (n : ℕ) (s : ℝ) :=
    cap (cut n) (d n s) (tr n).weight ((tr n).path s).fst (weight n) ((tr n).strip s)
  let x (n : ℕ) : C(ℝ,GraphHilbert.Space Ah) :=
    ⟨fun s => G (d n s).val,
      (((G).comp (V (cut n)).subtype).toContinuousLinearMap.continuous).comp (hd n).continuous⟩
  let Y : C(ℝ,GraphHilbert.Space Ah) :=
    ⟨fun s => referenceGraphChange g h (y s), (referenceGraphChange g h).continuous.comp y.continuous⟩
  have rep (t : ℝ) : G (u t) = Y t := (referenceGraphChange_test g h (u t)).symm.trans
    (congrArg (referenceGraphChange g h) (core t))
  have conv : Tendsto x atTop (𝓝 Y) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    change TendstoUniformlyOn (fun n t => G ((tr n).path t).snd.val)
      (fun t => referenceGraphChange g h (y t)) atTop K
    simpa only [Function.comp_def,referenceGraphChange_test] using
      (referenceGraphChange g h).uniformContinuous.comp_tendstoUniformlyOn (cv K hK)
  exact forced_of_perturbed_graph g h (blend_smooth r₁ r₂) hB isCompact_uIcc
    (fun t => ((unit_ramp r₁ r₂).2.2.2 t).1) cut hc d grad k w z hd
    (fun n => smooth_trial_scalar g (cut n) (hd n) (hg n)) (fun n => (tr n).graph)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun n => (tr n).spatial_row)
    (fun n s => (polar n s).1) (fun n s => (polar n s).2) hb
    (fun n s => ((tr n).small _ ((tr n).graph s)).1) x Y (fun _ _ => rfl) conv u f su sf rep
    (fun s => (rep s) ▸ (col s)) value hl hv (fun n => (tr n).loss)
    (fun n => (tr n).first) (fun n => (tr n).last)

private def traceClock (r₁ r₂ μ : ℝ) : C(ℝ,Driver) :=
  ⟨fun s => (1,blend r₁ r₂ s,μ),continuous_const.prodMk ((blend_smooth r₁ r₂).continuous.prodMk continuous_const)⟩

theorem forced_of_sample_traces (hA : 0 ≤ a₀) (hB : 0 ≤ B) (cap : SampleMagneticBound g p η δ)
    (tr : ∀ n, SampleTrace g h p η B (b n) (cut n) ρ (lo n) (hi n))
    (hc : Tendsto cut atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hl : Tendsto lo atTop (𝓝 l)) (hv : Tendsto hi atTop (𝓝 v))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (one : ∀ n, ε n ≤ 1)
    (force : ∀ n, SmallNativeVelocity g (cut n) B (ε n) (∇ (tr n).m)) :
    ForcedCrossing g h ρ δ l v := by
  let clk := traceClock r₁ r₂
  have cont : Continuous clk := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.prodMk (((blend_smooth r₁ r₂).continuous.comp continuous_snd).prodMk continuous_fst)
  let k : ℝ≥0 := ⟨2*|r₁-r₂|,by positivity⟩
  have lr : LipschitzWith k ρ := by
    apply lipschitzWith_of_nnNorm_deriv_le ((unit_ramp r₁ r₂).1.differentiable (by simp))
    intro t
    change ‖deriv ρ t‖ ≤ 2*|r₁-r₂|
    rw [Real.norm_eq_abs]
    exact ((unit_ramp r₁ r₂).2.2.2 t).2
  have fixed (z : ℝ) : LipschitzWith k (fun _ : ℝ => z) := (LipschitzWith.const z).weaken (bot_le : 0 ≤ k)
  have lip (μ : ℝ) : LipschitzWith k (clk μ) := by
    change LipschitzWith k (fun s => ((1:ℝ),ρ s,μ))
    simpa only [max_self] using (fixed 1).prodMk (lr.prodMk (fixed μ))
  let U : Set Driver := {1} ×ˢ (uIcc r₁ r₂ ×ˢ Icc 0 η)
  have compact : IsCompact U := isCompact_singleton.prod (isCompact_uIcc.prod isCompact_Icc)
  have inside (n : ℕ) (t : ℝ) : clk (tr n).weight t ∈ U :=
    ⟨rfl,((unit_ramp r₁ r₂).2.2.2 t).1,(tr n).weight_mem⟩
  obtain ⟨μ,_,σ,hσ,cμ⟩ := isCompact_Icc.tendsto_subseq (fun n => (tr n).weight_mem)
  have drow (n : ℕ) (t : ℝ) := (tr n).spatial_row t
  obtain ⟨φ,y,q,hφ,_,clock,cv,_,sol⟩ :=
    extract_wall_trajectories g h p hA (cut ∘ σ) (hc.comp hσ.tendsto_atTop)
      (fun n => clk (tr (σ n)).weight) (clk μ) (cont.continuousAt.tendsto.comp cμ)
      (fun n => lip _) compact (fun n => inside (σ n))
      (fun n t => ((tr (σ n)).path t).fst) (fun n t => ((tr (σ n)).path t).snd)
      hB (fun n => (tr (σ n)).graph) (fun n => (tr (σ n)).strip) (fun n => ∇ (tr (σ n)).m)
      (he.comp hσ.tendsto_atTop) (fun n => one (σ n)) (fun n => force (σ n))
      (fun n => (tr (σ n)).scalar_row) (fun n t => by
        simpa only [Function.comp_apply,clk,traceClock,ContinuousMap.coe_mk,wallTrialGradient,wallCoefficient,
          sub_self,zero_smul,one_smul,zero_add,wallCrossGradient] using drow (σ n) t)
  obtain ⟨u,f,core,su,sf,col⟩ := WallGraphSolution.sample_columns g h p sol (μ := μ) (blend_smooth r₁ r₂)
    (fun t => congrArg Prod.fst (clock t).1) (fun t => congrArg (fun w : Driver => w.2.1) (clock t).1)
    (fun t => congrArg (fun w : Driver => w.2.2) (clock t).1)
  let ψ := σ ∘ φ
  have grow : Tendsto ψ atTop atTop := (hσ.comp hφ).tendsto_atTop
  exact forced_of_sample_graph g h p hB cap (fun n => tr (ψ n))
    (hc.comp grow) (hb.comp grow) (hl.comp grow) (hv.comp grow) y cv u f core su sf col

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
