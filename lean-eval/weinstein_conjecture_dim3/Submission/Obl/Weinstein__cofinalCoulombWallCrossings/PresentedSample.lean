import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ModelFlow
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallSampleTrajectory

/-! The confined sample crossing in an arbitrary presented model gives all
the native trajectory and action data on the same two half-lines. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.CoulombGalerkin (Model Wall)
open Submission.Lib.FiniteMorseApproximation
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock connectionForm)
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open Set Filter MeasureTheory CappedProfile HarmonicWall MorseIndex
open scoped Manifold ContDiff Topology Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1600000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (h : OneForm I (M := M))
local notation "V" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)

structure SampleTrace {A U κ : ℝ} (p : Transition A U κ) (η B b : ℝ) (n : ℕ)
    (ρ : ℝ → ℝ) (l v : ℝ) where
  weight : ℝ
  weight_mem : weight ∈ Icc 0 η
  m : V n → ℝ
  m_smooth : ContDiff ℝ ∞ m
  small : ∀ d, ‖windowGraph g n d‖ ≤ B → ‖∇ m d‖ ≤ b ∧ ‖fderiv ℝ (∇ m) d‖ ≤ b
  path : ℝ → Lifted (V n)
  path_smooth : ContDiff ℝ ∞ path
  graph : ∀ t, ‖windowGraph g n (path t).snd‖ ≤ B
  strip : ∀ t, (path t).fst ∈ Icc (-2:ℝ) 2
  scalar_row : ∀ t, HasDerivAt (fun s => (path s).fst)
    (HarmonicWall.velocity A (p.k (trialHeight g n (path t).snd)) (path t).fst) t
  spatial_row : ∀ t, HasDerivAt (fun s => (path s).snd) (-tangent (trialPhaseOperator g n (path t).snd)
    (wallCrossGradient g h p n m weight (ρ t,path t))) t
  loss : ∀ t, let w := wallCrossGradient g h p n m weight (ρ t,path t)
    ∃ a', HasDerivAt (fun s => wallCrossValue g h p n m weight (ρ s) (path s)) a' t ∧
      a' ≤ deriv ρ t / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (path t).snd.val)) -
        (‖w‖^2 + ‖scalar (trialPhaseOperator g n (path t).snd) w‖^2)
  first : ∀ t ≤ 0, wallCrossValue g h p n m weight (ρ t) (path t) ≤ l
  last : ∀ t ≥ 1, v ≤ wallCrossValue g h p n m weight (ρ t) (path t)

variable {g h} {F : Finset ℚ} {L η A U κ D B : ℝ} {K : Wall A U κ} {n : ℕ}
  (P : Model g h F L η K D B n)
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "p" => modelTransition K
local notation "e" => modelCoordinates P
local notation "m" => modelCorrection P

theorem trace_of_presented_crossing (hr : ∀ j : ↥F, 1 ≤ rs j) (hL : 0 ≤ L) (hη : 0 ≤ η)
    {b : ℝ} (sm : P.Small g b) (t : unitInterval) (i j : ↥F) (l v : ℝ) (x : P.family.Space)
    (cross : P.family.Crosses L t i j l v x) :
    Nonempty (SampleTrace g h p η B b n (blend (rs i) (rs j)) l v) := by
  let a' : Parameter := (t,P.family.sample i)
  let b' : Parameter := (t,P.family.sample j)
  have samp (q : ↥F) : P.family.sample q = sampleTime rs hr q := Subtype.ext (P.sample q)
  let y := modelPath P a' b' 0 x
  let init := (e).symm x
  let γ := wallSamplePath g h p n m (modelCorrection_smooth P) rs hr L η (graphCap_nonneg B) t i j init
  let ρ := blend (rs i) (rs j)
  let μ := η * Real.exp (L*((t:ℝ)-1))
  have stay (s : ℝ) : y s ∈ graphBlock g n B (K.outer+D) := by
    apply (model_block P _).mp
    change e ((e).symm _) ∈ _
    rw [(e).apply_symm_apply]
    exact cross.1 s
  have same (s : ℝ) : y s = γ s := by
    have test := model_compare_interval P a' b' (min 0 s) (max 0 s) 0
      ⟨min_le_left ..,le_max_left ..⟩ x (Or.inl (fun u _ => stay u)) ⟨min_le_right ..,le_max_right ..⟩
    change y s = ((wallFamily g h rs L η n p m (modelCorrection_smooth P)
      (graphCap_nonneg B)).ramps.ramp a' b').evolve () 0 s init at test
    apply test.trans
    exact congrArg₂ (fun a b : Parameter => ((wallFamily g h rs L η n p m (modelCorrection_smooth P)
      (graphCap_nonneg B)).ramps.ramp a b).evolve () 0 s init)
      (Prod.ext rfl (samp i)) (Prod.ext rfl (samp j))
  have confined (s : ℝ) : γ s ∈ graphBlock g n B (K.outer+D) := same s ▸ stay s
  have size (s : ℝ) := graphBlock_bound g n (confined s)
  have rates (s : ℝ) := wall_sample_rates g h p n m (modelCorrection_smooth P) rs hr L η
    (graphCap_nonneg B) t i j init s (size s)
  have sample (q : ↥F) (s : ℝ) : P.family.action L (t,P.family.sample q)
      ((P.family.ramps.ramp a' b').evolve () 0 s x) = wallCrossValue g h p n m μ (rs q) (γ s) := by
    rw [show (P.family.ramps.ramp a' b').evolve () 0 s x = e (γ s) from
      ((e).apply_symm_apply _).symm.trans (congrArg e (same s)),model_action,wall_action_raw,
      samp,sample_coefficients rs hr,sampleOffset_value g h rs hr]
    unfold wallCrossValue liftedAction rampAction
    dsimp only
    ring
  have weight : μ ∈ Icc 0 η := by
    refine ⟨mul_nonneg hη (Real.exp_pos _).le,?_⟩
    calc
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr t.property.2))) hη
      _ = η := mul_one _
  refine ⟨⟨μ,weight,m,modelCorrection_smooth P,fun d hd => (modelCorrection_small P sm d hd).2,
    γ,smooth_wallSamplePath g h p n m (modelCorrection_smooth P) rs hr L η (graphCap_nonneg B)
      t i j init,fun s => (confined s).1,fun s => (confined s).2.2,?_,fun s => (rates s).1,?_,?_,?_⟩⟩
  · exact fun s => (wall_sample_ode g h rs L η n p m (modelCorrection_smooth P) (graphCap_nonneg B)
      hr t i j 0 init s (size s)).1
  · intro s
    exact ⟨_,(rates s).2,sub_le_sub_right (sub_le_self _ (sq_nonneg _)) _⟩
  · intro s hs
    rw [blend_left _ _ hs,← sample]
    exact cross.2.1 s hs
  · intro s hs
    rw [blend_right _ _ hs,← sample]
    exact cross.2.2 s hs

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
