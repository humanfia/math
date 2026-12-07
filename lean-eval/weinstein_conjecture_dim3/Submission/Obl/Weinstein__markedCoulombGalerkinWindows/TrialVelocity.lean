-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialVelocity.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, TrialVelocity.lean.
-- Adapted from this LOT tree, o060/x0156 at 36e4749, TrialVelocity.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialColumns
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceResidual
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedEvolution

/-! # Uniform consistency of the measured corrected velocity on physical reference cutoffs -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace NNReal ENNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "L₀" => graphL4 g g₀ 0 1
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "C" => spatialSpace D S
local notation "X" => exactSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem window_contraction (W : Submodule ℝ (Domain g)) : ‖includeWindow F W‖ ≤ 1 :=
  (includeWindow F W).opNorm_le_bound zero_le_one fun v => by rw [window_norm,one_mul]

theorem phase_exact_orthogonal (n : ℕ) (d : Domain g) (z w : X n) :
    ⟪e n z,trialPhase g n d w⟫ = 0 := by
  obtain ⟨b,_,div,eqn⟩ := phase_column g n d w
  obtain ⟨v,hv,hz⟩ := z.property
  rw [eqn,← physicalEquiv_coe]
  change ⟪F (z.val : L2 g),F (b : L2 g)⟫ = 0
  rw [(F).inner_map_map,Completion.inner_coe,← hz,(D).symmetric]
  have fix := ((mem_scalarSpace D S n v).mp hv).2
  calc
    ⟪v,(D).op b⟫ = ⟪S v,(D).op b⟫ := congrArg (fun y => ⟪y,(D).op b⟫) fix.symm
    _ = ⟪v,S ((D).op b)⟫ := CoulombAction.scalar_symm g _ _
    _ = 0 := by rw [div,inner_zero_right]

theorem trial_phase_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ n d, ‖G₀ d‖ ≤ R → ‖trialPhase g n d‖ ≤ B := by
  refine ⟨‖σ‖*(‖L₀‖*R),by positivity,fun n d hd => ?_⟩
  have b : ‖smoothAsL4 g d‖ ≤ ‖L₀‖*R := by
    rw [← graphL4_test g g₀ 0 1 d]
    exact ((L₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  exact ((σ (smoothAsL4 g d)).opNorm_comp_le (e n)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (window_contraction g _)).trans
      (((σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))))

/-- The discarded spinor phase tends to zero in operator norm on the varying
finite exact-gradient spaces, uniformly over the entire reference graph ball. -/
theorem trial_phase_tail (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : Domain g, ‖G₀ d‖ ≤ R →
      let p := trialPhase g n d
      ‖p-(j n).comp ((j n).adjoint.comp p)‖ ≤ ε := by
  obtain ⟨K,hK,inc⟩ := GaugePrimitive.compact_range g g₀ 0 1 R 1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (reference_bands_uniform g hK) ε he] with n hn d hd
  apply ContinuousLinearMap.opNorm_le_of_unit_norm he.le
  intro z hz
  have mem := inc (G₀ d) (e n z) hd (show ‖e n z‖ ≤ 1 from (window_norm F (X n) z).le.trans hz.le)
  rw [graphL4_test g g₀ 0 1 d] at mem
  let p := trialPhase g n d z
  have hp : p ∈ K := mem
  change ‖p-j n ((j n).adjoint p)‖ ≤ ε
  rw [show j n ((j n).adjoint p) = _ from phase_projection g n d z]
  simpa only [id_eq,dist_eq_norm] using (hn p hp).le

/-- The true monopole gradient is approximated in the measured Hilbert norm by
the exact temporal velocity reconstructed from the corrected finite spatial
gradient and its based scalar. The graph radius and parameter set are fixed
before the accuracy or cutoff is chosen. -/
theorem trial_velocity_converges {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ s ∈ P,
      let y := monopoleResidual g h₀ 0 (G d.val,s)
      ‖y-velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y)‖ ≤ ε := by
  obtain ⟨B,hB,hb⟩ := trial_phase_bound g hR
  obtain ⟨M₀,hM,hm⟩ := residual_bound g (reference_solves g h) R hp
  let δ := ε / (1+B+B*M₀)
  have pos : 0 < 1+B+B*M₀ := by positivity
  have hδ : 0 < δ := div_pos he pos
  filter_upwards [trial_phase_tail g R hδ,residual_on_reference_bands g (reference_solves g h) R hp hδ]
    with n hs hr d bd s ins
  let y := monopoleResidual g h₀ 0 (G d.val,s)
  let p := trialPhase g n d.val
  have row (z : Domain g) (hz : z ∈ scalarSpace D S n) : ⟪y,F (z : L2 g)⟫ = 0 := by
    rw [physicalEquiv_coe,← ((mem_scalarSpace D S n z).mp hz).2]
    exact residual_no_scalar g h n d s z
  have split := reference_projection D S F (CoulombAction.scalar_symm g) (CoulombAction.scalar_idem g)
    (GaugeModes.scalar_orth g (reference_solves g 0)) n (CoulombGrading.ref_invariant g n) y row
  have tail : ‖y-j n ((j n).adjoint y)-e n ((e n).adjoint y)‖ ≤ δ := by
    rw [← sub_add_eq_sub_sub,split]
    exact (hr d.val d.property.1 bd s ins).le
  have hv := velocity_error (j n) (e n) p (window_contraction g _) (window_contraction g _)
    (trial_horizontal g h n d s) (phase_exact_orthogonal g n d.val)
  apply hv.trans
  have b := hb n d.val bd
  have m := hm d.val bd s ins
  have er := hs d.val bd
  calc
    _ ≤ (1+B)*δ + δ*(B*M₀) := by gcongr
    _ = δ*(1+B+B*M₀) := by ring
    _ = ε := div_mul_cancel₀ ε pos.ne'

/-- Adding a harmonic connection force preserves the approximation to the
perturbed physical gradient with exactly the same error. The error relative to
the unperturbed equation increases by at most the physical norm of the force. -/
theorem penalized_trial_velocity {R : ℝ} (hR : 0 ≤ R) {P : Set ℝ} (hp : IsCompact P)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : C n, ‖G₀ d.val‖ ≤ R → ∀ s ∈ P, ∀ k : C n,
      (∀ x, (field g k.val x).2.1 = 0) →
      let y := monopoleResidual g h₀ 0 (G d.val,s)
      let v := velocity (j n) (e n) (trialPhase g n d.val) ((j n).adjoint y+k)
      ‖y+j n k-v‖ ≤ ε ∧ ‖y-v‖ ≤ ε+‖k‖ := by
  filter_upwards [trial_velocity_converges g h hR hp he] with n hn d bd s ins k hk
  dsimp only
  rw [velocity_penalty _ _ _ _ _ (connection_phase g n d.val k hk),add_sub_add_right_eq_sub]
  refine ⟨hn d bd s ins,?_⟩
  rw [sub_add_eq_sub_sub,← window_norm F (C n) k]
  exact (norm_sub_le _ _).trans (add_le_add (hn d bd s ins) le_rfl)

theorem trial_kinetic (n : ℕ) (d : C n) (r : C n) :
    let p := trialPhase g n d.val
    let L := (j n).adjoint.comp p
    ‖velocity (j n) (e n) p r‖^2 =
      ‖r‖^2+‖scalar L r‖^2+‖p (scalar L r)-j n (L (scalar L r))‖^2 := by
  dsimp only
  rw [velocity_sq _ _ _ (window_inner F _) (window_norm F _)
    (reference_perp D S F (CoulombAction.scalar_symm g) n) (phase_exact_orthogonal g n d.val),dissipation]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
