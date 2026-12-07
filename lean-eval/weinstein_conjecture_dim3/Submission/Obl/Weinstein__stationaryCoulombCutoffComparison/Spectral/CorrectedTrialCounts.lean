-- Adapted from this LOT tree, o060/x0158 at 0829e7d, CorrectedTrialCounts.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeStability

/-! # Trial perturbations of the two regularized transverse Hessians -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex TrialColumns TrialForms
open Module Filter DiscreteSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem stable_corrected_count (T : Submodule ℝ V) [FiniteDimensional ℝ T] (B J F : End ℝ V)
    (hb : B.IsSymmetric) (hj : J.IsSymmetric) (hf : F.IsSymmetric) {L μ η τ : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hη : 0 < η) (hτ : 0 ≤ τ) (tol : τ*(2+(L+2*μ)/η) ≤ 1/2)
    (bounded : ∀ v, ‖F v‖ ≤ μ*‖v‖)
    (graph : ∀ v : T, ‖(v:V)‖+‖B v‖ ≤ 2*‖compression B T v‖+L*‖v‖)
    (low : ∀ v : T, η*‖v‖ ≤ ‖compression (B+F) T v‖)
    (near : ∀ v, ‖J v-B v‖ ≤ τ*(‖v‖+‖B v‖)) :
    below (compression (J+F) T) 0 = below (compression (B+F) T) 0 := by
  let U := compression (B+F) T
  let R := compression (J+F) T
  have normF (v : T) : ‖compression F T v‖ ≤ μ*‖v‖ :=
    (T.norm_orthogonalProjectionOnto_apply_le _).trans (bounded v)
  have eq (H : End ℝ V) (v : T) : compression (H+F) T v = compression H T v + compression F T v :=
    T.orthogonalProjectionOnto.map_add _ _
  have gap : Gap U 0 := by
    intro v hv
    have bd := low v
    change η*‖v‖ ≤ ‖U v‖ at bd
    rw [hv,zero_smul,norm_zero] at bd
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_right bd hη).antisymm (norm_nonneg _))
  apply (below_zero_of_relative (compression_symmetric _ T (hb.add hf))
    (compression_symmetric _ T (hj.add hf)) gap ?_).symm
  intro v
  let d := ‖U v‖
  have div : ‖v‖ ≤ d/η := (le_div_iff₀ hη).mpr ((mul_comm _ _).trans_le (low v))
  have cb : ‖compression B T v‖ ≤ d+μ*‖v‖ := by
    have a := norm_sub_le (U v) (compression F T v)
    have diff : U v-compression F T v = compression B T v := by rw [show U v = _ from eq B v,add_sub_cancel_right]
    rw [diff] at a
    exact a.trans (add_le_add le_rfl (normF v))
  have size : ‖(v:V)‖+‖B v‖ ≤ (2+(L+2*μ)/η)*d := by
    calc
      _ ≤ 2*d+(L+2*μ)*‖v‖ := by linarith only [graph v,cb]
      _ ≤ 2*d+(L+2*μ)*(d/η) := add_le_add le_rfl (mul_le_mul_of_nonneg_left div (by positivity))
      _ = _ := by ring
  have changeR : ‖R v-U v‖ ≤ ‖J v-B v‖ := by
    change ‖T.orthogonalProjectionOnto (J v+F v)-T.orthogonalProjectionOnto (B v+F v)‖ ≤ _
    rw [← map_sub,add_sub_add_right_eq_sub]
    exact T.norm_orthogonalProjectionOnto_apply_le _
  calc
    ‖R v-U v‖ ≤ τ*((2+(L+2*μ)/η)*d) := changeR.trans ((near v).trans (mul_le_mul_of_nonneg_left size hτ))
    _ = (τ*(2+(L+2*μ)/η))*d := (mul_assoc ..).symm
    _ ≤ d/2 := (mul_le_mul_of_nonneg_right tol (norm_nonneg _)).trans_eq (by ring)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => reference g
local notation "S" => onSmooth g scalarBlock
local notation "A" => operator g (And.left sol) r 1

/-- The full count of a regularized center gives the transverse count
after the same correction on each nearby smooth trial, with either sign
of the trial defect. Only the cutoff threshold depends on the gauge. -/
theorem corrected_trial_counts (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (F : End ℝ (Domain g)) (hF : F.IsSymmetric) {μ b : ℝ} (hμ : 0 ≤ μ)
    (boundF : ∀ v, ‖F v‖ ≤ μ*‖v‖) (scalarF : ∀ v, F (S v) = 0)
    (imageF : ∀ v, F (A (S v)) = 0) (hb : 0 < b) (physical : ∀ v, b*‖v‖ ≤ ‖(A+F) v‖) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1),
      let sq := solves_gaugeChange g hq unit sol
      let B := operator g (And.left sq) r 1
      let Fq := transport (tests g hq unit) F
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → ∀ σ : ℝ, |σ| ≤ ε →
        let T := transverseSpace D S (CoulombNullity.phase g h sq) k
        below (compress D k (B+Fq)) 0 = below (compression (shiftedOperator g hw s 1 σ+Fq) T) 0 +
          (finrank ℝ (scalarSpace D S k) : ℤ) := by
  obtain ⟨η,hη,signature⟩ := corrected_orbit_signature g sol hr irr F hF hμ boundF scalarF imageF hb physical
  obtain ⟨L,hL,graphs⟩ := orbit_transverse_graph g sol hr irr
  obtain ⟨K,hK,changeH⟩ := raw_graph_bound g sol.1 r
  let G := 2+(L+2*μ)/η
  have gx : 0 < G := by dsimp [G]; positivity
  have k₀ : 0 ≤ K := zero_le_one.trans hK
  let ε := 1/(2*(K+1)*G)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have tol : (K+1)*ε*G ≤ 1/2 := by
    apply le_of_eq
    dsimp only [ε]
    field_simp
  refine ⟨ε,hε,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  let Fq := transport (tests g hq unit) F
  filter_upwards [graphs hq unit,signature hq unit] with k graph sig w hw s close σ shift
  let T := transverseSpace D S (CoulombNullity.phase g h sq) k
  let H := operator g hw s 1
  let J := shiftedOperator g hw s 1 σ
  have near (v : Domain g) : ‖H v-B v‖ ≤ K*ε*(‖v‖+‖B v‖) :=
    (changeH hq unit hw s v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left close k₀)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have eq := stable_corrected_count T B J Fq (operator_symmetric g sq.1 r 1) (shifted_symmetric g hw s 1 σ)
    (transport_symmetric _ hF) hL hμ hη (show 0 ≤ (K+1)*ε by positivity) tol
    (transport_bound _ boundF) graph sig.2 (shifted_change B H hε.le shift near)
  exact sig.1.trans (congrArg (fun d : ℤ => d + (finrank ℝ (scalarSpace D S k) : ℤ)) eq.symm)

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
