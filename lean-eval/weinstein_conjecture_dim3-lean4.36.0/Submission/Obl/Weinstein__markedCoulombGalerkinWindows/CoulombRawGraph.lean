-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombRawGraph.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombRawGraph.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CoulombRawGraph.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombGaugeConfinement
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombHarmonicSpeed

/-! # The ordinary graph radius of a Coulomb field with bounded harmonic lift -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open ActionConfinement MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "Y" => LinearMap.range (harmonicDomain g)

local instance : (Y).HasOrthogonalProjection := by
  let := finite_harmonic g
  let : FiniteDimensional ℝ Y := Module.Finite.range _
  infer_instance

omit [T2Space M] [I.Boundaryless] in
/-- Undoing only the harmonic translation leaves a unitary transform of the
original spinor, so recovers its original measured norm. -/
theorem period_unshift_norm (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1) (v : Domain g) :
    ‖periodShift g p hq v+harmonicDomain g p‖ = ‖v‖ := by
  suffices eq : ‖periodShift g p hq v+harmonicDomain g p‖^2 = ‖v‖^2 by
    nlinarith only [eq,norm_nonneg v,norm_nonneg (periodShift g p hq v+harmonicDomain g p)]
  rw [norm_sq_eq,norm_sq_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  have row : field g (periodShift g p hq v+harmonicDomain g p) x =
      ((field g v x).1,q x • (field g v x).2.1,(field g v x).2.2) := by
    change field g (periodShift g p hq v) x + (p.val x,0,0) = _
    rw [periodShift_rows]
    exact Prod.ext (sub_add_cancel ..) (Prod.ext (add_zero _) (add_zero _))
  rw [row,fiberPair_apply,fiberPair_apply]
  change _+realPair (q x • (field g v x).2.1) (q x • (field g v x).2.1)+_ = _
  rw [realPair_unit_phase (unit x)]
  rfl

variable [ConnectedSpace M]

/-- The measured harmonic coordinate changes by exactly the chosen period. -/
theorem period_harmonic (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (v : Domain g) : harmonicCoordinate g (periodShift g p hq v) =
      harmonicCoordinate g v-harmonicDomain g p := by
  let w := periodShift g p hq v
  let d := w+harmonicDomain g p-v
  have az : abelianPart g d = 0 := by
    apply field_injective g
    funext x
    change (((field g w x).1+p.val x-(field g v x).1),(0:Spinor),
      (field g w x).2.2+0-(field g v x).2.2) = (0,0,0)
    dsimp only [w]
    rw [periodShift_rows]
    simp
  have orth : (Y).starProjection d = 0 := by
    apply ((Y).starProjection_apply_eq_zero_iff).mpr
    rintro _ ⟨b,rfl⟩
    have ab : abelianPart g (harmonicDomain g b) = harmonicDomain g b := rfl
    rw [← ab,abelianPart_symmetric,az,inner_zero_right]
  have hp : (Y).starProjection (harmonicDomain g p) = harmonicDomain g p :=
    Submodule.starProjection_eq_self_iff.mpr ⟨p,rfl⟩
  change (Y).starProjection w = (Y).starProjection v-harmonicDomain g p
  change (Y).starProjection (w+harmonicDomain g p-v) = 0 at orth
  rw [map_sub,map_add,hp,sub_eq_zero] at orth
  exact eq_sub_of_add_eq orth

/-- One bounded harmonic coordinate at the center is sufficient to undo
one fixed period normalization on the entire slab. -/
theorem raw_slab_bound (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1) (u : ℝ → Domain g) (t B H₀ : ℝ)
    (lift : ‖harmonicCoordinate g (u t)‖ ≤ H₀)
    (near : ∀ s, |s-t| ≤ 1 → ‖periodShift g p hq (u s)‖ ≤ B) :
    ∀ s, |s-t| ≤ 1 → ‖u s‖ ≤ 2*B+H₀ := by
  let w (s : ℝ) := periodShift g p hq (u s)
  have e : harmonicDomain g p = harmonicCoordinate g (u t)-harmonicCoordinate g (w t) := by
    rw [show harmonicCoordinate g (w t) = _ from period_harmonic g p hq (u t),sub_sub_cancel]
  have hw : ‖harmonicCoordinate g (w t)‖ ≤ B :=
    ((Y).norm_starProjection_apply_le (w t)).trans (near t (by simp))
  have hp : ‖harmonicDomain g p‖ ≤ H₀+B := by
    rw [e]
    exact (norm_sub_le ..).trans (add_le_add lift hw)
  intro s hs
  rw [← period_unshift_norm g p hq unit (u s)]
  exact (norm_add_le ..).trans (by linarith only [near s hs,hp])

variable [Fact (Module.finrank ℝ E = 3)]

/-- A common ordinary graph radius on the inner harmonic ball. The cutoff
can now be chosen after the raw radius even when different trajectories
have different global abelian bounds modulo the kernel. -/
theorem coulomb_raw_graph (S : ℝ) (K D H₀ : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∀ (u z β : ℝ → Domain g),
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) →
      LipschitzWith D (fun t => smoothAsLp g (β t)) → (∀ t, ‖β t‖ ≤ K) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (β t) x) t) →
      (∃ B, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ B) →
      ∀ t, ‖harmonicCoordinate g (u t)‖ ≤ H₀ → ‖G (u t)‖ ≤ R := by
  obtain ⟨B,hB,normalize⟩ := normalized_coulomb g S K.coe_nonneg
  let M₀ : ℝ≥0 := ⟨max (2*B+(H₀:ℝ)) K,K.coe_nonneg.trans (le_max_right ..)⟩
  let S₁ : ℝ≥0 := ⟨Real.sqrt S,Real.sqrt_nonneg _⟩
  obtain ⟨R,graph⟩ := pointwise_graph_bound g h S₁ M₀ D
  refine ⟨max R 0,le_max_right ..,?_⟩
  intro u z β hu lip force scalar div spin ode individual t lift
  obtain ⟨f,weak,corr⟩ := weak_coulomb_source g h u z β hu ode
  obtain ⟨p,q,hq,unit,_,slab⟩ := normalize u f β weak scalar div spin force corr individual t
  have raw := raw_slab_bound g p.val hq unit u t B H₀ lift slab
  apply le_trans (graph u z β hu lip scalar div ode t ?_) (le_max_left ..)
  intro s hs
  refine ⟨(raw s hs).trans (le_max_left ..),(force s).trans (le_max_right ..),?_⟩
  intro x
  apply (spin_norm_le _).trans
  rw [spinPair_value]
  exact Real.sqrt_le_sqrt (spin s x)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
