-- Adapted from this LOT tree, o060/x0158 at 8979324e, SlabStrong.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabLimitRows
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticWeak

/-! # Compactness on expanding slabs with a fixed kinetic and spinor cap -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert SpectralBands ReferenceFlow HessianGradient MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Interval Topology NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "J" => graphValue g (u := Picard.referenceConfig a) h₀ 0 0

/-- The subsequential gain is realized for the same ramp, spinor mass and
kinetic integral on every compact interval, with any positive gain allowance. -/
theorem compact_gain (h : OneForm I (M := M)) {p q : ℝ} {ρ : ℝ → ℝ} (hρ : UnitRamp p q ρ)
    {K γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) (F : ℕ → ℝ × M → Variation)
    (hF : ∀ n, TimePath.Smooth I (F n)) (spin : ∀ n z, realPair (F n z).2.1 (F n z).2.1 ≤ K)
    (mass : ∀ T ≥ (0:ℝ), ∃ C, ∀ᶠ n in atTop, (∫ t in -T..T, Extended.fieldMass g (F n) t) ≤ C)
    (small : ∀ T ≥ (0:ℝ), Tendsto (fun n => ∫ t in -T..T,
      Extended.fieldMass g (Extended.residual g h ρ (F n)) t) atTop (𝓝 0))
    (kin : ∀ T ≥ (0:ℝ), ∀ᶠ n in atTop, (∫ t in -T..T, ‖KineticTests.path g
      (KineticTests.smooth_velocity g (hF n)) t‖^2) ≤ K) :
    ∃ n w, w ∈ approximateGains g h ρ K γ ∧ Extended.gain g ρ (F n) ≤ w+τ := by
  let P := SpatialTimePowers.magneticSource g h
  have rows (n : ℕ) (t : ℝ) (x : M) := residual_rows g (hF n) h ρ t x
  obtain ⟨φ,w,hφ,lim,cap,flow⟩ := RawRampCompact.compact_symmetric g P hρ F hF K spin
    (fun R _ => by simpa only [physical_norm_sq,Extended.fieldMass] using! mass (R:ℝ) (Nat.cast_nonneg _))
    (fun R _ => by simpa only [P,rows,physical_norm_sq,Extended.fieldMass] using! small (R:ℝ) (Nat.cast_nonneg _))
  obtain ⟨d,hd,hW,_⟩ := SpatialTimePowers.reference_limit g h hρ w w.continuous (Real.sqrt K).toNNReal cap flow
  let W (z : ℝ × M) := field g (d z.1) z.2
  have e (t : ℝ) : CylinderCore.graphPath g hW t = w t := by
    rw [← hd]
    apply congrArg (GraphHilbert.testGraph (Picard.referenceHessian g))
    exact field_injective g (funext fun _ => rfl)
  have measured (t : ℝ) : KineticTests.path g hW t = J (w t) :=
    (CylinderCore.physical g hW t).symm.trans (congrArg _ (e t))
  have conv : Tendsto (fun n => KineticTests.path g (hF (φ n))) atTop (𝓝 (KineticTests.path g hW)) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro L hL
    simpa only [← measured] using! lim L hL
  have cv : TendstoUniformlyOn (fun n => Extended.path g (hF (φ n))) (Extended.path g hW) atTop (Icc (0:ℝ) 1) := by
    have l := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp conv (Icc (0:ℝ) 1) isCompact_Icc
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp l ε hε] with n hn t ht
    rw [← (physicalEquiv g).dist_map,Extended.path,Extended.path,physicalEquiv_coe,physicalEquiv_coe,
      ← KineticTests.at_slice,← KineticTests.at_slice]
    exact hn t ht
  have spinW := exact_spin_limit g (fun n => hF (φ n)) hW (fun n => spin (φ n)) conv
  have kinW (T : ℝ) (hT : 0 ≤ T) := KineticTests.energy g (-T) T (neg_le_self hT)
    (fun n => hF (φ n)) hW (fun n => cap_of_pointwise g _ (spin (φ n))) (cap_of_pointwise g _ spinW)
    conv (hφ.tendsto_atTop.eventually (kin T hT))
  have eqW := equation_of_graph g hW h hρ.1.continuous (fun t => by simpa only [e] using! flow t)
  have mem := KineticTests.temporal_gain g hW h ρ hγ spinW kinW eqW
  obtain ⟨n,hn⟩ := (Extended.gain_eventually g hρ.1 (fun n => hF (φ n)) hW cv hτ).exists
  exact ⟨φ n,_,mem,hn⟩

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
