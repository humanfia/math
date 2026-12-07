-- Adapted from this LOT tree, o060/x0158 at 8979324e, SlabRows.lean.
import Submission.Lib.FiniteMorseApproximation.Measurements
import Submission.Obl.Weinstein__perturbedRampUpperLimit.Cylinder
import Submission.Lib.FramedRampEstimate.ContinuationEnergy
import Submission.Obl.Weinstein__perturbedRampUpperLimit.SpatialPath

/-! # Integrated measurements of a smooth temporal cylinder on a finite slab -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FiniteMorseApproximation
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

def magnetic (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (u : Cylinder I M) (p : ℝ × M) (j : Fin 3) :=
  u.velocity p j + u.curl g p j - moment j (u.Φ p)/2 + ρ p.1 * g.frame.components a p.2 j -
    g.frame.curl (g.frame.components h) p.2 j

def spinError (u : Cylinder I M) (p : ℝ × M) :=
  u.spinVelocity p + g.frame.dirac (fun y => u.B (p.1,y)) (fun y => u.Φ (p.1,y)) p.2

def defect (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (u : Cylinder I M) (p : ℝ × M) : ℝ :=
  (∑ j, (magnetic g h ρ u p j)^2) + ‖spinError g u p‖^2

def density (f : ℝ × M → ℝ) (t : ℝ) := ∫ x, f (t,x) ∂g.vol

theorem density_cont {f : ℝ × M → ℝ} (hf : Continuous f) : Continuous (density g f) := by
  change Continuous (fun t => ∫ x, f (t,x) ∂g.vol)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := g.vol) (f := fun t x => f (t,x)) hf isCompact_univ)

theorem slice_integrable {f : ℝ × M → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => f (t,x)) g.vol :=
  (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem defect_cont (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) (u : Cylinder I M) :
    Continuous (defect g h ρ u) := by
  have cv := contMDiff_pi_module_iff.mp u.smooth_velocity
  have cc := contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame u.smoothB)
  have cm (j : Fin 3) : Continuous (fun z : ℝ × M => moment j (u.Φ z)) := by
    have cm' : Continuous (fun s : Spinor => moment j s) := by
      unfold moment cliff realPair
      split_ifs <;> fun_prop
    exact cm'.comp u.smoothΦ.continuous
  have cA (j : Fin 3) := (Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).continuous
  have cb (j : Fin 3) : Continuous (fun z : ℝ × M => magnetic g h ρ u z j) :=
    (((((cv j).continuous.add (cc j).continuous).sub ((cm j).div_const 2)).add
      ((cρ.comp continuous_fst).mul ((cA j).comp continuous_snd))).sub
      ((ChartAxes.smooth_curl g.frame h j).continuous.comp continuous_snd))
  have cs : Continuous (spinError g u) := u.smooth_spinVelocity.continuous.add
    (TimePath.smooth_dirac g.frame u.smoothB u.smoothΦ).continuous
  exact (continuous_finsetSum _ fun j _ => (cb j).pow 2).add (cs.norm.pow 2)

theorem kinetic_cont (u : Cylinder I M) : Continuous u.kinetic := by
  change Continuous (fun p => u.kinetic p)
  simp only [Cylinder.kinetic,realPair_self_eq_sq_norms]
  exact (continuous_finsetSum _ fun j _ => ((contMDiff_pi_module_iff.mp u.smooth_velocity j).continuous.pow 2)).add
    ((u.smooth_spinVelocity.continuous.fst.norm.pow 2).add (u.smooth_spinVelocity.continuous.snd.norm.pow 2))

theorem kinetic_nonneg (u : Cylinder I M) (z : ℝ × M) : 0 ≤ u.kinetic z := by
  simp only [Cylinder.kinetic,realPair_self_eq_sq_norms]
  positivity

theorem defect_nonneg (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (u : Cylinder I M) (z : ℝ × M) :
    0 ≤ defect g h ρ u z := by unfold defect; positivity

theorem restrict_integral {l s t r : ℝ} (hl : l ≤ s) (hst : s ≤ t) (hr : t ≤ r)
    {f : ℝ × M → ℝ} (cf : Continuous f) (nn : ∀ z, 0 ≤ f z) :
    (∫ u in s..t, density g f u) ≤ ∫ u in l..r, density g f u :=
  intervalIntegral.integral_mono_interval hl hst hr (.of_forall fun _ => integral_nonneg fun _ => nn _)
    ((density_cont g cf).intervalIntegrable ..)

/-- Measurements on a single slab. The fields themselves are smooth on the
whole product, while every estimate is restricted to the indicated times. -/
structure Observed (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (u : Cylinder I M) (K ε T : ℝ) : Prop where
  spin : ∀ t ∈ Icc (-T) T, ∀ y, realPair (u.Φ (t,y)) (u.Φ (t,y)) ≤ K
  kinetic : (∫ t in -T..T, density g u.kinetic t) ≤ K
  errors : (∫ t in -T..T, density g (defect g h ρ u) t) ≤ ε

theorem witnesses (h : OneForm I (M := M)) (ρ : ℝ → ℝ) {n : ℕ} {K b : ℝ}
    (hb : b ∈ slabGains g h ρ K n) :
    ∃ u : Cylinder I M, Observed g h ρ u K (accuracy n) ((n:ℝ)+1) ∧ u.gain g ρ = b := by
  obtain ⟨B,Φ,hB,hΦ,hs,hk,hd,hv⟩ := hb
  exact ⟨⟨B,Φ,hB,hΦ⟩,⟨hs,hk,hd⟩,hv.symm⟩

theorem Observed.restrict {h : OneForm I (M := M)} {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {u : Cylinder I M} {K ε T S : ℝ} (obs : Observed g h ρ u K ε T) (hS : 0 ≤ S) (hT : S ≤ T) :
    Observed g h ρ u K ε S :=
  ⟨fun t ht => obs.spin t ⟨(neg_le_neg hT).trans ht.1,ht.2.trans hT⟩,
    (restrict_integral g (neg_le_neg hT) (neg_le_self hS) hT (kinetic_cont u) (kinetic_nonneg u)).trans obs.kinetic,
    (restrict_integral g (neg_le_neg hT) (neg_le_self hS) hT (defect_cont g h cρ u)
      (defect_nonneg g h ρ u)).trans obs.errors⟩

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
