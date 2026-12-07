import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CofinalPhysicalWall
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedBlockSequence
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.StabilizedCost

/-! # Cofinal isolation of the physical marked block family -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Lib.CoulombTrialData Submission.Lib.MonopoleCurve
open Filter MeasureTheory InvariantMorse MorseIndex CappedProfile HarmonicWall Set
open scoped Manifold ContDiff Gradient NNReal Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

set_option maxHeartbeats 1800000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "T" => (fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n))

theorem strict_graphBlock_interior (n : ℕ) (B outer : ℝ) (x : Lifted (C n))
    (hg : ‖windowGraph g n x.snd‖ < B) (hh : trialHeight g n x.snd < outer)
    (hs : x.fst ∈ Ioo (-2:ℝ) 2) : x ∈ interior (graphBlock g n B outer) := by
  let O := {v : Lifted (C n) | ‖windowGraph g n v.snd‖ < B ∧ trialHeight g n v.snd < outer ∧ v.fst ∈ Ioo (-2:ℝ) 2}
  have snd := (WithLp.sndL 2 ℝ ℝ (C n)).continuous
  have fst := (WithLp.fstL 2 ℝ ℝ (C n)).continuous
  have openO : IsOpen O := (isOpen_lt ((windowGraph g n).continuous.comp snd).norm continuous_const).inter
    ((isOpen_lt ((smooth_trialHeight g n).continuous.comp snd) continuous_const).inter (isOpen_Ioo.preimage fst))
  have sub : O ⊆ graphBlock g n B outer :=
    fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  exact interior_maximal sub openO ⟨hg,hh,hs⟩

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

set_option maxHeartbeats 1100000 in
/-- After a cutoff-wise choice of tolerance, every marked potential in the indicated
physical graph ball yields an actual Isolated family. The constants for its cost and
the harmonic margin are independent of all later wall and cutoff choices. -/
theorem cofinal_marked_isolation :
    ∃ cost ≥ (1:ℝ), ∃ Δ : ℝ≥0, ∀ (L η A U : ℝ), 0 ≤ L → 0 ≤ η → η ≤ 1 → 5 ≤ A →
      ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ p : Transition A U κ, ∃ B₀ ≥ (0:ℝ),
      ∀ B : ℝ, B₀ ≤ B → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ δ > (0:ℝ),
      ∀ b : T n, smallOnGraph g n b B δ → (markedBlockFamily g h r hr L η n p b B (p.outer+Δ)).Isolated L cost := by
  obtain ⟨cost,hcost,Δ,all⟩ := cofinal_physical_wall_bounds g h r
  refine ⟨cost,hcost,Δ,?_⟩
  intro L η A inner hL hη hη' hA
  obtain ⟨κ₀,hκ₀,wall⟩ := all L η A inner hL hη hη' hA
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ small p
  obtain ⟨B₀,hB₀,trial⟩ := wall κ hκ small p
  refine ⟨B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨n₀,steady⟩ := trial B hB
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨δ,hδ,est⟩ := steady n hn
  refine ⟨δ,hδ,?_⟩
  intro b amp
  let m := physicalMorse g n b
  let hm := smooth_physicalMorse g n b
  let cut := graphCut_nonneg B
  let U := wallFamily g h r L η n p m hm cut
  let N := graphBlock g n B (p.outer+Δ)
  have compact : IsCompact N := graphBlock_compact g n B (p.outer+Δ)
  have bounds : ∀ x ∈ N, ‖x‖ ≤ |B|+2 := fun x inc => graphBlock_bound g n inc
  have native := est m hm (fun x hx => (amp x hx).2)
  have along (i j : Parameter) (s : ℝ) (x : Lifted (C n))
      (stay : ∀ t, (U.ramps.ramp i j).evolve () s t x ∈ N) :
      let path := fun t => (U.ramps.ramp i j).evolve () s t x
      ∀ t, ‖windowGraph g n (path t).snd‖ < B ∧ trialHeight g n (path t).snd < p.outer+Δ ∧
        (path t).fst ∈ Ioo (-2:ℝ) 2 ∧ (i.1 = j.1 → calibratedWallValue g h p r n L η m j (path t) -
          calibratedWallValue g h p r n L η m i (path t) < cost) := by
    intro path
    apply native i j path (fun t => (stay t).1) (fun t => (stay t).2.2)
    intro t
    apply (U.derivative i j s x t).congr_deriv
    change RegularizedFlow.cutoff _ cut (path t) • _ = _
    rw [RegularizedFlow.cutoff_one cut (bounds _ (stay t)),one_smul]
  obtain ⟨tw,_,win⟩ := U.ramps.uniform_window compact compact.isClosed (fun i j s x stay => by
    have hit := along i j s x stay s
    dsimp only at hit
    rw [(U.ramps.ramp i j).refl () s x] at hit
    exact strict_graphBlock_interior g n B (p.outer+Δ) x hit.1 hit.2.1 hit.2.2.1)
  apply wall_isolated_of_spread g h r hr L η n p m hm cut N _ hL hη (physicalMorse_rotate g n b)
    compact bounds (fun z hz x hx => graphBlock_rotate g n B (p.outer+Δ) z hz x hx) win
  intro i j eqn t x stay
  have hit := (along i j t x stay t).2.2.2 eqn
  dsimp only at hit
  rw [(U.ramps.ramp i j).refl () (t:ℝ) x,equal_penalty_difference g h p r n L η m i j eqn] at hit
  simpa only [familyAction,zero_mul,add_zero,mixedGraphAction_test] using hit

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
