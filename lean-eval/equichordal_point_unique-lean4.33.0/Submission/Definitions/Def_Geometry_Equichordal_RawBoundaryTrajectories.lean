import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Proper.Basic

namespace Geometry.Equichordal

open Set Topology

/-- The raw projective stable trajectory, with its actual append system, deletion shift,
rescaled terminal parameter, and initial phase. No smooth structure is included. -/
structure RawBoundaryTrajectory (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) where
  anchor_arrow : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
    (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z))
  transition : ∀ i j, i ≤ j → C(BoundaryAnchoredHistory D i, BoundaryAnchoredHistory D j)
  system : DirectedSystem (BoundaryAnchoredHistory D) (transition · · ·)
  transition_eq : ∀ i j hij x, transition i j hij x = Nat.leRecOn hij
    (fun {n} => anchoredHistoryAppend (boundaryHistoryScale D) anchor_arrow n) x
  hausdorff : T2Space (DirectLimit (BoundaryAnchoredHistory D) transition)
  secondCountable : SecondCountableTopology (DirectLimit (BoundaryAnchoredHistory D) transition)
  locallyCompact : LocallyCompactSpace (DirectLimit (BoundaryAnchoredHistory D) transition)
  stage_open : ∀ n, IsOpenEmbedding (fun x : BoundaryAnchoredHistory D n =>
    (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) transition))
  stage_precompact : ∀ n, IsCompact (closure (range (fun x : BoundaryAnchoredHistory D n =>
    (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) transition))))
  compact_exhaustion : ∃ K : CompactExhaustion
      (DirectLimit (BoundaryAnchoredHistory D) transition),
    ∀ n, ∃ i, ∃ L : Set (BoundaryAnchoredHistory D i), IsCompact L ∧
      (fun x : BoundaryAnchoredHistory D i =>
        (⟦⟨i, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) transition)) '' L = K n
  shift : DirectLimit (BoundaryAnchoredHistory D) transition →
    DirectLimit (BoundaryAnchoredHistory D) transition
  shift_proper : IsProperMap shift
  shift_surjective : Function.Surjective shift
  shift_formula : ∀ n (x : BoundaryAnchoredHistory D (n + 1)),
    shift ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, anchoredHistoryDrop n x⟩⟧
  shift_fiber : ∀ n (x : BoundaryAnchoredHistory D n),
    (shift ⁻¹' {(⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) transition)}).ncard =
      (anchoredHistoryDrop n ⁻¹' {x}).ncard
  parameter : DirectLimit (BoundaryAnchoredHistory D) transition → ℂ
  parameter_continuous : Continuous parameter
  parameter_surjective : Function.Surjective parameter
  parameter_formula : ∀ n (x : BoundaryAnchoredHistory D n),
    parameter ⟦⟨n, x⟩⟧ = ((D.B.μ : ℂ) ^ n)⁻¹ * (anchoredHistoryParameter x).val
  parameter_shift : ∀ x, parameter (shift x) = (D.B.μ : ℂ) * parameter x
  phase : DirectLimit (BoundaryAnchoredHistory D) transition → CP2
  phase_continuous : Continuous phase
  phase_formula : ∀ n (x : BoundaryAnchoredHistory D n),
    phase ⟦⟨n, x⟩⟧ = anchoredHistoryPhase x 0
  phase_relation : ∀ x, CartesianProjectiveRelation (cfg.b : ℂ) (phase x) (phase (shift x))

attribute [instance] RawBoundaryTrajectory.system

/-- The actual arrow between the initial phase of a trajectory and that of its shift. -/
def RawBoundaryTrajectory.arrow {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition) : CartesianProjectiveArrow cfg.b :=
  ⟨(T.phase x, T.phase (T.shift x)), T.phase_relation x⟩

end Geometry.Equichordal
