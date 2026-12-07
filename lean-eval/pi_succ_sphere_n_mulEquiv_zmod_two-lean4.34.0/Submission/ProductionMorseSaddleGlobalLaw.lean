import Submission.ProductionMorseSaddleNoncollision
import Submission.ProductionMorseSaddleFrameClassAdapter

/-!
# The one residual global law for production saddles

The embedded saddle chart supplies four local branches, but it cannot decide
how those branches are connected through the complement of the chart.  Thus
there is no local constructor for the merge/split alternative: one global
connectivity statement is genuinely necessary.

The intrinsic orbit parametrizations and the critical-exterior cylinders do
transport frame classes along every exterior tail.  They do not, however,
create the pair-of-pants relation between the three complete distinguished
orbits.  After that automatic transport, the remaining frame input is exactly
the one `ZMod 2` equation in `SaddleActualFrameClassSupply`.

This file packages those two inseparable choices into one proposition.  Once
it is known, midpoint capture, exterior exhaustion, and all forward/reverse
noncollision fields are automatic, so the proposition feeds the uniform
production saddle supply directly.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

variable {d : ℕ}
variable {X₀ X₁ : FramedLevelSet (d + 2)}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- The sole residual global law at a chronological saddle.

The disjunction simultaneously selects the global branch-connectivity type
and states the corresponding actual three-orbit frame splice.  Keeping these
in the same disjunct prevents an unrelated merge topology from being paired
with a split frame equation. -/
structure ChronologicalSaddleGlobalLaw
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) : Prop where
  resolve :
    (D.ChronologicalSaddleMergeTopology t ht hindex ∧
      D.ChronologicalSaddleMergeActualFrameClassSupply t ht hindex) ∨
    (D.ChronologicalSaddleSplitTopology t ht hindex ∧
      D.ChronologicalSaddleSplitActualFrameClassSupply t ht hindex)

namespace ChronologicalSaddleGlobalLaw

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hindex : (D.position.eventModel t ht).index = .saddle}

/-- A known merge topology and its one actual frame equation give the global
law. -/
theorem ofMerge
    (Htop : D.ChronologicalSaddleMergeTopology t ht hindex)
    (Hframe : D.ChronologicalSaddleMergeActualFrameClassSupply
      t ht hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex where
  resolve := Or.inl ⟨Htop, Hframe⟩

/-- Split counterpart of `ofMerge`. -/
theorem ofSplit
    (Htop : D.ChronologicalSaddleSplitTopology t ht hindex)
    (Hframe : D.ChronologicalSaddleSplitActualFrameClassSupply
      t ht hindex) :
    D.ChronologicalSaddleGlobalLaw t ht hindex where
  resolve := Or.inr ⟨Htop, Hframe⟩

/-- Exterior-relative merge frame classes collapse to the one actual splice
equation, so no loop parametrization or cylinder-frame field survives in the
global law. -/
theorem ofMergeRelativeFrameClasses
    (Htop : D.ChronologicalSaddleMergeTopology t ht hindex)
    (F : D.ChronologicalSaddleMergeRelativeFrameClasses t ht hindex)
    (hn : 2 ≤ d + 2) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofMerge Htop ⟨F.orbitFrameClass_splice hn⟩

/-- Exterior-relative split frame classes collapse in the same way. -/
theorem ofSplitRelativeFrameClasses
    (Htop : D.ChronologicalSaddleSplitTopology t ht hindex)
    (F : D.ChronologicalSaddleSplitRelativeFrameClasses t ht hindex)
    (hn : 2 ≤ d + 2) :
    D.ChronologicalSaddleGlobalLaw t ht hindex :=
  ofSplit Htop ⟨F.orbitFrameClass_splice hn⟩

/-- Forgetting frame information exposes the single global connectivity
dichotomy that cannot be read from the local saddle chart. -/
theorem topologyDichotomy
    (K : D.ChronologicalSaddleGlobalLaw t ht hindex) :
    D.ChronologicalSaddleMergeTopology t ht hindex ∨
      D.ChronologicalSaddleSplitTopology t ht hindex := by
  rcases K.resolve with ⟨Htop, _⟩ | ⟨Htop, _⟩
  · exact Or.inl Htop
  · exact Or.inr Htop

/-- The global law expands to a balanced saddle supply.  All exterior fields
in this construction are produced by the automatic half-core, transport,
cardinality, and noncollision adapters. -/
theorem toBalancedSupply
    (K : D.ChronologicalSaddleGlobalLaw t ht hindex) :
    Nonempty
      (D.ChronologicalSaddleMergeBalancedSupply t ht hindex ⊕
        D.ChronologicalSaddleSplitBalancedSupply t ht hindex) := by
  rcases K.resolve with ⟨Htop, Hframe⟩ | ⟨Htop, Hframe⟩
  · exact ⟨Sum.inl
      (D.chronologicalSaddleMergeBalancedSupply_of_topologyAndFrame
        t ht hindex Htop Hframe)⟩
  · exact ⟨Sum.inr
      (D.chronologicalSaddleSplitBalancedSupply_of_topologyAndFrame
        t ht hindex Htop Hframe)⟩

end ChronologicalSaddleGlobalLaw

end ValueSeparatedSignedMorsePackage

/-! ## Uniform production adapter -/

/-- A dimension-uniform family of the one residual saddle law, in precisely
the event range consumed by the production dispatcher. -/
abbrev ProductionMorseSaddleGlobalLaws (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (_hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      D.ChronologicalSaddleGlobalLaw t ht hindex

/-- The one global law supplies every reduced production saddle. -/
theorem productionMorseSaddleBalancedSupplies_of_globalLaws {a : ℕ}
    (K : ProductionMorseSaddleGlobalLaws a) :
    ProductionMorseSaddleBalancedSupplies a := by
  intro X Y S T C D t ht hpositive hindex
  exact (K C D t ht hpositive hindex).toBalancedSupply

/-- Direct endpoint: a family of global laws feeds the unchanged final
production saddle frontier. -/
theorem productionMorseSaddleSupplies_of_globalLaws {a : ℕ}
    (K : ProductionMorseSaddleGlobalLaws a) :
    ProductionMorseSaddleSupplies a :=
  saddleSupplies_of_balancedSupplies
    (productionMorseSaddleBalancedSupplies_of_globalLaws K)

end Submission
