-- Adapted from: here:o019
import Submission.Lib.LayerHalfArcs
import Submission.Lib.PhaseFibreGeometry

/-! A pure angular strip over ordinary residues, its kernel coordinates and the
rank law there. The two reflected sites differ by one full turn of the lift. -/

namespace Submission.Lib.StationaryArcKernels

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Lib.PhaseFibreGeometry

noncomputable section

/-- Infinitely many sample angles have a positive representative of size at most half a turn. -/
def PositiveSamples (m : Model) (γ : Coeff) : Prop :=
  ∃ᶠ j in atTop, characterValue γ (m.frequency j) ∈
    ((↑) : ℝ → Torus) '' Ioc (0 : ℝ) (1/2)

/-- The pure colour is recorded using the false-colour weight, as in ArcAt. -/
structure PureStrip (m : Model) (lo hi : ℝ) where
  character : Coeff
  nontrivial : NontrivialOnConnected m character
  colour : Bool
  left : ℝ
  right : ℝ
  left_nonneg : 0 ≤ left
  left_lt_right : left < right
  right_le_one : right ≤ 1
  residues : Set Phase
  measurable_residues : MeasurableSet residues
  positive_residues : 0 < m.ordinaryHaar residues
  pure : ∀ s ∈ residues, ∀ᵐ x ∂volume.restrict (Ioo lo hi), ∀ᵐ p ∂fibreLaw m s,
    characterValue character p ∈ ((↑) : ℝ → Torus) '' Ioo left right →
      weight m.law m.haar false (x,p) = if colour then 0 else 1

def shiftOrbit (m : Model) : Set Phase :=
  closure (range (fun i : ℤ ↦ i • m.shift))

def angleKernel (m : Model) (γ : Coeff) : AddSubgroup Phase :=
  m.group ⊓ (evalChar γ).ker

/-- Kernel sites over a set of ordinary residues. -/
def sites (m : Model) (γ : Coeff) (A : Set Phase) : Set (angleKernel m γ) :=
  {k | project m.ordinaryCoordinate (k : Phase) ∈ A}

structure KernelChart (m : Model) (γ : Coeff) where
  lift : ℝ →+ Phase
  continuous_lift : Continuous lift
  lift_mem : ∀ t, lift t ∈ ordinaryKernel m
  angle_lift : ∀ t : ℝ, characterValue γ (lift t) = (t : Torus)
  haar : Measure (angleKernel m γ)
  isHaar : haar.IsAddHaarMeasure
  mass : haar univ = 1
  double_nonsingular : QuasiMeasurePreserving (fun k ↦ k+k) haar haar

variable {m : Model} {γ : Coeff} {lo hi : ℝ}

def KernelChart.turn (C : KernelChart m γ) : angleKernel m γ :=
  ⟨C.lift 1, (C.lift_mem 1).1, (C.angle_lift 1).trans (AddCircle.coe_period (p := (1 : ℝ)))⟩

def KernelChart.target (C : KernelChart m γ) (i : ℤ) (h k : angleKernel m γ) :
    angleKernel m γ :=
  k+k-h+i • C.turn

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- In the pure real and angular intervals the conditional rank only uses the
kernel site. Its eligible bins are invariant under the identity component. -/
structure KernelRank (W : PureStrip m lo hi) (C : KernelChart m W.character) where
  rank : angleKernel m W.character → ℝ
  measurable_rank : Measurable rank
  represents : ∀ᵐ x ∂volume.restrict (Ioo lo hi), ∀ᵐ t ∂volume.restrict (Ioo W.left W.right),
    ∀ᵐ k ∂C.haar, k ∈ sites m W.character W.residues →
      ∀ᵐ r ∂(layerRanks m.law W.colour).condKernel (x,C.lift t+(k : Phase)), r = rank k
  atomless : ∀ r, C.haar {k ∈ sites m W.character W.residues | rank k = r} = 0
  invariant : ∀ v ∈ connectedComponent (0 : angleKernel m W.character), ∀ᵐ k ∂C.haar,
    k ∈ sites m W.character W.residues → rank (k+v) = rank k
  progressions : let S := sites m W.character W.residues
    ∀ᵐ p ∂C.haar.prod C.haar, p.1 ∈ S → p.2 ∈ S → p.2+p.2-p.1 ∈ S →
      ¬ (rank p.1 < rank p.2 ∧ rank p.2 < rank (p.2+p.2-p.1) ∨
        rank (p.2+p.2-p.1) < rank p.2 ∧ rank p.2 < rank p.1)

end
end Submission.Lib.StationaryArcKernels
