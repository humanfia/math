-- Adapted from: here:o010
import Submission.Lib.RankedDilation

/-!
Half-arcs of the conditional phase law on one ordinary residue, as in sections
5, 8 and 9 of the supplied proof. Cuts give the start of the open arc of colour
false, measured in turns of the character.
-/

namespace Submission.Lib.LayerHalfArcs

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation
noncomputable section

/-- Conditional law of the full phase given its ordinary residue. For a full
model this is Haar probability on the corresponding connected coset. -/
def fibreLaw (m : Model) (s : Phase) : Measure Phase :=
  let f := fun u : Entry ↦ (project m.ordinaryCoordinate u.1.2, u.1.2)
  let μ := Measure.map f (m.law : Measure Entry)
  letI : IsFiniteMeasure μ := (m.law : Measure Entry).isFiniteMeasure_map f
  μ.condKernel s

def NontrivialOnConnected (m : Model) (γ : ℕ →₀ ℤ) : Prop :=
  ∃ p ∈ connectedComponent (0 : m.group), characterValue γ (p : Phase) ≠ 0

/-- The full-phase weight of colour false is the indicator of the specified
half-arc, almost everywhere on the residue fibre at this real layer. -/
def ArcAt (m : Model) (s : Phase) (x : ℝ) (γ : ℕ →₀ ℤ) (cut : AddCircle (1 : ℝ)) : Prop :=
  let arc := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo (0 : ℝ) (1 / 2)
  ∀ᵐ p ∂fibreLaw m s, weight m.law m.haar false (x, p) =
    arc.indicator (fun _ ↦ (1 : ℝ)) (characterValue γ p - cut)

def BothVary (m : Model) (s : Phase) (x : ℝ) : Prop :=
  let P := projectLaw m.ordinaryCoordinate m.law
  ¬ LayerCommon P m.ordinaryHaar false (x, s) ∧ ¬ LayerCommon P m.ordinaryHaar true (x, s)

/-- Along one dense flow, the width fixes the positively oriented character on
the connected component. One ambient representative per width suffices. The
colour at a jointly stable phase determines which pairs of tiles can be
reflected. All lengths in the inequality are lengths on the unwrapped line. -/
structure ReflectedLayers (m : Model) (s : Phase) where
  width : ℝ → ℝ
  cut : ℝ → AddCircle (1 : ℝ)
  colour : ℝ → Bool
  characterOfWidth : ℝ → (ℕ →₀ ℤ)
  measurable_width : Measurable width
  measurable_cut : Measurable cut
  measurable_colour : Measurable colour
  represents : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < width x ∧
    NontrivialOnConnected m (characterOfWidth (width x)) ∧
    ArcAt m s x (characterOfWidth (width x)) (cut x)
  reflects : ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
    0 < p.1 → 0 < p.2 → colour p.1 = colour p.2 → 0 < 2 * p.2 - p.1 →
      let r := 2 * p.2 - p.1
      2 * width p.2 + width p.1 ≤ 3 * width r ∧
        (width p.1 = width p.2 → width p.2 = width r → cut r = cut p.2 + cut p.2 - cut p.1)

end
end Submission.Lib.LayerHalfArcs
