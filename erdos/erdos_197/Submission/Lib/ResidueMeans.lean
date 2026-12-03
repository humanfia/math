import Submission.Lib.RankedDilation

/-!
Ordinary common-rank intervals and the logarithmic mean on a dyadic band.
A countable family of measurable rational-band tests describes open real sections
simultaneously in the retained state and the ordinary residue.
-/

namespace Submission.Lib.ResidueMeans

open MeasureTheory Set Submission.Lib.RankedDilation
open scoped ENNReal
noncomputable section

/-- Real layers contained in a rational band of positive mass and one supported rank. -/
def commonOpen (Q : Law) (H : Measure Phase) (c : Bool) (s : Phase) : Set ℝ :=
  {x | ∃ a b : ℚ, 0 < a ∧ x ∈ Ioo (a : ℝ) b ∧ s ∈ common Q H c (Ioo (a : ℝ) b)}

/-- Measurable domains for a countable list of rational intervals. -/
structure BandFamily (X : System) where
  active : ℚ → ℚ → Set (X.states × Phase)
  measurable_active : ∀ a b, MeasurableSet (active a b)

def BandFamily.region {X : System} (F : BandFamily X) (P : X.states) (s : Phase) : Set ℝ :=
  {x | ∃ a b : ℚ, 0 < a ∧ x ∈ Ioo (a : ℝ) b ∧ (P, s) ∈ F.active a b}

def BandFamily.Covariant {X : System} (F : BandFamily X) (H : Measure Phase) : Prop :=
  ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H,
    F.region (X.step P) s = (fun x : ℝ ↦ 2 * x) ⁻¹' F.region P s

def BoundedComponents (O : Set ℝ) : Prop :=
  ∀ x ∈ O, ∃ a b : ℝ, 0 < a ∧ a < b ∧ connectedComponentIn O x = Ioo a b

def StrictComponentMeans (O : Set ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ O, ∀ a b : ℝ, 0 < a → a < b → connectedComponentIn O x = Ioo a b →
    (∫ y in Ioo a b, (w y - 1/2) / y) < 0

/-- A jointly measurable representative of the colour weight in the ordinary law of each state. -/
def IsOrdinaryWeight (X : System) (m : Model) (c : Bool) (w : X.states × ℝ × Phase → ℝ) : Prop :=
  Measurable w ∧ (∀ v, w v ∈ Icc 0 1) ∧
    ∀ P : X.states, ∀ᵐ u ∂(ProbabilityTheory.expMeasure 1).prod m.ordinaryHaar,
      w (P, u) = weight (projectLaw m.ordinaryCoordinate P.1) m.ordinaryHaar c u

def WeightCovariant (X : System) (H : Measure Phase) (w : X.states × ℝ × Phase → ℝ) : Prop :=
  ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂H, ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
    w (X.step P, x, s) = w (P, 2*x, s)

/-- Normalized logarithmic measure on (1,2), via the logarithm to base two. -/
def logBand : Measure ℝ :=
  Measure.map (fun t : ℝ ↦ (2 : ℝ) ^ t) (volume.restrict (Ioo (0 : ℝ) 1))

def bandMean (X : System) (w : X.states × ℝ × Phase → ℝ) (s : Phase) : ℝ :=
  ∫ z : X.states × ℝ, w (z.1, z.2, s) ∂(X.invariant : Measure X.states).prod logBand

end
end Submission.Lib.ResidueMeans
