-- Adapted from: here:o012
import Submission.Lib.RankedDilation

/-!
Ordinary fibres, conditional colour weights and half-arcs for a ranked phase law.
The jointly measurable weight construction is from x0010's Weights.lean on o012.
-/

namespace Submission.Lib.ResidueArcs

open MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation
noncomputable section

/-- Disintegrate the joint distribution of the ordinary residue and the retained phase.
In a full model the phase marginal is the model's Haar probability. -/
def fibre (m : Model) : Kernel Phase Phase :=
  let f (u : Entry) := (project m.ordinaryCoordinate u.1.2, u.1.2)
  let ν := (m.law : Measure Entry).map f
  letI : IsFiniteMeasure ν := (m.law : Measure Entry).isFiniteMeasure_map f
  ν.condKernel

theorem fibre_markov (m : Model) : IsMarkovKernel (fibre m) := by
  delta fibre
  infer_instance

private def lawKernel : Kernel Law Entry :=
  ⟨fun P ↦ (P : Measure Entry), measurable_subtype_coe⟩

private local instance : IsMarkovKernel lawKernel := ⟨fun P ↦ P.property⟩

private def baseColour (c : Bool) : Kernel Law (ℝ × Phase) :=
  let restricted := lawKernel.restrict (show MeasurableSet {u : Entry | u.2.1 = c} from
    measurable_snd.fst (measurableSet_singleton c))
  (restricted.map (fun u : Entry ↦ (u.1, u.2.2))).fst

/-- Version of the retained colour weight measurable in the law as well as the base. -/
def sectionWeight (m : Model) (P : Law) (c : Bool) (u : ℝ × Phase) : ℝ :=
  ((baseColour c).rnDeriv (Kernel.const Law ((expMeasure 1).prod m.haar)) P u).toReal

theorem measurable_sectionWeight (m : Model) (c : Bool) :
    Measurable (fun z : Law × ℝ × Phase ↦ sectionWeight m z.1 c z.2) :=
  (Kernel.measurable_rnDeriv _ _).ennreal_toReal

theorem sectionWeight_eq_weight (m : Model) [IsFiniteMeasure m.haar] (P : Law) (c : Bool) :
    sectionWeight m P c =ᵐ[(expMeasure 1).prod m.haar] weight P m.haar c := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let : IsFiniteKernel (baseColour c) := by delta baseColour; infer_instance
  have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := baseColour c)
    (η := Kernel.const Law ((expMeasure 1).prod m.haar)) (a := P)
  have hbase : baseColour c P = (layerRanks P c).fst := by
    delta baseColour
    rw [Kernel.fst_apply, Kernel.map_apply _ (by fun_prop), Kernel.restrict_apply]
    rfl
  rw [hbase] at h
  exact h.mono fun _ heq ↦ congrArg ENNReal.toReal heq

/-- The colour indicator agrees with a half-arc of a uniformly distributed character. -/
def IsHalfArc (ν : Measure Phase) (f : Phase → ℝ) : Prop :=
  ∃ (γ : ℕ →₀ ℤ) (cut : ℝ), ν.map (characterValue γ) = volume ∧
    let arc := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo cut (cut + 1 / 2)
    ∀ᵐ z ∂ν, f z = arc.indicator (fun _ ↦ (1 : ℝ)) (characterValue γ z)

/-- Half-arc representation at every typical balanced layer of noncommon angular rank. -/
def BalancedArcs (m : Model) (P : Law) (c : Bool) : Prop :=
  ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1,
    let ordinary := projectLaw m.ordinaryCoordinate P
    weight ordinary m.ordinaryHaar c (x,s) = 1 / 2 ∧
      ¬ LayerCommon ordinary m.ordinaryHaar c (x,s) →
    IsHalfArc (fibre m s) (fun z ↦ sectionWeight m P c (x,z))

/-- The single-law assertion in System.Mixed, with the common colour c. -/
def MixedAt (m : Model) (P : Law) (c : Bool) (A : Set Phase) : Prop :=
  ∀ᵐ s ∂m.ordinaryHaar.restrict A,
    let ordinary := projectLaw m.ordinaryCoordinate P
    s ∈ common ordinary m.ordinaryHaar c (Ioi 0) ∧
      ∀ᵐ x ∂expMeasure 1, weight ordinary m.ordinaryHaar (!c) (x,s) = 1 / 2 ∧
        ¬ LayerCommon ordinary m.ordinaryHaar (!c) (x,s)

/-- A measurable set representing the colour on a deterministic layer. -/
def region (m : Model) (P : Law) (c : Bool) (x : ℝ) : Set Phase :=
  {z | 1 / 2 < sectionWeight m P c (x,z)}

end
end Submission.Lib.ResidueArcs
