-- Adapted from: here:root
import Mathlib

/-!
Shared statement vocabulary for Erdős 197. The phase model, empirical limits,
rank labels and counts follow the problem's RankLimits, EnumerationPhaseModel,
RankLabel and EnumerationPhaseLimit modules. Dilation, descendance, stability
and the ordinary sections follow the supplied Descendants, RankLaws,
ResidueSections, LayerRanks and RetainedWidths blueprints.
-/

namespace Submission.Lib.RankedDilation

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

abbrev Phase := ℕ → AddCircle (1 : ℝ)
abbrev Entry := (ℝ × Phase) × Bool × ℝ
abbrev Law := ProbabilityMeasure Entry

def AvoidingPartition (e : Bool → ℕ → ℕ) : Prop :=
  ((∀ c, Function.Injective (e c)) ∧ Disjoint (range (e false)) (range (e true)) ∧
    range (e false) ∪ range (e true) = Ioi 0) ∧
  ∀ c, ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ e c i ≠ e c k ∧ e c i + e c k = e c j + e c j

structure Model where
  scale : ℕ → ℝ
  frequency : ℕ → Phase
  group : AddSubgroup Phase
  shift : Phase
  haar : Measure Phase
  law : Law
  ordinaryCoordinate : ℕ → ℕ

def characterValue (γ : ℕ →₀ ℤ) (p : Phase) : AddCircle (1 : ℝ) :=
  γ.sum (fun i a ↦ a • p i)

def rankAt (row : ℕ → ℕ) (scale : ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, Real.exp (-(row j : ℝ) / scale)) / scale

def rankMarginal (μ : Measure Entry) (c : Bool) : Measure ℝ :=
  Measure.map (fun u ↦ u.2.2) (μ.restrict {u | u.2.1 = c})

def Model.Realizes (m : Model) (e : Bool → ℕ → ℕ) : Prop :=
  (∀ j, 0 < m.scale j) ∧ Tendsto m.scale atTop atTop ∧
  IsClosed (m.group : Set Phase) ∧ m.shift ∈ m.group ∧
  m.haar univ = 1 ∧ (∀ᵐ p ∂m.haar, p ∈ m.group) ∧
  (∀ p ∈ m.group, Measure.map (fun q ↦ p + q) m.haar = m.haar) ∧
  Tendsto m.frequency atTop (𝓝 m.shift) ∧
  (∀ j d : ℕ, m.frequency j (m.ordinaryCoordinate d) =
    ((1 / ((d : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ))) ∧
  (∀ γ : ℕ →₀ ℤ, let rate := fun j ↦ m.scale j * ‖characterValue γ (m.frequency j)‖
    ((∀ p ∈ m.group, characterValue γ p = 0) → Tendsto rate atTop (𝓝 0)) ∧
    ((∃ p ∈ m.group, characterValue γ p ≠ 0) → Tendsto rate atTop atTop)) ∧
  Measure.map Prod.fst (m.law : Measure Entry) = (ProbabilityTheory.expMeasure 1).prod m.haar ∧
  (∀ c, ∃ mass ∈ Icc (0 : ℝ) 1,
    rankMarginal m.law c = volume.restrict (Icc 0 mass)) ∧
  ∀ test : BoundedContinuousFunction Entry ℝ,
    Tendsto (fun j ↦ (∑' u : Bool × ℕ,
      let n := e u.1 u.2
      let x := (n : ℝ) / m.scale j
      Real.exp (-x) * test ((x, n • m.frequency j), u.1, rankAt (e u.1) (m.scale j) u.2)) /
        m.scale j) atTop (𝓝 (∫ u, test u ∂(m.law : Measure Entry)))

structure Label where
  colour : Bool
  realLower : ℚ
  realUpper : ℚ
  rankLower : ℚ
  rankUpper : ℚ

def Label.window (l : Label) : Set Entry :=
  {u | 0 < u.1.1 ∧ u.1.1 ∈ Ioo (l.realLower : ℝ) l.realUpper ∧
    u.2.1 = l.colour ∧ u.2.2 ∈ Ioo (l.rankLower : ℝ) l.rankUpper}

def Label.weight (l : Label) (e : Bool → ℕ → ℕ) (scale : ℝ) (n : ℤ) : ℝ := by
  classical
  exact if 0 < n ∧ n.toNat ∈ range (e l.colour) ∧
    (n : ℝ) / scale ∈ Ioo (l.realLower : ℝ) l.realUpper ∧
    rankAt (e l.colour) scale (Function.invFun (e l.colour) n.toNat) ∈
      Ioo (l.rankLower : ℝ) l.rankUpper then 1 else 0

def Label.density (l : Label) (m : Model) (u : ℝ × Phase) : ℝ :=
  let μ := (m.law : Measure Entry).restrict l.window
  ((Measure.map Prod.fst μ).rnDeriv ((ProbabilityTheory.expMeasure 1).prod m.haar) u).toReal

def reflect {α : Type} [AddGroup α] (a b : α) := b + b - a

def Model.Counts (m : Model) (e : Bool → ℕ → ℕ) : Prop :=
  let base := (volume.restrict (Ioi (0 : ℝ))).prod m.haar
  ∀ l₁ l₂ l₃ : Label,
    Tendsto (fun j ↦ (∑' z : ℤ × ℤ,
      l₁.weight e (m.scale j) z.1 * l₂.weight e (m.scale j) z.2 *
        l₃.weight e (m.scale j) (reflect z.1 z.2)) / m.scale j ^ 2) atTop
      (𝓝 (∫ z, l₁.density m z.1 * l₂.density m z.2 *
        (Ioi (0 : ℝ)).indicator (fun _ ↦ l₃.density m (reflect z.1 z.2))
          (reflect z.1 z.2).1 ∂base.prod base))

def Model.Full (m : Model) (e : Bool → ℕ → ℕ) : Prop :=
  m.Realizes e ∧ m.Counts e ∧ (∀ j, ∃ k : ℕ, m.scale j = (2 : ℝ) ^ k) ∧
  ∀ (γ : ℕ →₀ ℤ) (n : ℕ), 0 < n → ∃ η : ℕ →₀ ℤ,
    ∀ p ∈ m.group, n • characterValue η p = characterValue γ p

def project (i : ℕ → ℕ) (p : Phase) : Phase := fun j ↦ p (i j)

def projectLaw (i : ℕ → ℕ) (μ : Law) : Law :=
  μ.map (fun u ↦ ((u.1.1, project i u.1.2), u.2))

def Model.ordinaryHaar (m : Model) : Measure Phase :=
  Measure.map (project m.ordinaryCoordinate) m.haar

def IsFactor (source target : Model) (i : ℕ → ℕ) : Prop :=
  project i '' (source.group : Set Phase) = target.group ∧
  project i source.shift = target.shift ∧
  ∀ p ∈ source.group, ∀ d, p (source.ordinaryCoordinate d) =
    project i p (target.ordinaryCoordinate d)

def dilate (t : ℝ) (P : Law) : Measure Entry :=
  let μ := (P : Measure Entry).withDensity
    (fun u ↦ ENNReal.ofReal (Real.exp (u.1.1 - u.1.1 / t) / t))
  Measure.map (fun u ↦ ((u.1.1 / t, u.1.2), u.2.1,
    (rankMarginal μ u.2.1 (Iio u.2.2)).toReal)) μ

def Accumulates (source limit : Law) : Prop :=
  ∃ (seq : ℕ → Law) (k : ℕ → ℕ), StrictMono k ∧ Tendsto seq atTop (𝓝 limit) ∧
    ∀ j, (seq j : Measure Entry) = dilate ((2 : ℝ)⁻¹ ^ k j) source

def Descends (d m : Model) : Prop :=
  ∃ i : ℕ → ℕ, IsFactor d m i ∧ Accumulates m.law (projectLaw i d.law)

def bandRanks (P : Law) (c : Bool) (I : Set ℝ) : Measure (Phase × ℝ) :=
  Measure.map (fun u ↦ (u.1.2, u.2.2))
    ((P : Measure Entry).restrict {u | u.1.1 ∈ I ∧ u.2.1 = c})

private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def absent (P : Law) (haar : Measure Phase) (c : Bool) (I : Set ℝ) : Set Phase :=
  {p | (Measure.map Prod.fst (bandRanks P c I)).rnDeriv haar p = 0}

def common (P : Law) (haar : Measure Phase) (c : Bool) (I : Set ℝ) : Set Phase :=
  {p | 0 < (Measure.map Prod.fst (bandRanks P c I)).rnDeriv haar p ∧
    ∃ r : ℝ, ∀ᵐ v ∂(bandRanks P c I).condKernel p, v = r}

def stable (P : Law) (haar : Measure Phase) (c : Bool) (I : Set ℝ) : Set Phase :=
  absent P haar c I ∪ common P haar c I

def Model.stabilityMass (m : Model) : ℝ≥0∞ :=
  m.haar (stable m.law m.haar false univ) + m.haar (stable m.law m.haar true univ) +
  m.haar (absent m.law m.haar false univ) + m.haar (absent m.law m.haar true univ)

def Model.Maximal (m : Model) (e : Bool → ℕ → ℕ) : Prop :=
  ∀ d : Model, d.Full e → Descends d m → d.stabilityMass ≤ m.stabilityMass

/-- Absence and single-rank support on an old band persist on the full new axis. -/
def Inherits (old newLaw : Law) (haar : Measure Phase) (band : Set ℝ) : Prop :=
  ∀ c, ∀ᵐ p ∂haar,
    (p ∈ absent old haar c band → p ∈ absent newLaw haar c univ) ∧
    (p ∈ stable old haar c band → p ∈ stable newLaw haar c univ)

def Model.Regular (m : Model) : Prop :=
  (∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ))) ∧
  let joint := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
  let projected := Measure.map (project m.ordinaryCoordinate) (m.haar.restrict joint)
  ∀ᵐ s ∂m.ordinaryHaar, 0 < projected.rnDeriv m.ordinaryHaar s

def Model.WideBandExclusion (m : Model) : Prop :=
  let μ := projectLaw m.ordinaryCoordinate m.law
  ∀ a b : ℝ, 0 < a → 8 * a < b →
    m.ordinaryHaar (common μ m.ordinaryHaar false (Ioo a b) ∩
      common μ m.ordinaryHaar true (Ioo a b)) = 0

def layerRanks (P : Law) (c : Bool) : Measure ((ℝ × Phase) × ℝ) :=
  Measure.map (fun u ↦ (u.1, u.2.2)) ((P : Measure Entry).restrict {u | u.2.1 = c})

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def weight (P : Law) (haar : Measure Phase) (c : Bool) (u : ℝ × Phase) : ℝ :=
  ((Measure.map Prod.fst (layerRanks P c)).rnDeriv ((ProbabilityTheory.expMeasure 1).prod haar) u).toReal

def LayerCommon (P : Law) (haar : Measure Phase) (c : Bool) (u : ℝ × Phase) : Prop :=
  weight P haar c u = 0 ∨ ∃ r : ℝ, ∀ᵐ v ∂(layerRanks P c).condKernel u, v = r

def Model.LayerExclusion (m : Model) : Prop :=
  let P := projectLaw m.ordinaryCoordinate m.law
  m.ordinaryHaar {s | ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
    ¬ LayerCommon P m.ordinaryHaar false (x,s) ∧ ¬ LayerCommon P m.ordinaryHaar true (x,s)} = 0

structure System where
  states : Set Law
  step : states ≃ₜ states
  invariant : ProbabilityMeasure states

/-- A recurrent family on the retained group, with a full maximal lift of each state. -/
def System.Retained (X : System) (m : Model) (e : Bool → ℕ → ℕ) : Prop :=
  IsCompact X.states ∧ Ergodic X.step (X.invariant : Measure X.states) ∧
  ∀ P : X.states,
    ((X.step P).1 : Measure Entry) = dilate 2 P.1 ∧
    (∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun j ↦ (X.step^[k j]) P) atTop (𝓝 P)) ∧
    Accumulates m.law P.1 ∧ Inherits m.law P.1 m.haar univ ∧
    ∃ (d : Model) (i : ℕ → ℕ), d.Full e ∧ d.Maximal e ∧ IsFactor d m i ∧ projectLaw i d.law = P.1

/-- A positive set of ordinary residues with one common colour and a balanced varying colour. -/
def System.Mixed (X : System) (m : Model) (c : Bool) (A : Set Phase) : Prop :=
  MeasurableSet A ∧ 0 < m.ordinaryHaar A ∧
  ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar.restrict A,
    let μ := projectLaw m.ordinaryCoordinate P.1
    s ∈ common μ m.ordinaryHaar c (Ioi 0) ∧
      ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
        weight μ m.ordinaryHaar (!c) (x,s) = 1 / 2 ∧ ¬ LayerCommon μ m.ordinaryHaar (!c) (x,s)

end
end Submission.Lib.RankedDilation
