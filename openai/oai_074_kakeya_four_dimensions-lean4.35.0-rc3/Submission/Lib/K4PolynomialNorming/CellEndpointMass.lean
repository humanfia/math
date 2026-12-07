/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory

namespace Submission.Lib.K4PolynomialNorming

/-- Cell mass ceilings suffice for an endpoint obstruction. Large-minor
cells are enlarged before applying the regular-region volume estimate;
the actual observation law can be singular. -/
theorem finite_cell_endpoint_mass_bound
    {Ω X Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (I : Finset ι)
    (events : ι → Set Ω) (cells : ι → Set X) (z : Ω → X)
    (Ψ : X → Y) (minor : X → ℝ) (T Tplus : Set Y)
    (J K : ℝ) (smallMass imageBound : ENNReal)
    (hmeas : ∀ i ∈ I, MeasurableSet (cells i))
    (hdisj : (I : Set ι).PairwiseDisjoint cells)
    (hcell : ∀ i ∈ I, ∀ w ∈ events i, z w ∈ cells i)
    (hcap : ∀ i ∈ I, μ (events i) ≤ ENNReal.ofReal K * ν (cells i))
    (hsuccess : ∀ i ∈ I, ∀ w ∈ events i, Ψ (z w) ∈ T)
    (hvariation : ∀ i ∈ I, ∀ x ∈ cells i, ∀ y ∈ cells i, |minor y - minor x| ≤ J)
    (henlarge : ∀ i ∈ I, ∀ x ∈ cells i, ∀ y ∈ cells i, Ψ y ∈ T → Ψ x ∈ Tplus)
    (hsmall : μ {w | w ∈ ⋃ i ∈ I, events i ∧ |minor (z w)| ≤ 2 * J} ≤ smallMass)
    (hvolume : ∀ U : Set X, MeasurableSet U → MapsTo Ψ U Tplus →
      (∀ x ∈ U, J ≤ |minor x|) → ENNReal.ofReal J * ν U ≤ imageBound) :
    ENNReal.ofReal J * μ (⋃ i ∈ I, events i) ≤
      ENNReal.ofReal J * smallMass + ENNReal.ofReal K * imageBound := by
  classical
  let large := I.filter (fun i => ∃ w ∈ events i, 2 * J < |minor (z w)|)
  let U : Set X := ⋃ i ∈ large, cells i
  have hlargeI : large ⊆ I := Finset.filter_subset _ _
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ (fun i hi => hmeas i (hlargeI hi))
  have hmaps : MapsTo Ψ U Tplus := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw, _⟩ := (Finset.mem_filter.mp hi).2
    exact henlarge i (hlargeI hi) x hxi (z w) (hcell i (hlargeI hi) w hw)
      (hsuccess i (hlargeI hi) w hw)
  have hregular : ∀ x ∈ U, J ≤ |minor x| := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw, hbig⟩ := (Finset.mem_filter.mp hi).2
    have hv := hvariation i (hlargeI hi) x hxi (z w) (hcell i (hlargeI hi) w hw)
    have ht := abs_add_le (minor x) (minor (z w) - minor x)
    have heq : minor x + (minor (z w) - minor x) = minor (z w) := by ring
    rw [heq] at ht
    linarith
  have hdisj' : (large : Set ι).PairwiseDisjoint cells := by
    intro i hi j hj hij
    exact hdisj (hlargeI hi) (hlargeI hj) hij
  have hvolsum : ν U = ∑ i ∈ large, ν (cells i) :=
    measure_biUnion_finset hdisj' (fun i hi => hmeas i (hlargeI hi))
  have hlargecover : {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} ⊆
      ⋃ i ∈ large, events i := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp hw.1
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, w, hwi, hw.2⟩, hwi⟩
  have hlargeMass : μ {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} ≤
      ENNReal.ofReal K * ν U := by
    calc
      _ ≤ μ (⋃ i ∈ large, events i) := measure_mono hlargecover
      _ ≤ ∑ i ∈ large, μ (events i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ large, ENNReal.ofReal K * ν (cells i) :=
        Finset.sum_le_sum fun i hi => hcap i (hlargeI hi)
      _ = _ := by rw [hvolsum, Finset.mul_sum]
  have hlargeWeighted : ENNReal.ofReal J *
      μ {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} ≤
        ENNReal.ofReal K * imageBound := by
    calc
      _ ≤ ENNReal.ofReal J * (ENNReal.ofReal K * ν U) := by gcongr
      _ = ENNReal.ofReal K * (ENNReal.ofReal J * ν U) := by ac_rfl
      _ ≤ _ := by gcongr <;> exact hvolume U hUm hmaps hregular
  have hcover : (⋃ i ∈ I, events i) ⊆
      {w | w ∈ ⋃ i ∈ I, events i ∧ |minor (z w)| ≤ 2 * J} ∪
        {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} := by
    intro w hw
    by_cases h : |minor (z w)| ≤ 2 * J
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, lt_of_not_ge h⟩
  have hmass : μ (⋃ i ∈ I, events i) ≤
      μ {w | w ∈ ⋃ i ∈ I, events i ∧ |minor (z w)| ≤ 2 * J} +
        μ {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} :=
    (measure_mono hcover).trans (measure_union_le _ _)
  calc
    _ ≤ ENNReal.ofReal J *
        (μ {w | w ∈ ⋃ i ∈ I, events i ∧ |minor (z w)| ≤ 2 * J} +
          μ {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|}) := by gcongr
    _ = ENNReal.ofReal J * μ {w | w ∈ ⋃ i ∈ I, events i ∧ |minor (z w)| ≤ 2 * J} +
        ENNReal.ofReal J * μ {w | w ∈ ⋃ i ∈ I, events i ∧ 2 * J < |minor (z w)|} := by
      rw [mul_add]
    _ ≤ _ := by gcongr

end Submission.Lib.K4PolynomialNorming
