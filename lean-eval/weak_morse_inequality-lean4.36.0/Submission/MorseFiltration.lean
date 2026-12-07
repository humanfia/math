import Submission.MorseHandle
import Mathlib.Data.Finset.Sort

open LeanEval.Geometry.WeakMorseInequality
open scoped ContDiff Manifold Topology

namespace Submission

noncomputable section

namespace MorseFiltration

def criticalValueSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) : Set ℝ :=
  f '' {x | IsCriticalPoint I f x}

theorem finite_criticalValueSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) :
    (criticalValueSet I f).Finite :=
  hf.critical_finite.image f

def criticalValueFinset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) : Finset ℝ :=
  (finite_criticalValueSet hf).toFinset

@[simp]
theorem mem_criticalValueFinset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (t : ℝ) :
    t ∈ criticalValueFinset hf ↔ ∃ x : M, IsCriticalPoint I f x ∧ f x = t := by
  rw [criticalValueFinset, (finite_criticalValueSet hf).mem_toFinset]
  simp only [criticalValueSet, Set.mem_image, Set.mem_setOf_eq]

def orderedCriticalValues
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) : List ℝ :=
  (criticalValueFinset hf).sort

theorem orderedCriticalValues_sorted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) :
    (orderedCriticalValues hf).SortedLT :=
  Finset.sortedLT_sort _

@[simp]
theorem mem_orderedCriticalValues
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (t : ℝ) :
    t ∈ orderedCriticalValues hf ↔ ∃ x : M, IsCriticalPoint I f x ∧ f x = t := by
  rw [orderedCriticalValues, Finset.mem_sort, mem_criticalValueFinset]

theorem exists_strict_terminal_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f) :
    ∃ lower upper : ℝ,
      lower < upper ∧ (∀ x : M, lower < f x) ∧ (∀ x : M, f x < upper) := by
  have hcompact : IsCompact (f '' Set.univ) := isCompact_univ.image hf.smooth.continuous
  obtain ⟨radius, hradius⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hcompact.isBounded
  let bound := |radius| + 1
  refine ⟨-bound, bound, by dsimp [bound]; nlinarith [abs_nonneg radius], ?_, ?_⟩
  · intro x
    have hx := hradius (show f x ∈ f '' Set.univ from ⟨x, Set.mem_univ _, rfl⟩)
    have hnorm : |f x| ≤ radius := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hradiusBound : radius < bound := lt_of_le_of_lt (le_abs_self radius) (by simp [bound])
    have habsBound : |f x| < bound := hnorm.trans_lt hradiusBound
    exact (neg_lt_neg habsBound).trans_le (neg_abs_le (f x))
  · intro x
    have hx := hradius (show f x ∈ f '' Set.univ from ⟨x, Set.mem_univ _, rfl⟩)
    have hnorm : |f x| ≤ radius := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    have hradiusBound : radius < bound := lt_of_le_of_lt (le_abs_self radius) (by simp [bound])
    exact (le_abs_self (f x)).trans_lt (hnorm.trans_lt hradiusBound)

theorem exists_crossing_window (values : Finset ℝ) {lower upper c : ℝ}
    (hc : c ∈ values) (hlower : ∀ d ∈ values, lower < d)
    (hupper : ∀ d ∈ values, d < upper) :
    ∃ a b : ℝ,
      lower < a ∧ a < c ∧ c < b ∧ b < upper ∧
      (∀ d ∈ values, a ≤ d → c ≤ d) ∧
      (∀ d ∈ values, d ≤ b → d ≤ c) := by
  have hcLower := hlower c hc
  have hcUpper := hupper c hc
  have hleft : ∃ a : ℝ, lower < a ∧ a < c ∧ ∀ d ∈ values, a ≤ d → c ≤ d := by
    by_cases hbelow : (values.filter (fun d => d < c)).Nonempty
    · let greatest := (values.filter (fun d => d < c)).max' hbelow
      have hgreatestMem : greatest ∈ values.filter (fun d => d < c) :=
        Finset.max'_mem _ hbelow
      have hgreatestValue : greatest ∈ values := (Finset.mem_filter.mp hgreatestMem).1
      have hgreatestLt : greatest < c := (Finset.mem_filter.mp hgreatestMem).2
      refine ⟨(greatest + c) / 2, by linarith [hlower greatest hgreatestValue], by linarith, ?_⟩
      intro d hd had
      by_contra hdc
      have hdc' : d < c := lt_of_not_ge hdc
      have hdFiltered : d ∈ values.filter (fun e => e < c) := Finset.mem_filter.mpr ⟨hd, hdc'⟩
      have hdGreatest : d ≤ greatest := Finset.le_max' _ _ hdFiltered
      linarith
    · refine ⟨(lower + c) / 2, by linarith, by linarith, ?_⟩
      intro d hd had
      by_contra hdc
      have hdFiltered : d ∈ values.filter (fun e => e < c) :=
        Finset.mem_filter.mpr ⟨hd, lt_of_not_ge hdc⟩
      exact hbelow ⟨d, hdFiltered⟩
  have hright : ∃ b : ℝ, c < b ∧ b < upper ∧ ∀ d ∈ values, d ≤ b → d ≤ c := by
    by_cases habove : (values.filter (fun d => c < d)).Nonempty
    · let least := (values.filter (fun d => c < d)).min' habove
      have hleastMem : least ∈ values.filter (fun d => c < d) := Finset.min'_mem _ habove
      have hleastValue : least ∈ values := (Finset.mem_filter.mp hleastMem).1
      have hcLeast : c < least := (Finset.mem_filter.mp hleastMem).2
      refine ⟨(c + least) / 2, by linarith, by linarith [hupper least hleastValue], ?_⟩
      intro d hd hdb
      by_contra hcd
      have hcd' : c < d := lt_of_not_ge hcd
      have hdFiltered : d ∈ values.filter (fun e => c < e) := Finset.mem_filter.mpr ⟨hd, hcd'⟩
      have hleastD : least ≤ d := Finset.min'_le _ _ hdFiltered
      linarith
    · refine ⟨(c + upper) / 2, by linarith, by linarith, ?_⟩
      intro d hd hdb
      by_contra hcd
      have hdFiltered : d ∈ values.filter (fun e => c < e) :=
        Finset.mem_filter.mpr ⟨hd, lt_of_not_ge hcd⟩
      exact habove ⟨d, hdFiltered⟩
  obtain ⟨a, hla, hac, ha⟩ := hleft
  obtain ⟨b, hcb, hbu, hb⟩ := hright
  exact ⟨a, b, hla, hac, hcb, hbu, ha, hb⟩

structure CriticalValueFiltration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) where
  values : Finset ℝ
  mem_values : ∀ t : ℝ, t ∈ values ↔ ∃ x : M, IsCriticalPoint I f x ∧ f x = t
  lowerTerminal : ℝ
  upperTerminal : ℝ
  lowerTerminal_lt_upperTerminal : lowerTerminal < upperTerminal
  lowerTerminal_lt : ∀ x : M, lowerTerminal < f x
  lt_upperTerminal : ∀ x : M, f x < upperTerminal
  crossingLower : ↥values → ℝ
  crossingUpper : ↥values → ℝ
  lowerTerminal_lt_crossingLower : ∀ c, lowerTerminal < crossingLower c
  crossingLower_lt_value : ∀ c, crossingLower c < c.1
  value_lt_crossingUpper : ∀ c, c.1 < crossingUpper c
  crossingUpper_lt_upperTerminal : ∀ c, crossingUpper c < upperTerminal
  value_le_of_crossingLower_le : ∀ c d : ↥values, crossingLower c ≤ d.1 → c.1 ≤ d.1
  value_ge_of_le_crossingUpper : ∀ c d : ↥values, d.1 ≤ crossingUpper c → d.1 ≤ c.1
  crossingUpper_lt_crossingLower_of_value_lt :
    ∀ c d : ↥values, c.1 < d.1 → crossingUpper c < crossingLower d

theorem exists_criticalValueFiltration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {f : M → ℝ} (hf : IsMorseFunction I f) :
    Nonempty (CriticalValueFiltration I f) := by
  let values := criticalValueFinset hf
  obtain ⟨lowerTerminal, upperTerminal, hterminals, hlower, hupper⟩ :=
    exists_strict_terminal_bounds hf
  have hlowerValues : ∀ d ∈ values, lowerTerminal < d := by
    intro d hd
    have hd' : d ∈ criticalValueFinset hf := by simpa [values] using hd
    obtain ⟨x, _, rfl⟩ := (mem_criticalValueFinset hf d).mp hd'
    exact hlower x
  have hupperValues : ∀ d ∈ values, d < upperTerminal := by
    intro d hd
    have hd' : d ∈ criticalValueFinset hf := by simpa [values] using hd
    obtain ⟨x, _, rfl⟩ := (mem_criticalValueFinset hf d).mp hd'
    exact hupper x
  have hwindows : ∀ c : ↥values, ∃ a b : ℝ,
      lowerTerminal < a ∧ a < c.1 ∧ c.1 < b ∧ b < upperTerminal ∧
      (∀ d ∈ values, a ≤ d → c.1 ≤ d) ∧
      (∀ d ∈ values, d ≤ b → d ≤ c.1) := by
    intro c
    exact exists_crossing_window values c.2 hlowerValues hupperValues
  choose baseLower baseUpper hwindows using hwindows
  let crossingLower := fun c : ↥values => (baseLower c + c.1) / 2
  let crossingUpper := fun c : ↥values => (c.1 + baseUpper c) / 2
  refine ⟨{
    values := values
    mem_values := mem_criticalValueFinset hf
    lowerTerminal := lowerTerminal
    upperTerminal := upperTerminal
    lowerTerminal_lt_upperTerminal := hterminals
    lowerTerminal_lt := hlower
    lt_upperTerminal := hupper
    crossingLower := crossingLower
    crossingUpper := crossingUpper
    lowerTerminal_lt_crossingLower := fun c => by
      dsimp [crossingLower]
      linarith [(hwindows c).1, (hwindows c).2.1]
    crossingLower_lt_value := fun c => by
      dsimp [crossingLower]
      linarith [(hwindows c).2.1]
    value_lt_crossingUpper := fun c => by
      dsimp [crossingUpper]
      linarith [(hwindows c).2.2.1]
    crossingUpper_lt_upperTerminal := fun c => by
      dsimp [crossingUpper]
      linarith [(hwindows c).2.2.1, (hwindows c).2.2.2.1]
    value_le_of_crossingLower_le := fun c d h => by
      apply (hwindows c).2.2.2.2.1 d d.2
      dsimp [crossingLower] at h
      linarith [(hwindows c).2.1]
    value_ge_of_le_crossingUpper := fun c d h => by
      apply (hwindows c).2.2.2.2.2 d d.2
      dsimp [crossingUpper] at h
      linarith [(hwindows c).2.2.1]
    crossingUpper_lt_crossingLower_of_value_lt := fun c d hcd => by
      have hcBaseLower : c.1 < baseLower d := by
        by_contra h
        have hdc := (hwindows d).2.2.2.2.1 c c.2 (le_of_not_gt h)
        exact (not_le_of_gt hcd) hdc
      have hBaseUpperD : baseUpper c < d.1 := by
        by_contra h
        have hdc := (hwindows c).2.2.2.2.2 d d.2 (le_of_not_gt h)
        exact (not_le_of_gt hcd) hdc
      dsimp [crossingLower, crossingUpper]
      linarith
  }⟩

namespace CriticalValueFiltration

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ}

abbrev CriticalValue (data : CriticalValueFiltration I f) := ↥data.values

def orderedValues (data : CriticalValueFiltration I f) : List ℝ := data.values.sort

theorem orderedValues_sorted (data : CriticalValueFiltration I f) :
    data.orderedValues.SortedLT :=
  Finset.sortedLT_sort _

@[simp]
theorem mem_orderedValues (data : CriticalValueFiltration I f) (t : ℝ) :
    t ∈ data.orderedValues ↔ ∃ x : M, IsCriticalPoint I f x ∧ f x = t := by
  rw [orderedValues, Finset.mem_sort, data.mem_values]

def sublevel (f : M → ℝ) (level : ℝ) : Set M := {x | f x ≤ level}

def lowerStage (data : CriticalValueFiltration I f) (c : data.CriticalValue) : Set M :=
  sublevel f (data.crossingLower c)

def upperStage (data : CriticalValueFiltration I f) (c : data.CriticalValue) : Set M :=
  sublevel f (data.crossingUpper c)

@[simp]
theorem terminalLowerStage_eq_empty (data : CriticalValueFiltration I f) :
    sublevel f data.lowerTerminal = ∅ := by
  ext x
  simp only [sublevel, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact not_le_of_gt (data.lowerTerminal_lt x)

@[simp]
theorem terminalUpperStage_eq_univ (data : CriticalValueFiltration I f) :
    sublevel f data.upperTerminal = Set.univ := by
  ext x
  simp only [sublevel, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact (data.lt_upperTerminal x).le

theorem lowerStage_subset_upperStage (data : CriticalValueFiltration I f)
    (c : data.CriticalValue) : data.lowerStage c ⊆ data.upperStage c := by
  intro x hx
  exact hx.trans (data.crossingLower_lt_value c).le |>.trans
    (data.value_lt_crossingUpper c).le

theorem mem_crossing_iff (data : CriticalValueFiltration I f)
    (c d : data.CriticalValue) :
    data.crossingLower c ≤ d.1 ∧ d.1 ≤ data.crossingUpper c ↔ d = c := by
  constructor
  · intro hd
    apply Subtype.ext
    exact le_antisymm (data.value_ge_of_le_crossingUpper c d hd.2)
      (data.value_le_of_crossingLower_le c d hd.1)
  · rintro rfl
    exact ⟨(data.crossingLower_lt_value d).le, (data.value_lt_crossingUpper d).le⟩

theorem crossingLower_not_mem (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    data.crossingLower c ∉ data.values := by
  intro hlower
  let d : data.CriticalValue := ⟨data.crossingLower c, hlower⟩
  exact (not_le_of_gt (data.crossingLower_lt_value c))
    (data.value_le_of_crossingLower_le c d le_rfl)

theorem crossingUpper_not_mem (data : CriticalValueFiltration I f) (c : data.CriticalValue) :
    data.crossingUpper c ∉ data.values := by
  intro hupper
  let d : data.CriticalValue := ⟨data.crossingUpper c, hupper⟩
  exact (not_le_of_gt (data.value_lt_crossingUpper c))
    (data.value_ge_of_le_crossingUpper c d le_rfl)

theorem criticalPoint_mem_crossing_iff (data : CriticalValueFiltration I f)
    (c : data.CriticalValue) {x : M} (hx : IsCriticalPoint I f x) :
    data.crossingLower c ≤ f x ∧ f x ≤ data.crossingUpper c ↔ f x = c.1 := by
  have hvalue : f x ∈ data.values := (data.mem_values (f x)).mpr ⟨x, hx, rfl⟩
  let d : data.CriticalValue := ⟨f x, hvalue⟩
  simpa [d, Subtype.ext_iff] using data.mem_crossing_iff c d

theorem crossingLower_not_criticalValue (data : CriticalValueFiltration I f)
    (c : data.CriticalValue) :
    ¬∃ x : M, IsCriticalPoint I f x ∧ f x = data.crossingLower c := by
  intro h
  exact data.crossingLower_not_mem c ((data.mem_values _).mpr h)

theorem crossingUpper_not_criticalValue (data : CriticalValueFiltration I f)
    (c : data.CriticalValue) :
    ¬∃ x : M, IsCriticalPoint I f x ∧ f x = data.crossingUpper c := by
  intro h
  exact data.crossingUpper_not_mem c ((data.mem_values _).mpr h)

def AreConsecutive (data : CriticalValueFiltration I f)
    (c d : data.CriticalValue) : Prop :=
  c.1 < d.1 ∧ ∀ e : data.CriticalValue, c.1 < e.1 → e.1 < d.1 → False

def CriticalFreeInterval (data : CriticalValueFiltration I f) (a b : ℝ) : Prop :=
  ∀ c : data.CriticalValue, ¬(a ≤ c.1 ∧ c.1 ≤ b)

theorem criticalFree_between_consecutive (data : CriticalValueFiltration I f)
    {c d : data.CriticalValue} (hcd : data.AreConsecutive c d)
    {a b : ℝ} (hca : c.1 < a) (_hab : a ≤ b) (hbd : b < d.1) :
    data.CriticalFreeInterval a b := by
  intro e he
  exact hcd.2 e (hca.trans_le he.1) (he.2.trans_lt hbd)

theorem criticalFree_gap_of_consecutive (data : CriticalValueFiltration I f)
    {c d : data.CriticalValue} (hcd : data.AreConsecutive c d) :
    data.CriticalFreeInterval (data.crossingUpper c) (data.crossingLower d) :=
  data.criticalFree_between_consecutive hcd (data.value_lt_crossingUpper c)
    (data.crossingUpper_lt_crossingLower_of_value_lt c d hcd.1).le
    (data.crossingLower_lt_value d)

def crossingLowerAt (data : CriticalValueFiltration I f) (t : ℝ) : ℝ :=
  if h : t ∈ data.values then data.crossingLower ⟨t, h⟩ else data.lowerTerminal

def crossingUpperAt (data : CriticalValueFiltration I f) (t : ℝ) : ℝ :=
  if h : t ∈ data.values then data.crossingUpper ⟨t, h⟩ else data.upperTerminal

@[simp]
theorem crossingLowerAt_of_mem (data : CriticalValueFiltration I f) {t : ℝ}
    (ht : t ∈ data.values) :
    data.crossingLowerAt t = data.crossingLower ⟨t, ht⟩ := by
  simp [crossingLowerAt, ht]

@[simp]
theorem crossingUpperAt_of_mem (data : CriticalValueFiltration I f) {t : ℝ}
    (ht : t ∈ data.values) :
    data.crossingUpperAt t = data.crossingUpper ⟨t, ht⟩ := by
  simp [crossingUpperAt, ht]

theorem crossingLowerAt_lt_of_lt (data : CriticalValueFiltration I f)
    {c d : ℝ} (hc : c ∈ data.values) (hd : d ∈ data.values) (hcd : c < d) :
    data.crossingLowerAt c < data.crossingLowerAt d := by
  rw [data.crossingLowerAt_of_mem hc, data.crossingLowerAt_of_mem hd]
  exact (data.crossingLower_lt_value ⟨c, hc⟩).trans
    ((data.crossingUpper_lt_crossingLower_of_value_lt ⟨c, hc⟩ ⟨d, hd⟩ hcd).trans'
      (data.value_lt_crossingUpper ⟨c, hc⟩))

theorem crossingUpperAt_lt_of_lt (data : CriticalValueFiltration I f)
    {c d : ℝ} (hc : c ∈ data.values) (hd : d ∈ data.values) (hcd : c < d) :
    data.crossingUpperAt c < data.crossingUpperAt d := by
  rw [data.crossingUpperAt_of_mem hc, data.crossingUpperAt_of_mem hd]
  exact (data.crossingUpper_lt_crossingLower_of_value_lt ⟨c, hc⟩ ⟨d, hd⟩ hcd).trans
    (data.crossingLower_lt_value ⟨d, hd⟩ |>.trans
      (data.value_lt_crossingUpper ⟨d, hd⟩))

def orderedLowerLevels (data : CriticalValueFiltration I f) : List ℝ :=
  data.orderedValues.map data.crossingLowerAt

def orderedUpperLevels (data : CriticalValueFiltration I f) : List ℝ :=
  data.orderedValues.map data.crossingUpperAt

def orderedLowerStages (data : CriticalValueFiltration I f) : List (Set M) :=
  data.orderedLowerLevels.map (sublevel f)

def orderedUpperStages (data : CriticalValueFiltration I f) : List (Set M) :=
  data.orderedUpperLevels.map (sublevel f)

theorem orderedLowerLevels_sorted (data : CriticalValueFiltration I f) :
    data.orderedLowerLevels.SortedLT := by
  rw [List.sortedLT_iff_pairwise, orderedLowerLevels, List.pairwise_map]
  exact data.orderedValues_sorted.pairwise.imp_of_mem (by
    intro c d hc hd hcd
    exact data.crossingLowerAt_lt_of_lt
      ((Finset.mem_sort _).mp hc) ((Finset.mem_sort _).mp hd) hcd)

theorem orderedUpperLevels_sorted (data : CriticalValueFiltration I f) :
    data.orderedUpperLevels.SortedLT := by
  rw [List.sortedLT_iff_pairwise, orderedUpperLevels, List.pairwise_map]
  exact data.orderedValues_sorted.pairwise.imp_of_mem (by
    intro c d hc hd hcd
    exact data.crossingUpperAt_lt_of_lt
      ((Finset.mem_sort _).mp hc) ((Finset.mem_sort _).mp hd) hcd)

@[simp]
theorem length_orderedLowerStages (data : CriticalValueFiltration I f) :
    data.orderedLowerStages.length = data.values.card := by
  simp [orderedLowerStages, orderedLowerLevels, orderedValues, Finset.length_sort]

@[simp]
theorem length_orderedUpperStages (data : CriticalValueFiltration I f) :
    data.orderedUpperStages.length = data.values.card := by
  simp [orderedUpperStages, orderedUpperLevels, orderedValues, Finset.length_sort]

abbrev OrderedIndex (data : CriticalValueFiltration I f) := Fin data.orderedValues.length

def valueAt (data : CriticalValueFiltration I f) (i : data.OrderedIndex) : data.CriticalValue :=
  ⟨data.orderedValues.get i,
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem data.orderedValues i)⟩

theorem valueAt_lt_valueAt (data : CriticalValueFiltration I f)
    {i j : data.OrderedIndex} (hij : i < j) :
    (data.valueAt i).1 < (data.valueAt j).1 :=
  data.orderedValues_sorted.strictMono_get hij

theorem adjacent_valueAt_areConsecutive (data : CriticalValueFiltration I f)
    (i : ℕ) (hi : i + 1 < data.orderedValues.length) :
    data.AreConsecutive (data.valueAt ⟨i, Nat.lt_of_succ_lt hi⟩)
      (data.valueAt ⟨i + 1, hi⟩) := by
  let left : data.OrderedIndex := ⟨i, Nat.lt_of_succ_lt hi⟩
  let right : data.OrderedIndex := ⟨i + 1, hi⟩
  refine ⟨data.valueAt_lt_valueAt (i := left) (j := right) (by simp [left, right]), ?_⟩
  intro e hleft hright
  have heList : e.1 ∈ data.orderedValues := (Finset.mem_sort (· ≤ ·)).mpr e.2
  let orderedIso := data.orderedValues_sorted.getIso data.orderedValues
  let eList : {x // x ∈ data.orderedValues} := ⟨e.1, heList⟩
  let middle : data.OrderedIndex := orderedIso.symm eList
  have hleftMiddle : left < middle := by
    apply (orderedIso.lt_iff_lt).mp
    rw [orderedIso.apply_symm_apply]
    exact hleft
  have hmiddleRight : middle < right := by
    apply (orderedIso.lt_iff_lt).mp
    rw [orderedIso.apply_symm_apply]
    exact hright
  change i < middle.1 at hleftMiddle
  change middle.1 < i + 1 at hmiddleRight
  omega

def firstValue (data : CriticalValueFiltration I f) (h : data.values.Nonempty) :
    data.CriticalValue :=
  ⟨data.values.min' h, Finset.min'_mem _ h⟩

def lastValue (data : CriticalValueFiltration I f) (h : data.values.Nonempty) :
    data.CriticalValue :=
  ⟨data.values.max' h, Finset.max'_mem _ h⟩

theorem criticalFree_initialGap (data : CriticalValueFiltration I f)
    (h : data.values.Nonempty) :
    data.CriticalFreeInterval data.lowerTerminal (data.crossingLower (data.firstValue h)) := by
  intro c hc
  have hfirst : (data.firstValue h).1 ≤ c.1 := Finset.min'_le _ _ c.2
  exact (not_lt_of_ge hfirst) (hc.2.trans_lt (data.crossingLower_lt_value (data.firstValue h)))

theorem criticalFree_finalGap (data : CriticalValueFiltration I f)
    (h : data.values.Nonempty) :
    data.CriticalFreeInterval (data.crossingUpper (data.lastValue h)) data.upperTerminal := by
  intro c hc
  have hlast : c.1 ≤ (data.lastValue h).1 := Finset.le_max' _ _ c.2
  exact (not_lt_of_ge hlast) ((data.value_lt_crossingUpper (data.lastValue h)).trans_le hc.1)

theorem criticalFree_terminalGap_of_values_eq_empty (data : CriticalValueFiltration I f)
    (h : data.values = ∅) :
    data.CriticalFreeInterval data.lowerTerminal data.upperTerminal := by
  intro c _
  have : c.1 ∈ (∅ : Finset ℝ) := by simpa [h] using c.2
  simp at this

theorem lowerTerminal_not_criticalValue (data : CriticalValueFiltration I f) :
    ¬∃ x : M, IsCriticalPoint I f x ∧ f x = data.lowerTerminal := by
  rintro ⟨x, _, hx⟩
  linarith [data.lowerTerminal_lt x]

theorem upperTerminal_not_criticalValue (data : CriticalValueFiltration I f) :
    ¬∃ x : M, IsCriticalPoint I f x ∧ f x = data.upperTerminal := by
  rintro ⟨x, _, hx⟩
  linarith [data.lt_upperTerminal x]

def filtrationLevels (data : CriticalValueFiltration I f) : List ℝ :=
  data.lowerTerminal ::
    (data.orderedValues.flatMap fun t => [data.crossingLowerAt t, data.crossingUpperAt t]) ++
      [data.upperTerminal]

def filtrationStages (data : CriticalValueFiltration I f) : List (Set M) :=
  data.filtrationLevels.map (sublevel f)

@[simp]
theorem length_filtrationLevels (data : CriticalValueFiltration I f) :
    data.filtrationLevels.length = 2 * data.values.card + 2 := by
  simp [filtrationLevels, orderedValues, Finset.length_sort, List.length_flatMap]
  omega

@[simp]
theorem length_filtrationStages (data : CriticalValueFiltration I f) :
    data.filtrationStages.length = 2 * data.values.card + 2 := by
  simp [filtrationStages]

abbrev FiltrationIndex (data : CriticalValueFiltration I f) :=
  Fin (2 * data.values.card + 2)

abbrev AdjacentIndex (data : CriticalValueFiltration I f) :=
  Fin (2 * data.values.card + 1)

private theorem interleaved_get_lower {α β : Type*} (lower upper : α → β)
    (values : List α) (i : Fin values.length) :
    (values.flatMap fun value => [lower value, upper value]).get
      ⟨2 * i.1, by simp; omega⟩ = lower (values.get i) := by
  induction values with
  | nil => exact Fin.elim0 i
  | cons value tail ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa [Nat.mul_add] using ih j

private theorem interleaved_get_upper {α β : Type*} (lower upper : α → β)
    (values : List α) (i : Fin values.length) :
    (values.flatMap fun value => [lower value, upper value]).get
      ⟨2 * i.1 + 1, by simp; omega⟩ = upper (values.get i) := by
  induction values with
  | nil => exact Fin.elim0 i
  | cons value tail ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa [Nat.mul_add] using ih j

def filtrationLevelAt (data : CriticalValueFiltration I f) (i : data.FiltrationIndex) : ℝ :=
  data.filtrationLevels.get ⟨i.1, by rw [length_filtrationLevels]; exact i.2⟩

def lowerTerminalIndex (data : CriticalValueFiltration I f) : data.FiltrationIndex :=
  ⟨0, by omega⟩

def upperTerminalIndex (data : CriticalValueFiltration I f) : data.FiltrationIndex :=
  ⟨2 * data.values.card + 1, by omega⟩

def crossingLowerIndex (data : CriticalValueFiltration I f) (i : data.OrderedIndex) :
    data.FiltrationIndex :=
  ⟨2 * i.1 + 1, by
    have hi : i.1 < data.values.card := by
      simpa [orderedValues, Finset.length_sort] using i.2
    omega⟩

def crossingUpperIndex (data : CriticalValueFiltration I f) (i : data.OrderedIndex) :
    data.FiltrationIndex :=
  ⟨2 * i.1 + 2, by
    have hi : i.1 < data.values.card := by
      simpa [orderedValues, Finset.length_sort] using i.2
    omega⟩

theorem filtrationLevelAt_eq_filtrationLevels_get (data : CriticalValueFiltration I f)
    (i : data.FiltrationIndex) :
    data.filtrationLevelAt i = data.filtrationLevels.get
      ⟨i.1, by rw [length_filtrationLevels]; exact i.2⟩ :=
  rfl

@[simp]
theorem filtrationLevelAt_lowerTerminalIndex (data : CriticalValueFiltration I f) :
    data.filtrationLevelAt data.lowerTerminalIndex = data.lowerTerminal := by
  simp [filtrationLevelAt, lowerTerminalIndex, filtrationLevels]

@[simp]
theorem filtrationLevelAt_crossingLowerIndex (data : CriticalValueFiltration I f)
    (i : data.OrderedIndex) :
    data.filtrationLevelAt (data.crossingLowerIndex i) = data.crossingLower (data.valueAt i) := by
  have hindex : 2 * i.1 <
      (data.orderedValues.flatMap fun value =>
        [data.crossingLowerAt value, data.crossingUpperAt value]).length := by
    simp
    omega
  have hget :
      (data.lowerTerminal ::
        ((data.orderedValues.flatMap fun value =>
          [data.crossingLowerAt value, data.crossingUpperAt value]) ++
        [data.upperTerminal])).get ⟨2 * i.1 + 1, by simp; omega⟩ =
          data.crossingLower (data.valueAt i) := by
    calc
      _ = ((data.orderedValues.flatMap fun value =>
            [data.crossingLowerAt value, data.crossingUpperAt value]) ++
          [data.upperTerminal]).get ⟨2 * i.1, by simp; omega⟩ := by
            simpa only using List.get_cons_succ
      _ = (data.orderedValues.flatMap fun value =>
            [data.crossingLowerAt value, data.crossingUpperAt value]).get
          ⟨2 * i.1, hindex⟩ := by
            simp only [List.get_eq_getElem]
            rw [List.getElem_append_left hindex]
      _ = data.crossingLowerAt (data.orderedValues.get i) :=
        interleaved_get_lower data.crossingLowerAt data.crossingUpperAt data.orderedValues i
      _ = _ := by
        rw [data.crossingLowerAt_of_mem]
        rfl
  simpa [filtrationLevelAt, crossingLowerIndex, filtrationLevels] using hget

@[simp]
theorem filtrationLevelAt_crossingUpperIndex (data : CriticalValueFiltration I f)
    (i : data.OrderedIndex) :
    data.filtrationLevelAt (data.crossingUpperIndex i) = data.crossingUpper (data.valueAt i) := by
  have hindex : 2 * i.1 + 1 <
      (data.orderedValues.flatMap fun value =>
        [data.crossingLowerAt value, data.crossingUpperAt value]).length := by
    simp
    omega
  have hget :
      (data.lowerTerminal ::
        ((data.orderedValues.flatMap fun value =>
          [data.crossingLowerAt value, data.crossingUpperAt value]) ++
        [data.upperTerminal])).get ⟨(2 * i.1 + 1) + 1, by simp; omega⟩ =
          data.crossingUpper (data.valueAt i) := by
    calc
      _ = ((data.orderedValues.flatMap fun value =>
            [data.crossingLowerAt value, data.crossingUpperAt value]) ++
          [data.upperTerminal]).get ⟨2 * i.1 + 1, by simp; omega⟩ := by
            simpa only using List.get_cons_succ
      _ = (data.orderedValues.flatMap fun value =>
            [data.crossingLowerAt value, data.crossingUpperAt value]).get
          ⟨2 * i.1 + 1, hindex⟩ := by
            simp only [List.get_eq_getElem]
            rw [List.getElem_append_left hindex]
      _ = data.crossingUpperAt (data.orderedValues.get i) :=
        interleaved_get_upper data.crossingLowerAt data.crossingUpperAt data.orderedValues i
      _ = _ := by
        rw [data.crossingUpperAt_of_mem]
        rfl
  simpa [filtrationLevelAt, crossingUpperIndex, filtrationLevels] using hget

@[simp]
theorem filtrationLevelAt_upperTerminalIndex (data : CriticalValueFiltration I f) :
    data.filtrationLevelAt data.upperTerminalIndex = data.upperTerminal := by
  have hlength :
      (data.orderedValues.flatMap fun value =>
        [data.crossingLowerAt value, data.crossingUpperAt value]).length =
          2 * data.values.card := by
    simp [orderedValues, Finset.length_sort]
    omega
  have hget :
      (data.lowerTerminal ::
        ((data.orderedValues.flatMap fun value =>
          [data.crossingLowerAt value, data.crossingUpperAt value]) ++
        [data.upperTerminal])).get ⟨2 * data.values.card + 1, by simp [hlength]⟩ =
          data.upperTerminal := by
    calc
      _ = ((data.orderedValues.flatMap fun value =>
            [data.crossingLowerAt value, data.crossingUpperAt value]) ++
          [data.upperTerminal]).get ⟨2 * data.values.card, by simp [hlength]⟩ := by
            simpa only using List.get_cons_succ
      _ = _ := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right]
        · simp [hlength]
        · omega
  simpa [filtrationLevelAt, upperTerminalIndex, filtrationLevels] using hget

def AdjacentIndex.left (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    data.FiltrationIndex :=
  ⟨i.1, by omega⟩

def AdjacentIndex.right (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    data.FiltrationIndex :=
  ⟨i.1 + 1, by omega⟩

@[simp]
theorem AdjacentIndex.left_val (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    (i.left : ℕ) = i :=
  rfl

@[simp]
theorem AdjacentIndex.right_val (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    (i.right : ℕ) = i + 1 :=
  rfl

def IsFirstValue (data : CriticalValueFiltration I f) (c : data.CriticalValue) : Prop :=
  ∀ d : data.CriticalValue, c.1 ≤ d.1

def IsLastValue (data : CriticalValueFiltration I f) (c : data.CriticalValue) : Prop :=
  ∀ d : data.CriticalValue, d.1 ≤ c.1

inductive Transition (data : CriticalValueFiltration I f) : ℝ → ℝ → Prop
  | empty (h : data.values = ∅) : Transition data data.lowerTerminal data.upperTerminal
  | initial (c : data.CriticalValue) (h : data.IsFirstValue c) :
      Transition data data.lowerTerminal (data.crossingLower c)
  | crossing (c : data.CriticalValue) :
      Transition data (data.crossingLower c) (data.crossingUpper c)
  | gap (c d : data.CriticalValue) (h : data.AreConsecutive c d) :
      Transition data (data.crossingUpper c) (data.crossingLower d)
  | final (c : data.CriticalValue) (h : data.IsLastValue c) :
      Transition data (data.crossingUpper c) data.upperTerminal

theorem Transition.lt {data : CriticalValueFiltration I f} {a b : ℝ}
    (h : data.Transition a b) : a < b := by
  cases h with
  | empty => exact data.lowerTerminal_lt_upperTerminal
  | initial c _ => exact data.lowerTerminal_lt_crossingLower c
  | crossing c => exact (data.crossingLower_lt_value c).trans (data.value_lt_crossingUpper c)
  | gap c d hcd => exact data.crossingUpper_lt_crossingLower_of_value_lt c d hcd.1
  | final c _ => exact data.crossingUpper_lt_upperTerminal c

theorem criticalFree_initial_of_isFirst (data : CriticalValueFiltration I f)
    {c : data.CriticalValue} (hc : data.IsFirstValue c) :
    data.CriticalFreeInterval data.lowerTerminal (data.crossingLower c) := by
  intro d hd
  exact (not_lt_of_ge (hc d)) (hd.2.trans_lt (data.crossingLower_lt_value c))

theorem criticalFree_final_of_isLast (data : CriticalValueFiltration I f)
    {c : data.CriticalValue} (hc : data.IsLastValue c) :
    data.CriticalFreeInterval (data.crossingUpper c) data.upperTerminal := by
  intro d hd
  exact (not_lt_of_ge (hc d)) ((data.value_lt_crossingUpper c).trans_le hd.1)

theorem Transition.criticalFree_or_crossing {data : CriticalValueFiltration I f} {a b : ℝ}
    (h : data.Transition a b) :
    data.CriticalFreeInterval a b ∨
      ∃ c : data.CriticalValue, a = data.crossingLower c ∧ b = data.crossingUpper c := by
  cases h with
  | empty hvalues => exact Or.inl (data.criticalFree_terminalGap_of_values_eq_empty hvalues)
  | initial c hc => exact Or.inl (data.criticalFree_initial_of_isFirst hc)
  | crossing c => exact Or.inr ⟨c, rfl, rfl⟩
  | gap c d hcd => exact Or.inl (data.criticalFree_gap_of_consecutive hcd)
  | final c hc => exact Or.inl (data.criticalFree_final_of_isLast hc)

inductive SemanticTransition (data : CriticalValueFiltration I f) (a b : ℝ) : Type
  | criticalFree (order : a < b) (interval : data.CriticalFreeInterval a b) :
      SemanticTransition data a b
  | crossing (c : data.CriticalValue)
      (lower_eq : a = data.crossingLower c)
      (upper_eq : b = data.crossingUpper c)
      (exactCriticalValue : ∀ x : M, IsCriticalPoint I f x →
        a ≤ f x → f x ≤ b → f x = c.1) :
      SemanticTransition data a b

def IsCriticalFreeTransition (data : CriticalValueFiltration I f) (a b : ℝ) : Prop :=
  a < b ∧ data.CriticalFreeInterval a b

def IsCrossingTransition (data : CriticalValueFiltration I f) (a b : ℝ) : Prop :=
  ∃ c : data.CriticalValue,
    a = data.crossingLower c ∧ b = data.crossingUpper c ∧
      ∀ x : M, IsCriticalPoint I f x → a ≤ f x → f x ≤ b → f x = c.1

theorem crossingValue_unique (data : CriticalValueFiltration I f) {a b : ℝ}
    {c d : data.CriticalValue}
    (hca : a = data.crossingLower c) (hcb : b = data.crossingUpper c)
    (hda : a = data.crossingLower d) (hdb : b = data.crossingUpper d) :
    c = d := by
  apply Subtype.ext
  apply le_antisymm
  · apply data.value_ge_of_le_crossingUpper d c
    rw [← hdb, hcb]
    exact (data.value_lt_crossingUpper c).le
  · apply data.value_le_of_crossingLower_le d c
    rw [← hda, hca]
    exact (data.crossingLower_lt_value c).le

theorem criticalFreeTransition_not_crossing (data : CriticalValueFiltration I f) {a b : ℝ}
    (hfree : data.IsCriticalFreeTransition a b) :
    ¬data.IsCrossingTransition a b := by
  rintro ⟨c, hlower, hupper, _⟩
  exact hfree.2 c ⟨by simpa [hlower] using (data.crossingLower_lt_value c).le,
    by simpa [hupper] using (data.value_lt_crossingUpper c).le⟩

theorem isCrossingTransition_witness_unique (data : CriticalValueFiltration I f) {a b : ℝ}
    (hcrossing : data.IsCrossingTransition a b) :
    ∃! c : data.CriticalValue,
      a = data.crossingLower c ∧ b = data.crossingUpper c ∧
        ∀ x : M, IsCriticalPoint I f x → a ≤ f x → f x ≤ b → f x = c.1 := by
  obtain ⟨c, hc⟩ := hcrossing
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact (data.crossingValue_unique (c := c) (d := d) hc.1 hc.2.1 hd.1 hd.2.1).symm

theorem SemanticTransition.exactlyOne {data : CriticalValueFiltration I f} {a b : ℝ}
    (transition : data.SemanticTransition a b) :
    (data.IsCriticalFreeTransition a b ∧ ¬data.IsCrossingTransition a b) ∨
      (data.IsCrossingTransition a b ∧ ¬data.IsCriticalFreeTransition a b) := by
  cases transition with
  | criticalFree order interval =>
      exact Or.inl ⟨⟨order, interval⟩,
        data.criticalFreeTransition_not_crossing ⟨order, interval⟩⟩
  | crossing c hlower hupper hexact =>
      refine Or.inr ⟨⟨c, hlower, hupper, hexact⟩, ?_⟩
      intro hfree
      exact (data.criticalFreeTransition_not_crossing hfree) ⟨c, hlower, hupper, hexact⟩

instance semanticTransition_subsingleton (data : CriticalValueFiltration I f) (a b : ℝ) :
    Subsingleton (data.SemanticTransition a b) where
  allEq left right := by
    cases left with
    | criticalFree _ hfree =>
        cases right with
        | criticalFree => rfl
        | crossing c hlower hupper _ =>
            exact (hfree c ⟨by simpa [hlower] using (data.crossingLower_lt_value c).le,
              by simpa [hupper] using (data.value_lt_crossingUpper c).le⟩).elim
    | crossing c hlower hupper hexact =>
        cases right with
        | criticalFree _ hfree =>
            exact (hfree c ⟨by simpa [hlower] using (data.crossingLower_lt_value c).le,
              by simpa [hupper] using (data.value_lt_crossingUpper c).le⟩).elim
        | crossing d dlower dupper _ =>
            obtain ⟨x, hx, hfx⟩ := (data.mem_values d.1).mp d.2
            have hleft : a ≤ f x := by
              rw [hfx, dlower]
              exact (data.crossingLower_lt_value d).le
            have hright : f x ≤ b := by
              rw [hfx, dupper]
              exact (data.value_lt_crossingUpper d).le
            have hdc : d = c := by
              apply Subtype.ext
              exact hfx.symm.trans (hexact x hx hleft hright)
            subst d
            rfl

theorem Transition.semanticTransition_nonempty {data : CriticalValueFiltration I f} {a b : ℝ}
    (transition : data.Transition a b) : Nonempty (data.SemanticTransition a b) := by
  cases transition with
  | empty hvalues =>
      exact ⟨.criticalFree data.lowerTerminal_lt_upperTerminal
        (data.criticalFree_terminalGap_of_values_eq_empty hvalues)⟩
  | initial c hfirst =>
      exact ⟨.criticalFree (data.lowerTerminal_lt_crossingLower c)
        (data.criticalFree_initial_of_isFirst hfirst)⟩
  | crossing c =>
      exact ⟨.crossing c rfl rfl fun x hx hLower hUpper =>
        (data.criticalPoint_mem_crossing_iff c hx).mp ⟨hLower, hUpper⟩⟩
  | gap c d hconsecutive =>
      exact ⟨.criticalFree
        (data.crossingUpper_lt_crossingLower_of_value_lt c d hconsecutive.1)
        (data.criticalFree_gap_of_consecutive hconsecutive)⟩
  | final c hlast =>
      exact ⟨.criticalFree (data.crossingUpper_lt_upperTerminal c)
        (data.criticalFree_final_of_isLast hlast)⟩

theorem adjacent_orderedValues_areConsecutive (data : CriticalValueFiltration I f)
    {pre suffix : List ℝ} {c d : ℝ}
    (h : data.orderedValues = pre ++ c :: d :: suffix) :
    data.AreConsecutive
      ⟨c, (Finset.mem_sort (· ≤ ·)).mp (by change c ∈ data.orderedValues; rw [h]; simp)⟩
      ⟨d, (Finset.mem_sort (· ≤ ·)).mp (by change d ∈ data.orderedValues; rw [h]; simp)⟩ := by
  have hi : pre.length + 1 < data.orderedValues.length := by rw [h]; simp
  have hadjacent := data.adjacent_valueAt_areConsecutive pre.length hi
  simpa [valueAt, h] using hadjacent

private theorem crossingTransitionsChain (data : CriticalValueFiltration I f)
    (pre remaining : List ℝ) (h : data.orderedValues = pre ++ remaining) :
    List.IsChain data.Transition
      ((remaining.flatMap fun t => [data.crossingLowerAt t, data.crossingUpperAt t]) ++
        [data.upperTerminal]) := by
  induction remaining generalizing pre with
  | nil => exact List.IsChain.singleton _
  | cons c tail ih =>
      have hc : c ∈ data.values :=
        (Finset.mem_sort (· ≤ ·)).mp (by change c ∈ data.orderedValues; rw [h]; simp)
      let cv : data.CriticalValue := ⟨c, hc⟩
      change List.IsChain data.Transition
        (data.crossingLowerAt c :: data.crossingUpperAt c ::
          (tail.flatMap fun t => [data.crossingLowerAt t, data.crossingUpperAt t]) ++
            [data.upperTerminal])
      refine List.IsChain.cons_cons (by
        simpa [crossingLowerAt, crossingUpperAt, hc, cv] using Transition.crossing cv) ?_
      cases tail with
      | nil =>
          have hlast : data.IsLastValue cv := by
            intro e
            have he : e.1 ∈ data.orderedValues := (Finset.mem_sort (· ≤ ·)).mpr e.2
            have hp := data.orderedValues_sorted.pairwise
            rw [h, List.pairwise_append] at hp
            rw [h] at he
            rcases (List.mem_append.mp he) with hePre | hec
            · exact (hp.2.2 e.1 hePre c (by simp)).le
            · have heq : e.1 = c := by simpa using hec
              simpa [cv] using heq.le
          exact List.IsChain.cons_cons (by
            simpa [crossingUpperAt, hc, cv] using Transition.final cv hlast)
            (List.IsChain.singleton _)
      | cons d tail =>
          have hd : d ∈ data.values :=
            (Finset.mem_sort (· ≤ ·)).mp (by change d ∈ data.orderedValues; rw [h]; simp)
          let dv : data.CriticalValue := ⟨d, hd⟩
          have hconsecutive : data.AreConsecutive cv dv := by
            simpa [cv, dv] using data.adjacent_orderedValues_areConsecutive
              (pre := pre) (suffix := tail) h
          refine List.IsChain.cons_cons (by
            simpa [crossingUpperAt, crossingLowerAt, hc, hd, cv, dv] using
              Transition.gap cv dv hconsecutive) ?_
          apply ih (pre ++ [c])
          simpa [List.append_assoc] using h

private theorem filtrationLevels_transitionChain_raw (data : CriticalValueFiltration I f) :
    List.IsChain data.Transition data.filtrationLevels := by
  cases h : data.orderedValues with
  | nil =>
      have hvalues : data.values = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨t, ht⟩
        have : t ∈ data.orderedValues := (Finset.mem_sort (· ≤ ·)).mpr ht
        simp [h] at this
      rw [filtrationLevels, h]
      exact List.IsChain.cons_cons (Transition.empty hvalues) (List.IsChain.singleton _)
  | cons c tail =>
      have hc : c ∈ data.values :=
        (Finset.mem_sort (· ≤ ·)).mp (by change c ∈ data.orderedValues; rw [h]; simp)
      let cv : data.CriticalValue := ⟨c, hc⟩
      have hfirst : data.IsFirstValue cv := by
        intro e
        have he : e.1 ∈ data.orderedValues := (Finset.mem_sort (· ≤ ·)).mpr e.2
        have hp := data.orderedValues_sorted.pairwise
        rw [h, List.pairwise_cons] at hp
        rw [h] at he
        rcases (List.mem_cons.mp he) with hec | heTail
        · simp [cv, hec]
        · exact (hp.1 e.1 heTail).le
      rw [filtrationLevels, h]
      change List.IsChain data.Transition
        (data.lowerTerminal :: data.crossingLowerAt c :: data.crossingUpperAt c ::
          (tail.flatMap fun t => [data.crossingLowerAt t, data.crossingUpperAt t]) ++
            [data.upperTerminal])
      refine List.IsChain.cons_cons (by
        simpa [crossingLowerAt, hc, cv] using Transition.initial cv hfirst) ?_
      apply crossingTransitionsChain data [] (c :: tail)
      simpa using h

theorem transitionAt (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    data.Transition (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right) := by
  have hchain := data.filtrationLevels_transitionChain_raw
  rw [List.isChain_iff_getElem] at hchain
  simpa [filtrationLevelAt, List.get_eq_getElem] using
    hchain i.1 (by simpa using i.2)

theorem filtrationLevels_transitionChain (data : CriticalValueFiltration I f) :
    List.IsChain data.Transition data.filtrationLevels := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i < 2 * data.values.card + 1 := by
    rw [length_filtrationLevels] at hi
    omega
  let index : data.AdjacentIndex := ⟨i, hi'⟩
  simpa [index, filtrationLevelAt, AdjacentIndex.left, AdjacentIndex.right,
    List.get_eq_getElem] using data.transitionAt index

theorem filtrationLevelAt_lt_right (data : CriticalValueFiltration I f)
    (i : data.AdjacentIndex) :
    data.filtrationLevelAt i.left < data.filtrationLevelAt i.right :=
  (data.transitionAt i).lt

def semanticTransitionAt (data : CriticalValueFiltration I f) (i : data.AdjacentIndex) :
    data.SemanticTransition (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right) :=
  Classical.choice (data.transitionAt i).semanticTransition_nonempty

theorem semanticTransitionAt_unique (data : CriticalValueFiltration I f)
    (i : data.AdjacentIndex)
    (transition : data.SemanticTransition
      (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right)) :
    transition = data.semanticTransitionAt i :=
  Subsingleton.elim _ _

theorem existsUnique_semanticTransitionAt (data : CriticalValueFiltration I f)
    (i : data.AdjacentIndex) :
    ∃! _transition : data.SemanticTransition
        (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right),
      True :=
  ⟨data.semanticTransitionAt i, trivial,
    fun transition _ => data.semanticTransitionAt_unique i transition⟩

theorem semanticTransitionAt_exactlyOne (data : CriticalValueFiltration I f)
    (i : data.AdjacentIndex) :
    (data.IsCriticalFreeTransition
        (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right) ∧
      ¬data.IsCrossingTransition
        (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right)) ∨
    (data.IsCrossingTransition
        (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right) ∧
      ¬data.IsCriticalFreeTransition
        (data.filtrationLevelAt i.left) (data.filtrationLevelAt i.right)) :=
  (data.semanticTransitionAt i).exactlyOne

def semanticTransitionOfSuccLt (data : CriticalValueFiltration I f) (i : ℕ)
    (hi : i + 1 < 2 * data.values.card + 2) :
    data.SemanticTransition
      (data.filtrationLevelAt ⟨i, by omega⟩)
      (data.filtrationLevelAt ⟨i + 1, hi⟩) := by
  simpa [AdjacentIndex.left, AdjacentIndex.right] using
    data.semanticTransitionAt ⟨i, by omega⟩

theorem existsUnique_semanticTransitionOfSuccLt (data : CriticalValueFiltration I f) (i : ℕ)
    (hi : i + 1 < 2 * data.values.card + 2) :
    ∃! _transition : data.SemanticTransition
        (data.filtrationLevelAt ⟨i, by omega⟩)
        (data.filtrationLevelAt ⟨i + 1, hi⟩),
      True :=
  ⟨data.semanticTransitionOfSuccLt i hi, trivial,
    fun _transition _ => Subsingleton.elim _ _⟩

theorem filtrationLevels_sorted (data : CriticalValueFiltration I f) :
    data.filtrationLevels.SortedLT :=
  (data.filtrationLevels_transitionChain.imp fun _ _ h => h.lt).sortedLT

omit [TopologicalSpace M] in
theorem sublevel_mono {a b : ℝ} (hab : a ≤ b) : sublevel f a ⊆ sublevel f b :=
  fun _ hx => hx.trans hab

theorem filtrationStageAt_subset_right (data : CriticalValueFiltration I f)
    (i : data.AdjacentIndex) :
    sublevel f (data.filtrationLevelAt i.left) ⊆
      sublevel f (data.filtrationLevelAt i.right) :=
  sublevel_mono (data.filtrationLevelAt_lt_right i).le

theorem filtrationStages_sorted (data : CriticalValueFiltration I f) :
    data.filtrationStages.SortedLE := by
  rw [List.sortedLE_iff_pairwise, filtrationStages, List.pairwise_map]
  exact data.filtrationLevels_sorted.pairwise.imp fun h => sublevel_mono h.le

end CriticalValueFiltration

end MorseFiltration

end

end Submission
