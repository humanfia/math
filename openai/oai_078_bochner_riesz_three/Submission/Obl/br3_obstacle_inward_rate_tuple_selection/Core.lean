import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Selection
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Interface

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology

/-- Coordinates are the four rates, the deficit, and the time rate. -/
abbrev RateTuple := (Fin 4 → ℝ) × ℝ × ℝ

/-- Closedness uses the strict antecedents in the generic constraints.
The proof follows the scalar-coordinate argument in o104, x0377,
`RateLaws.lean` at commit 09309710443136c8047e9dffb03efb6bd25b5ba5. -/
theorem isClosed_rateLaw (c : Fin 4 → ℝ) (m L : ℝ) :
    IsClosed {t : RateTuple | RateLaw c m L t.2.2 t.1} := by
  have hx : IsOpen {t : RateTuple | 0 < t.1 0} :=
    isOpen_lt continuous_const (by fun_prop)
  have hz : IsOpen {t : RateTuple | t.1 3 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hb : IsClosed {t : RateTuple | ∀ j, 0 ≤ t.1 j ∧ t.1 j ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j =>
      (isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)).and
        (isClosed_le ((continuous_apply j).comp continuous_fst) continuous_const)
  unfold RateLaw
  refine hb.and ?_
  refine (isClosed_imp hx (isClosed_imp hz (isClosed_le (by fun_prop) (by fun_prop)))).and ?_
  refine (isClosed_imp hx (isClosed_le (by fun_prop) (by fun_prop))).and ?_
  refine (isClosed_imp hz (isClosed_le (by fun_prop) (by fun_prop))).and ?_
  apply isClosed_imp hx
  apply isClosed_imp hz
  simp only [ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

def feasibleSet (c : Fin 4 → ℝ) (m L M H : ℝ) : Set RateTuple :=
  {t | RateLaw c m L t.2.2 t.1 ∧ t.2.1 ∈ Icc 0 M ∧ t.2.2 ∈ Icc (-H) H}

theorem isCompact_feasibleSet (c : Fin 4 → ℝ) (m L M H : ℝ) :
    IsCompact (feasibleSet c m L M H) := by
  have hclosed : IsClosed (feasibleSet c m L M H) :=
    (isClosed_rateLaw c m L).and
      (((isClosed_Icc).preimage (by fun_prop)).and
        ((isClosed_Icc).preimage (by fun_prop)))
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed
  intro t ht
  exact ⟨⟨fun j => (ht.1.1 j).1, fun j => (ht.1.1 j).2⟩, ht.2⟩

noncomputable def tupleTraceError (c : Fin 4 → ℝ) (p : ℝ) (A : Fin 4 → ℝ)
    (d s : ℝ) (t : RateTuple) : ℝ :=
  |t.2.2 - s| + |t.2.1 - d| +
    ∑ j, if c j ≠ p then |t.1 j - A j| else 0

theorem tupleTraceError_nonneg (c : Fin 4 → ℝ) (p : ℝ) (A : Fin 4 → ℝ)
    (d s : ℝ) (t : RateTuple) : 0 ≤ tupleTraceError c p A d s t := by
  unfold tupleTraceError
  positivity

theorem continuous_tupleTraceError (c : Fin 4 → ℝ) (p : ℝ) (A : Fin 4 → ℝ) (d s : ℝ) :
    Continuous (tupleTraceError c p A d s) := by
  unfold tupleTraceError
  refine (by fun_prop : Continuous fun t : RateTuple => |t.2.2 - s| + |t.2.1 - d|).add ?_
  apply continuous_finsetSum
  intro j _
  by_cases hj : c j ≠ p
  · simp only [ite_eq_left hj]
    fun_prop
  · simp only [ite_eq_right hj]
    exact continuous_const

theorem time_error_le_tupleTraceError (c : Fin 4 → ℝ) (p : ℝ) (A : Fin 4 → ℝ)
    (d s : ℝ) (t : RateTuple) : |t.2.2 - s| ≤ tupleTraceError c p A d s t := by
  have hsum : 0 ≤ ∑ j, if c j ≠ p then |t.1 j - A j| else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity
  unfold tupleTraceError
  linarith [abs_nonneg (t.2.1 - d)]

theorem tupleTraceError_eq_zero_iff (c : Fin 4 → ℝ) (p : ℝ) (A : Fin 4 → ℝ)
    (d s : ℝ) (t : RateTuple) :
    tupleTraceError c p A d s t = 0 ↔
      t.2.2 = s ∧ t.2.1 = d ∧ ∀ j, c j ≠ p → t.1 j = A j := by
  classical
  have hsum : 0 ≤ ∑ j, if c j ≠ p then |t.1 j - A j| else 0 :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  constructor
  · intro ht
    have htime : |t.2.2 - s| = 0 := by
      have := abs_nonneg (t.2.1 - d)
      unfold tupleTraceError at ht
      linarith [abs_nonneg (t.2.2 - s)]
    have hdef : |t.2.1 - d| = 0 := by
      unfold tupleTraceError at ht
      linarith [abs_nonneg (t.2.1 - d), abs_nonneg (t.2.2 - s)]
    refine ⟨sub_eq_zero.mp (abs_eq_zero.mp htime), sub_eq_zero.mp (abs_eq_zero.mp hdef), ?_⟩
    intro j hj
    have hle : (if c j ≠ p then |t.1 j - A j| else 0) ≤
        ∑ j, if c j ≠ p then |t.1 j - A j| else 0 :=
      Finset.single_le_sum (f := fun j => if c j ≠ p then |t.1 j - A j| else 0)
        (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j)
    rw [ite_eq_left hj] at hle
    have : |t.1 j - A j| = 0 := by
      unfold tupleTraceError at ht
      linarith [abs_nonneg (t.1 j - A j)]
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · rintro ⟨htime, hdef, hcoord⟩
    unfold tupleTraceError
    rw [htime, hdef, sub_self, abs_zero, sub_self, abs_zero, zero_add, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · rw [hcoord j hj, sub_self, abs_zero]
    · rfl

/-- A compact mean selection gives all transverse coordinates and the deficit
exactly; the time rate is fixed by its vanishing error. -/
theorem exists_rate_tuple_of_mean_limits {α : Type*} [MeasurableSpace α]
    (c : Fin 4 → ℝ) (m L M H p : ℝ) (A : Fin 4 → ℝ) (d s : ℝ)
    (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : 0 ≤ B)
    (hfbound : ∀ r, (∀ j, 0 ≤ r j ∧ r j ≤ 1) → -B ≤ f r)
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)] (t : ℕ → α → RateTuple)
    (hmem : ∀ n, ∀ᵐ x ∂μ n, t n x ∈ feasibleSet c m L M H)
    (hfi : ∀ n, Integrable (fun x => f (t n x).1) (μ n))
    (hei : ∀ n, Integrable (fun x => tupleTraceError c p A d s (t n x)) (μ n))
    (hfmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∫ x, f (t n x).1 ∂μ n) ≤ ε)
    (hemean : Tendsto (fun n => ∫ x, tupleTraceError c p A d s (t n x) ∂μ n)
      atTop (𝓝 0)) :
    ∃ (r : Fin 4 → ℝ) (δ : ℝ), RateLaw c m L s r ∧ 0 ≤ δ ∧ f r ≤ 0 ∧
      δ = d ∧ ∀ j, c j ≠ p → r j = A j := by
  obtain ⟨t₀, ht₀, hsign, herr⟩ := exists_compact_point_of_mean_limits
    (isCompact_feasibleSet c m L M H) (hf.comp continuous_fst).continuousOn
    (continuous_tupleTraceError c p A d s).continuousOn hB
    (fun y hy => hfbound y.1 hy.1.1)
    (fun y _ => tupleTraceError_nonneg c p A d s y) μ t hmem hfi hei hfmean hemean
  obtain ⟨htime, hdef, hcoord⟩ := (tupleTraceError_eq_zero_iff c p A d s t₀).mp herr
  refine ⟨t₀.1, t₀.2.1, ?_, ht₀.2.1.1, hsign, hdef, hcoord⟩
  simpa only [htime] using ht₀.1

/-- An alternative interface: arbitrarily accurate actual samples suffice.
The time coordinate is bounded by the error, so no separate derivative bound
is required in this version. -/
theorem exists_rate_tuple_of_approx_samples
    (c : Fin 4 → ℝ) (m L M p : ℝ) (A : Fin 4 → ℝ) (d s : ℝ)
    (f : (Fin 4 → ℝ) → ℝ) (hf : Continuous f)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ t : RateTuple,
      RateLaw c m L t.2.2 t.1 ∧ t.2.1 ∈ Icc 0 M ∧
        f t.1 ≤ ε ∧ tupleTraceError c p A d s t ≤ ε) :
    ∃ (r : Fin 4 → ℝ) (δ : ℝ), RateLaw c m L s r ∧ 0 ≤ δ ∧ f r ≤ 0 ∧
      δ = d ∧ ∀ j, c j ≠ p → r j = A j := by
  obtain ⟨t₀, ht₀, hsign, herr⟩ := exists_compact_limit
      (isCompact_feasibleSet c m L M (|s| + 1))
      (hf.comp continuous_fst).continuousOn
      (continuous_tupleTraceError c p A d s).continuousOn (by
    intro ε hε
    obtain ⟨t, ht, hD, hfε, heε⟩ := happrox (min ε 1) (lt_min hε zero_lt_one)
    have htime : |t.2.2 - s| ≤ 1 :=
      (time_error_le_tupleTraceError c p A d s t).trans (heε.trans (min_le_right _ _))
    have htime' : |t.2.2| ≤ |s| + 1 := by
      calc
        |t.2.2| = |(t.2.2 - s) + s| := by congr 1; ring
        _ ≤ |t.2.2 - s| + |s| := abs_add_le _ _
        _ ≤ |s| + 1 := by linarith
    exact ⟨t, ⟨ht, hD, abs_le.mp htime'⟩, hfε.trans (min_le_left _ _), by
      rw [abs_of_nonneg (tupleTraceError_nonneg c p A d s t)]
      exact heε.trans (min_le_left _ _)⟩)
  obtain ⟨htime, hdef, hcoord⟩ := (tupleTraceError_eq_zero_iff c p A d s t₀).mp herr
  refine ⟨t₀.1, t₀.2.1, ?_, ht₀.2.1.1, hsign, hdef, hcoord⟩
  simpa only [htime] using ht₀.1

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
