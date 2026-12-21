import Submission.Obl.k4_critical_derivative_evaluation_lists.OriginalMass

/-! The pointwise good set of incidences at one true depth: every
almost-everywhere fact of the frozen horizontal model used by the group
geometry holds at each of its points.  Also the initial-position/velocity
groups and their reference weights. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

theorem abs_sub_floor_mul_le (x D : ℝ) (hD : 0 < D) : |x - (⌊x / D⌋ : ℝ) * D| ≤ D := by
  have h1 := Int.floor_le (x / D)
  have h2 := Int.lt_floor_add_one (x / D)
  have h1' : (⌊x / D⌋ : ℝ) * D ≤ x := by
    have := mul_le_mul_of_nonneg_right h1 hD.le
    rwa [div_mul_cancel₀ x hD.ne'] at this
  have h2' : x < (⌊x / D⌋ : ℝ) * D + D := by
    have := mul_lt_mul_of_pos_right h2 hD
    rw [div_mul_cancel₀ x hD.ne', add_mul, one_mul] at this
    exact this
  rw [abs_le]
  constructor <;> linarith

namespace Data

variable {α : Type} [MeasurableSpace α] (cfg : Data α)

/-- The hidden coordinate `x₃ = b₂ + t b₅` of an incidence. -/
def hidden (k : ℕ) (p : α × ℝ) : ℝ := cfg.b k p.1 2 + p.2 * cfg.b k p.1 5

/-- Incidences at true depth `s` on which all the frozen pointwise bounds hold:
unit time, bounded native coefficients, bounded hidden line, the horizontal
defect, and a true label containing the incidence. -/
def goodSet (k : ℕ) (s : ℝ) : Set (α × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ |cfg.b k p.1 0| ≤ cfg.K k ∧ |cfg.b k p.1 1| ≤ cfg.K k ∧
    |cfg.b k p.1 3| ≤ cfg.K k ∧ |cfg.b k p.1 4| ≤ cfg.K k ∧ |cfg.b k p.1 2| ≤ cfg.K k ∧
    |cfg.b k p.1 2 + cfg.b k p.1 5| ≤ cfg.K k ∧
    |cfg.b k p.1 4 + cfg.b k p.1 0| ≤ cfg.N k ^ (-cfg.e₀) ∧
    ∃ i, p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i)}

/-- The group of a trajectory: initial position `(b₀, b₁)` at mesh `D` and
velocity `b₃` at mesh `δ`. -/
def groupCode (k : ℕ) (D δ : ℝ) (l : α) : ℤ × ℤ × ℤ :=
  (⌊cfg.b k l 0 / D⌋, ⌊cfg.b k l 1 / D⌋, ⌊cfg.b k l 3 / δ⌋)

/-- The reference weight `D² π(velocity bin)` of a group. -/
def groupWeight (k : ℕ) (D δ : ℝ) (g : ℤ × ℤ × ℤ) : ℝ :=
  D ^ 2 * (cfg.π k).real {w : ℝ | ⌊w / δ⌋ = g.2.2}

variable {cfg}

theorem measurable_b_coord (h : cfg.Valid) (k : ℕ) (e : Fin 6) :
    Measurable (fun l : α => cfg.b k l e) :=
  (measurable_pi_apply e).comp (h.basic k).1

theorem measurable_b_fst (h : cfg.Valid) (k : ℕ) (e : Fin 6) :
    Measurable (fun p : α × ℝ => cfg.b k p.1 e) :=
  (measurable_b_coord h k e).comp measurable_fst

theorem measurable_hidden (h : cfg.Valid) (k : ℕ) : Measurable (cfg.hidden k) :=
  (measurable_b_fst h k 2).add (measurable_snd.mul (measurable_b_fst h k 5))

theorem measurable_groupCode (h : cfg.Valid) (k : ℕ) (D δ : ℝ) :
    Measurable (cfg.groupCode k D δ) :=
  (Int.measurable_floor.comp ((measurable_b_coord h k 0).div_const D)).prodMk
    ((Int.measurable_floor.comp ((measurable_b_coord h k 1).div_const D)).prodMk
      (Int.measurable_floor.comp ((measurable_b_coord h k 3).div_const δ)))

theorem measurableSet_label_cover (k : ℕ) (s : ℝ)
    (hB : ∀ i, MeasurableSet (cfg.B k s i)) :
    MeasurableSet {p : α × ℝ | ∃ i, p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i)} := by
  have : {p : α × ℝ | ∃ i, p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i)} =
      ⋃ i, (cfg.B k s i ×ˢ I (cfg.T k s) (cfg.j k s i)) := by
    ext p
    simp [Set.mem_prod]
  rw [this]
  exact MeasurableSet.iUnion fun i => (hB i).prod measurableSet_Icc

theorem measurableSet_goodSet (h : cfg.Valid) (k : ℕ) (s : ℝ)
    (hB : ∀ i, MeasurableSet (cfg.B k s i)) : MeasurableSet (cfg.goodSet k s) := by
  have hc := measurable_b_fst h k
  simp only [goodSet, Set.ofPred_and]
  refine (measurable_snd measurableSet_Icc).inter ?_
  refine (measurableSet_le (hc 0).abs measurable_const).inter ?_
  refine (measurableSet_le (hc 1).abs measurable_const).inter ?_
  refine (measurableSet_le (hc 3).abs measurable_const).inter ?_
  refine (measurableSet_le (hc 4).abs measurable_const).inter ?_
  refine (measurableSet_le (hc 2).abs measurable_const).inter ?_
  refine (measurableSet_le ((hc 2).add (hc 5)).abs measurable_const).inter ?_
  exact (measurableSet_le ((hc 4).add (hc 0)).abs measurable_const).inter
    (measurableSet_label_cover k s hB)

theorem measurableSet_group (h : cfg.Valid) (k : ℕ) (D δ : ℝ) (g : ℤ × ℤ × ℤ) :
    MeasurableSet {p : α × ℝ | cfg.groupCode k D δ p.1 = g} :=
  ((measurable_groupCode h k D δ).comp measurable_fst) (measurableSet_singleton g)

/-- Every incidence of the original law is good at a level where the frozen
atlas holds. -/
theorem AssignmentLevel.ae_goodSet (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) : ∀ᵐ p ∂cfg.μ k, p ∈ cfg.goodSet k s := by
  obtain ⟨_, _, _, hdom, _, hsupp, _, _, hνbd, _⟩ := h.basic k
  rcases isEmpty_or_nonempty (Fin (cfg.n k s)) with hE | ⟨⟨i₀⟩⟩
  · filter_upwards [a.covers] with p hp
    obtain ⟨i, -⟩ := hp
    exact (IsEmpty.false i).elim
  have hac : cfg.μ k ≪ (cfg.ν k).prod volume := Measure.absolutelyContinuous_of_le_smul hdom
  have hν' : ∀ᵐ p ∂cfg.μ k,
      |cfg.b k p.1 0| + |cfg.b k p.1 1| + |cfg.b k p.1 3| + |cfg.b k p.1 4| ≤ cfg.K k :=
    hac.ae_le (Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hνbd)
  have hunit : ∀ᵐ p ∂cfg.μ k, p.2 ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ hsupp
    intro p hp
    simp only [mem_ofPred_eq] at hp
    simp only [mem_compl_iff, mem_prod, mem_univ, true_and]
    exact hp
  filter_upwards [hν', hunit, a.native_hidden_bounds h i₀, a.horizontal_equation i₀, a.covers]
    with p h1 h2 h3 h4 h5
  have hb2 := h3.1
  have hb25 := h3.2.2 1 (by norm_num)
  rw [one_mul] at hb25
  refine ⟨h2, ?_, ?_, ?_, ?_, hb2, hb25, h4, h5⟩ <;>
    linarith [abs_nonneg (cfg.b k p.1 0), abs_nonneg (cfg.b k p.1 1),
      abs_nonneg (cfg.b k p.1 3), abs_nonneg (cfg.b k p.1 4)]

theorem AssignmentLevel.goodSet_compl_null (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) : cfg.μ k (cfg.goodSet k s)ᶜ = 0 :=
  ae_iff.mp (a.ae_goodSet h)

section Pointwise

variable {k : ℕ} {s : ℝ} {p : α × ℝ}

theorem goodSet_time (hp : p ∈ cfg.goodSet k s) : p.2 ∈ Icc (0 : ℝ) 1 := hp.1

theorem goodSet_b0 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 0| ≤ cfg.K k := hp.2.1

theorem goodSet_b1 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 1| ≤ cfg.K k := hp.2.2.1

theorem goodSet_b3 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 3| ≤ cfg.K k := hp.2.2.2.1

theorem goodSet_b4 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 4| ≤ cfg.K k := hp.2.2.2.2.1

theorem goodSet_b2 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 2| ≤ cfg.K k := hp.2.2.2.2.2.1

theorem goodSet_b25 (hp : p ∈ cfg.goodSet k s) :
    |cfg.b k p.1 2 + cfg.b k p.1 5| ≤ cfg.K k := hp.2.2.2.2.2.2.1

theorem goodSet_defect (hp : p ∈ cfg.goodSet k s) :
    |cfg.b k p.1 4 + cfg.b k p.1 0| ≤ cfg.N k ^ (-cfg.e₀) := hp.2.2.2.2.2.2.2.1

theorem goodSet_label (hp : p ∈ cfg.goodSet k s) :
    ∃ i, p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) := hp.2.2.2.2.2.2.2.2

theorem goodSet_b5 (hp : p ∈ cfg.goodSet k s) : |cfg.b k p.1 5| ≤ 2 * cfg.K k := by
  have h1 := goodSet_b2 hp
  have h2 := goodSet_b25 hp
  calc
    |cfg.b k p.1 5| = |(cfg.b k p.1 2 + cfg.b k p.1 5) - cfg.b k p.1 2| := by congr 1; ring
    _ ≤ |cfg.b k p.1 2 + cfg.b k p.1 5| + |cfg.b k p.1 2| := abs_sub _ _
    _ ≤ 2 * cfg.K k := by linarith

/-- The hidden line is bounded on the whole unit time interval. -/
theorem goodSet_hidden_line (hp : p ∈ cfg.goodSet k s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |cfg.b k p.1 2 + t * cfg.b k p.1 5| ≤ cfg.K k := by
  have h1 := goodSet_b2 hp
  have h2 := goodSet_b25 hp
  have heq : cfg.b k p.1 2 + t * cfg.b k p.1 5 =
      (1 - t) * cfg.b k p.1 2 + t * (cfg.b k p.1 2 + cfg.b k p.1 5) := by ring
  rw [heq]
  calc
    _ ≤ |(1 - t) * cfg.b k p.1 2| + |t * (cfg.b k p.1 2 + cfg.b k p.1 5)| := abs_add_le _ _
    _ = (1 - t) * |cfg.b k p.1 2| + t * |cfg.b k p.1 2 + cfg.b k p.1 5| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t),
        abs_of_nonneg ht.1]
    _ ≤ (1 - t) * cfg.K k + t * cfg.K k := by
      gcongr
      · linarith [ht.2]
      · exact ht.1
    _ = cfg.K k := by ring

theorem goodSet_hidden (hp : p ∈ cfg.goodSet k s) : |cfg.hidden k p| ≤ cfg.K k :=
  goodSet_hidden_line hp (goodSet_time hp)

end Pointwise

end Data

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
