import Submission.Lib.NormalizedDilation.Cumulative

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Submission.Obl.E197__realizes_backward_limit_on_retained_phases

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation

/-- The atomic law and its test integral use the original enumeration ranks. -/
noncomputable def entryAt (e : Bool → ℕ → ℕ) (N : ℝ) (p : Phase) (a : Bool × ℕ) : Entry :=
  let n := e a.1 a.2
  (((n : ℝ) / N, n • p), a.1, rankAt (e a.1) N a.2)

noncomputable def entryWeight (N : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ)/N)/N

noncomputable def weightedAtoms (e : Bool → ℕ → ℕ) (M N : ℝ) (p : Phase) : Measure Entry :=
  Measure.sum fun a : Bool × ℕ ↦ ENNReal.ofReal (entryWeight M (e a.1 a.2)) •
    Measure.dirac (entryAt e N p a)

noncomputable def empirical (e : Bool → ℕ → ℕ) (N : ℝ) (p : Phase) : Measure Entry :=
  weightedAtoms e N N p

theorem entryWeight_pos {N : ℝ} (hN : 0 < N) (n : ℕ) : 0 < entryWeight N n :=
  div_pos (Real.exp_pos _) hN

theorem rankAt_sum (f : ℕ → ℕ) (N : ℝ) (k : ℕ) :
    rankAt f N k = ∑ i ∈ Finset.range k, entryWeight N (f i) :=
  Finset.sum_div _ _ _

theorem strictMono_rankAt (f : ℕ → ℕ) {N : ℝ} (hN : 0 < N) : StrictMono (rankAt f N) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [rankAt_sum, Finset.sum_range_succ, lt_add_iff_pos_right]
  exact entryWeight_pos hN _

theorem integral_empirical (e : Bool → ℕ → ℕ) {N : ℝ} (hN : 0 < N) (p : Phase)
    (f : Entry → ℝ) :
    (∫ u, f u ∂empirical e N p) =
      (∑' a : Bool × ℕ, Real.exp (-((e a.1 a.2 : ℝ)/N)) * f (entryAt e N p a)) / N := by
  delta empirical weightedAtoms
  rw [integral_sum_dirac fun _ ↦ ENNReal.ofReal_ne_top, ← tsum_div_const]
  apply tsum_congr
  intro a
  rw [ENNReal.toReal_ofReal (entryWeight_pos hN _).le, smul_eq_mul, entryWeight, neg_div]
  ring

theorem empirical_withDensity (e : Bool → ℕ → ℕ) {N : ℝ} (hN : 0 < N) (t : ℝ)
    (p : Phase) :
    (empirical e N p).withDensity (densityChange t) = weightedAtoms e (N*t) N p := by
  delta empirical weightedAtoms
  rw [withDensity_sum]
  congr 1
  funext a
  rw [withDensity_smul_measure, dirac_withDensity, smul_smul]
  congr 1
  delta densityChange
  rw [← ENNReal.ofReal_mul (entryWeight_pos hN _).le]
  congr 1
  change Real.exp (-(e a.1 a.2 : ℝ)/N)/N *
    (Real.exp ((e a.1 a.2 : ℝ)/N - (e a.1 a.2 : ℝ)/N/t)/t) =
    Real.exp (-(e a.1 a.2 : ℝ)/(N*t))/(N*t)
  rw [div_mul_div_comm, ← Real.exp_add]
  congr 2
  ring

private theorem rankCut_weightedAtoms (e : Bool → ℕ → ℕ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (p : Phase) (c : Bool) (k : ℕ) :
    rankMarginal (weightedAtoms e M N p) c (Iio (rankAt (e c) N k)) =
      ENNReal.ofReal (rankAt (e c) M k) := by
  classical
  let A : Set Entry := (fun u ↦ u.2.2) ⁻¹' Iio (rankAt (e c) N k) ∩ {u | u.2.1 = c}
  let s := (Finset.range k).map (⟨Prod.mk c, fun _ _ h ↦ congrArg Prod.snd h⟩ : ℕ ↪ Bool × ℕ)
  have hA (a : Bool × ℕ) : entryAt e N p a ∈ A ↔ a ∈ s := by
    rcases a with ⟨d,i⟩
    by_cases h : d = c
    · subst d
      simp [A, s, entryAt, (strictMono_rankAt _ hN).lt_iff_lt]
      change i < k ↔ ∃ j < k, (c,j) = (c,i)
      simp
    · simp [A, s, entryAt, h]
      exact fun j _ heq ↦ h (congrArg Prod.fst heq).symm
  delta rankMarginal
  rw [Measure.map_apply (f := fun u : Entry ↦ u.2.2) measurable_snd.snd measurableSet_Iio,
    Measure.restrict_apply (measurable_snd.snd measurableSet_Iio)]
  change weightedAtoms e M N p A = _
  delta weightedAtoms
  rw [Measure.sum_apply_of_countable, tsum_eq_sum (s := s) (fun a ha ↦ by
    simp [(hA a).not.mpr ha])]
  calc
    _ = ∑ a ∈ s, ENNReal.ofReal (entryWeight M (e a.1 a.2)) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Measure.dirac_apply_of_mem ((hA a).mpr ha)]
    _ = _ := by
      rw [Finset.sum_map, rankAt_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (entryWeight_pos hM _).le)]
      rfl

/-- Reweighting and reranking the empirical measure at a fixed factor is exact
even before passing to a weak limit. -/
theorem rescale_empirical (e : Bool → ℕ → ℕ) {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (p : Phase) :
    rescale t (empirical e N p) = empirical e (N*t) p := by
  delta rescale
  rw [empirical_withDensity e hN t p]
  let μ := weightedAtoms e (N*t) N p
  change (weightedAtoms e (N*t) N p).map (rankChange t μ) = _
  delta weightedAtoms empirical
  rw [Measure.map_sum (measurable_rankChange _ _).aemeasurable]
  congr 1
  funext a
  rw [Measure.map_smul _ (measurable_rankChange _ _).aemeasurable, Measure.map_dirac]
  congr 2
  change (((e a.1 a.2 : ℝ)/N/t, _), a.1,
    (rankMarginal μ a.1 (Iio (rankAt (e a.1) N a.2))).toReal) = _
  rw [div_div, rankCut_weightedAtoms _ (mul_pos hN ht) hN,
    ENNReal.toReal_ofReal (by apply div_nonneg (Finset.sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le)) (mul_pos hN ht).le)]
  rfl

theorem finite_weightedAtoms {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) {M : ℝ}
    (hM : 0 < M) (N : ℝ) (p : Phase) : IsFiniteMeasure (weightedAtoms e M N p) := by
  have hinj : Function.Injective (fun a : Bool × ℕ ↦ e a.1 a.2) := by
    rintro ⟨c,i⟩ ⟨d,j⟩ hij
    cases c <;> cases d
    · exact congrArg _ (he.1.1 false hij)
    · exact (Set.disjoint_left.mp he.1.2.1 ⟨i, rfl⟩ ⟨j, hij.symm⟩).elim
    · exact (Set.disjoint_left.mp he.1.2.1 ⟨j, hij.symm⟩ ⟨i, rfl⟩).elim
    · exact congrArg _ (he.1.1 true hij)
  have hsum : Summable (entryWeight M) := by
    have hq := summable_geometric_of_lt_one (Real.exp_pos (-M⁻¹)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hM)))
    apply (hq.div_const M).congr
    intro n
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  refine ⟨?_⟩
  simpa [weightedAtoms, Measure.sum_apply _ MeasurableSet.univ] using
    (hsum.comp_injective hinj).tsum_ofReal_lt_top

noncomputable def empiricalFinite {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) {N : ℝ}
    (hN : 0 < N) (p : Phase) : FiniteMeasure Entry :=
  ⟨empirical e N p, finite_weightedAtoms he hN N p⟩

end Submission.Obl.E197__realizes_backward_limit_on_retained_phases
