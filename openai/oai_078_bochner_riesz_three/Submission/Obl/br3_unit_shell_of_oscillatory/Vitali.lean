import Mathlib

noncomputable section

namespace Submission.Obl.br3_unit_shell_of_oscillatory.Vitali

open Set Function MeasureTheory Filter
open scoped Topology Pointwise Classical

abbrev Space := ℝ × EuclideanSpace ℝ (Fin 2)

local instance : (volume : Measure Space).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Rational translations in the first coordinate. -/
def shift (r : ℚ) : Space := ((r : ℝ), 0)

lemma shift_zero : shift 0 = 0 := by simp [shift]
lemma shift_neg (r : ℚ) : shift (-r) = -shift r := by simp [shift]
lemma shift_add (r s : ℚ) : shift (r + s) = shift r + shift s := by simp [shift]

/-- Equivalence modulo rational translations, restricted to a set. -/
def orbit (U : Set Space) : Setoid U where
  r a b := ∃ r : ℚ, (a : Space) = shift r + (b : Space)
  iseqv := ⟨fun a => ⟨0, by rw [shift_zero, zero_add]⟩,
    fun ⟨r, hr⟩ => ⟨-r, by rw [shift_neg, hr]; abel⟩,
    fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, by rw [shift_add, hr, hs]; abel⟩⟩

/-- One representative of each orbit that meets `U`. -/
def representatives (U : Set Space) : Set Space :=
  range (fun q : Quotient (orbit U) => (q.out : Space))

lemma representatives_subset (U : Set Space) : representatives U ⊆ U := by
  rintro _ ⟨q, rfl⟩
  exact q.out.property

lemma representatives_separate {U : Set Space} {a b : Space}
    (ha : a ∈ representatives U) (hb : b ∈ representatives U)
    (r : ℚ) (hr : a = shift r + b) : a = b := by
  rcases ha with ⟨q, rfl⟩
  rcases hb with ⟨q', rfl⟩
  have he : q = q' := by
    have hrel : (orbit U).r q.out q'.out := ⟨r, hr⟩
    simpa only [Quotient.out_eq] using Quotient.sound hrel
  rw [he]

lemma representatives_cover (U : Set Space) :
    U ⊆ ⋃ r : ℚ, (fun x : Space => shift r + x) '' representatives U := by
  intro x hx
  let q : Quotient (orbit U) := Quotient.mk (orbit U) ⟨x, hx⟩
  have hrel : (orbit U).r q.out ⟨x, hx⟩ := Quotient.exact (Quotient.out_eq q)
  rcases hrel with ⟨r, hr⟩
  refine mem_iUnion.mpr ⟨-r, ?_⟩
  refine ⟨q.out, ⟨q, rfl⟩, ?_⟩
  rw [shift_neg, hr]
  abel

lemma representatives_measure_zero {U : Set Space}
    (hN : NullMeasurableSet (representatives U) volume) : volume (representatives U) = 0 := by
  by_contra hzero
  obtain ⟨T, hTN, hTm, hTae⟩ := hN.exists_measurable_subset_ae_eq
  have hTpos : 0 < volume T := by
    rw [measure_congr hTae]
    exact pos_iff_ne_zero.mpr hzero
  have hnb := Measure.sub_mem_nhds_zero_of_addHaar_pos volume T hTm hTpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnb
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  have hnorm : ‖shift r‖ = (r : ℝ) := by
    change max ‖(r : ℝ)‖ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ = (r : ℝ)
    rw [norm_zero, Real.norm_eq_abs, abs_of_pos hr0, max_eq_left hr0.le]
  have hrball : shift r ∈ Metric.ball (0 : Space) ε := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact hrε
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (hball hrball)
  have heq : a = b := representatives_separate (hTN ha) (hTN hb) r
    (by rw [← hab]; abel)
  have hr : (r : ℝ) = 0 := by
    simpa [heq, shift] using (congrArg Prod.fst hab).symm
  exact hr0.ne' hr

/-- Every set of positive volume contains a subset that is not null measurable. -/
lemma exists_nonNullMeasurable_subset (U : Set Space) (hU : 0 < volume U) :
    ∃ N ⊆ U, ¬ NullMeasurableSet N volume := by
  refine ⟨representatives U, representatives_subset U, ?_⟩
  intro hN
  have hz := representatives_measure_zero hN
  have htrans (r : ℚ) : volume ((fun x : Space => shift r + x) '' representatives U) = 0 := by
    have himage : (fun x : Space => shift r + x) '' representatives U =
        (fun x : Space => -shift r + x) ⁻¹' representatives U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [mem_preimage, neg_add_cancel_left] using hy
      · intro hx
        exact ⟨-shift r + x, hx, by abel⟩
    rw [himage, MeasureTheory.measure_preimage_add (volume : Measure Space) (-shift r) (representatives U)]
    exact hz
  have hcover : volume U ≤ volume
      (⋃ r : ℚ, (fun x : Space => shift r + x) '' representatives U) :=
    measure_mono (representatives_cover U)
  have hall : volume (⋃ r : ℚ, (fun x : Space => shift r + x) '' representatives U) = 0 :=
    measure_iUnion_null htrans
  rw [hall] at hcover
  exact (ne_of_gt hU) (le_antisymm hcover bot_le)

end Submission.Obl.br3_unit_shell_of_oscillatory.Vitali
