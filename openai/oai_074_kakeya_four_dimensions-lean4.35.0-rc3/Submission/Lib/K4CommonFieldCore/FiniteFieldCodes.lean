/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/FiniteFieldCodes.lean. -/
import Submission.Lib.K4ContinuousPlanks.Discretization

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks
open scoped ENNReal

/-- The physical state and field bins form a finite measurable code on a
full original-law core. The code keeps the original bins exactly there;
an arbitrary additional almost-everywhere property is retained pointwise. -/
theorem exists_finite_field_codes {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) (b v : α → ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (hb : Measurable b) (hv : Measurable v) (hf : Measurable f)
    (P : α × ℝ → Prop) {v₀ H δ e : ℝ}
    (hH : 1 ≤ H) (hδ : 0 < δ) (he : 0 < e) (hδe : δ ≤ e)
    (hraw : ∀ l, |b l|+|v l|+|v₀| ≤ H)
    (hgood : ∀ᵐ p ∂μ, p.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, |f p i| ≤ H) ∧ P p) :
    ∃ (G : Set (α × ℝ)) (state : SimpleFunc (α × ℝ) (Fin 4 → ℤ))
      (vel : SimpleFunc (α × ℝ) ℤ),
      MeasurableSet G ∧ μ.restrict G=μ ∧
      (∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1 ∧ (∀ i, |f p i| ≤ H) ∧ P p) ∧
      (∀ p ∈ G, state p = ![⌊p.2/δ⌋,⌊(b p.1+p.2*(v p.1-v₀))/δ⌋,
        ⌊f p 0/e⌋,⌊f p 1/e⌋]) ∧
      ∀ p, vel p=⌊v p.1/δ⌋ := by
  obtain ⟨G,hGfull,hGm,hG⟩ := hgood.exists_measurable_mem
  let z : α × ℝ → Fin 4 → ℝ := fun p =>
    ![p.2,b p.1+p.2*(v p.1-v₀),(δ/e)*f p 0,(δ/e)*f p 1]
  have hzm : Measurable z := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp only [z] <;> fun_prop
  let z' := G.indicator z
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hratio : 0 ≤ δ/e ∧ δ/e ≤ 1 :=
    ⟨div_nonneg hδ.le he.le,(div_le_one he).2 hδe⟩
  have hzB : ∀ p i, |z' p i| ≤ H := by
    intro p i
    by_cases hp : p ∈ G
    · rw [show z' p=z p by exact indicator_of_mem hp z]
      obtain ⟨ht,hfB,_⟩ := hG p hp
      have htB : |p.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      have hpos : |b p.1+p.2*(v p.1-v₀)| ≤ H := by
        calc _ ≤ |b p.1|+|p.2| * |v p.1-v₀| := by
              simpa only [abs_mul] using abs_add_le (b p.1) (p.2*(v p.1-v₀))
          _ ≤ |b p.1|+1*(|v p.1|+|v₀|) :=
              add_le_add le_rfl (mul_le_mul htB (abs_sub _ _) (abs_nonneg _) zero_le_one)
          _ ≤ H := by simpa only [one_mul,add_assoc] using hraw p.1
      have hscaled (j : Fin 2) : |(δ/e)*f p j| ≤ H := by
        rw [abs_mul,abs_of_nonneg hratio.1]
        exact (mul_le_mul hratio.2 (hfB j) (abs_nonneg _) zero_le_one).trans_eq (one_mul H)
      fin_cases i <;> simp only [z]
      · exact htB.trans hH
      · exact hpos
      · exact hscaled 0
      · exact hscaled 1
    · simp only [z',indicator_of_notMem hp,Pi.zero_apply,abs_zero]
      exact hH0
  let state := boundedFloorCode z' (hzm.indicator hGm) H hzB δ hδ
  have hvm : Measurable (fun p : α × ℝ => ![v p.1]) := by fun_prop
  have hvB : ∀ p : α × ℝ, ∀ i : Fin 1, |(![v p.1] : Fin 1 → ℝ) i| ≤ H := by
    intro p i
    fin_cases i
    change |v p.1| ≤ H
    have hh := hraw p.1
    linarith [abs_nonneg (b p.1),abs_nonneg v₀]
  let vel := (boundedFloorCode (fun p : α × ℝ => ![v p.1]) hvm H hvB δ hδ).map (fun q => q 0)
  refine ⟨G,state,vel,hGm,Measure.restrict_eq_self_of_ae_mem hGfull,hG,?_,?_⟩
  · intro p hp
    have hz' : z' p=z p := indicator_of_mem hp z
    have hscale (j : Fin 2) : ((δ/e)*f p j)/δ=f p j/e := by
      field_simp
    simp only [state,boundedFloorCode,SimpleFunc.coe_mk,hz']
    ext i
    fin_cases i <;> simp [z,hscale]
  · intro p
    rfl

end Submission.Lib.K4CommonFieldCore
