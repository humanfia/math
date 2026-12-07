import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Separation

namespace Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

open scoped BigOperators

noncomputable def round (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

def Pinched {n : ℕ} (ε : ℝ) (R : Tensor n) : Prop :=
  ∀ u v w z : Vec n, dot u u = 1 → dot v v = 1 → dot u v = 0 →
    dot w w = 1 → dot z z = 1 → dot w z = 0 →
    ε * form R w z w z ≤ form R u v u v

lemma form_add {n : ℕ} (R S : Tensor n) (u v w z : Vec n) :
    form (R + S) u v w z = form R u v w z + form S u v w z := by
  simp [form_apply, add_mul, Finset.sum_add_distrib]

lemma form_smul {n : ℕ} (a : ℝ) (R : Tensor n) (u v w z : Vec n) :
    form (a • R) u v w z = a * form R u v w z := by
  simp [form_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma form_zero {n : ℕ} (u v w z : Vec n) : form (0 : Tensor n) u v w z = 0 := by
  simp [form_apply]

lemma form_round {n : ℕ} (u v w z : Vec n) :
    form (round n) u v w z = dot u w * dot v z - dot u z * dot v w := by
  classical
  simp only [form_apply, round, sub_mul, Finset.sum_sub_distrib]
  simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mem_univ, ite_true]
  simp only [dot_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

lemma sectional_shift {n : ℕ} (R : Tensor n) (h : ℝ) (u v : Vec n)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    form (R + h • round n) u v u v = form R u v u v + h := by
  have hvu : dot v u = 0 := by simpa [dot_apply, mul_comm] using huv
  rw [form_add, form_smul, form_round, hu, hv, huv, hvu]
  ring

/-- Pinching after translation, together with failure of weaker pinching, bounds every plane. -/
lemma sectional_bounds {n : ℕ} {ε δ h : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hδ : δ < 1) (hh : 0 ≤ h) {R : Tensor n}
    (hp : Pinched δ (R + h • round n)) (hn : ¬Pinched ε R) :
    ∀ u v : Vec n, dot u u = 1 → dot v v = 1 → dot u v = 0 →
      -h ≤ form R u v u v ∧ form R u v u v ≤ (1 - δ) * h / (δ - ε) := by
  classical
  simp only [Pinched, not_forall, not_le] at hn
  obtain ⟨a, b, c, d, ha, hb, hab, hc, hd, hcd, hbad⟩ := hn
  have hab' := hp a b c d ha hb hab hc hd hcd
  rw [sectional_shift R h a b ha hb hab, sectional_shift R h c d hc hd hcd] at hab'
  have hpos : 0 < δ - ε := sub_pos.mpr hεδ
  have hδpos : 0 < δ := hε.trans hεδ
  have hcd' : form R c d c d < (1 - δ) * h / (δ - ε) := by
    apply (lt_div_iff₀ hpos).mpr
    nlinarith
  intro u v hu hv huv
  have hself := hp u v u v hu hv huv hu hv huv
  rw [sectional_shift R h u v hu hv huv] at hself
  have hupper := hp a b u v ha hb hab hu hv huv
  rw [sectional_shift R h a b ha hb hab, sectional_shift R h u v hu hv huv] at hupper
  constructor
  · nlinarith
  · have hbound : (δ - ε) * ((1 - δ) * h / (δ - ε)) = (1 - δ) * h := by
      field_simp
    nlinarith

end Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
