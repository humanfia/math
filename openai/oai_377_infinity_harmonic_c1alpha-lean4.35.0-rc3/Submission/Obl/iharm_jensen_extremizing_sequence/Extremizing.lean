import Submission.Obl.iharm_jensen_extremizing_sequence.Barycentric
import Submission.Obl.iharm_jensen_extremizing_sequence.Growth

open Filter
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def defectQuotients (A : (E × ℝ → ℝ) → Prop) : Set ℝ :=
  {q | 0 < q ∧ ∃ (v : E × ℝ → ℝ) (t : ℝ) (n : ℕ) (θ : Fin n → ℝ)
    (y : Fin n → E), A v ∧ (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧
      0 < radius θ y ∧ q = defect v t θ y / radius θ y}

lemma radius_pos_of_defect_pos {v : E × ℝ → ℝ} {t : ℝ}
    {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E}
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1) (hD : 0 < defect v t θ y) :
    0 < radius θ y := by
  by_contra h
  have hz : radius θ y = 0 := le_antisymm (not_lt.mp h) (radius_nonneg θ y)
  have hd := defect_eq_zero_of_radius_eq_zero hθ hsum hz (v := v) (t := t)
  linarith

lemma defect_le_of_quadratic_bound {u : E × ℝ → ℝ} {B : ℝ}
    {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E}
    (hθ : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1)
    (hmean : mean θ y = 0) (hu0 : u (0, 1) = 0)
    (hu : ∀ x, |u (x, 1)| ≤ B * (1 + ‖x‖ ^ 2)) :
    defect u 1 θ y ≤ B * (1 + variance θ y) := by
  rw [defect, hmean, hu0, sub_zero]
  calc
    (∑ i, θ i * u (y i, 1)) ≤ ∑ i, θ i * (B * (1 + ‖y i‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu (y i))) (hθ i)
    _ = B * (1 + variance θ y) := by
      simp only [variance, hmean, sub_zero]
      simp_rw [show ∀ i, θ i * (B * (1 + ‖y i‖ ^ 2)) =
        B * θ i + B * (θ i * ‖y i‖ ^ 2) by intro i; ring]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      ring

lemma defectQuotients_bddAbove (A : (E × ℝ → ℝ) → Prop) (C0 : ℝ)
    (hnorm : ∀ (v : E × ℝ → ℝ), A v → ∀ (x : E) (t R : ℝ), 0 < R →
      ∃ (p : E) (a : ℝ), A (fittedFrame v x t R p a) ∧
        Centered C0 (fittedFrame v x t R p a))
    {G : ℝ} (hG : 0 < G)
    (hg : ∀ v, A v → Centered C0 v → ∀ K : ℝ, 2 ≤ K →
      ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) :
    BddAbove (defectQuotients A) := by
  refine ⟨32 * G, ?_⟩
  rintro q ⟨hq0, v, t, n, θ, y, hv, hθ, hsum, hr, hq⟩
  obtain ⟨p, a, hu, hcenter⟩ := hnorm v hv (mean θ y) t (radius θ y) hr
  let u := fittedFrame v (mean θ y) t (radius θ y) p a
  let Y : Fin n → E := fun i => (radius θ y)⁻¹ • (y i - mean θ y)
  have hm : mean θ Y = 0 := mean_normalize hsum y _
  have hvar : variance θ Y = 1 := by
    rw [variance_normalize hsum, ← radius_sq (fun i => (hθ i).le) y]
    exact div_self (pow_ne_zero 2 hr.ne')
  have hb := defect_le_of_quadratic_bound (fun i => (hθ i).le) hsum hm hcenter.1
    (quadratic_bound_of_box_growth u hG (hg u hu hcenter))
  rw [hvar] at hb
  have hd : defect u 1 θ Y = q := by
    rw [defect_fittedFrame hsum v t (radius θ y) p a y hr.ne']
    exact hq.symm
  rw [hd] at hb
  linarith

lemma jensenBound_of_quotients (A : (E × ℝ → ℝ) → Prop)
    (hb : BddAbove (defectQuotients A)) {κ : ℝ}
    (hκ : 0 ≤ κ) (hκsup : sSup (defectQuotients A) ≤ κ)
    {v : E × ℝ → ℝ} (hv : A v) : JensenBound κ v := by
  intro t n θ y hθ hsum
  by_cases hD : defect v t θ y ≤ 0
  · exact hD.trans (mul_nonneg hκ (radius_nonneg θ y))
  · have hD : 0 < defect v t θ y := lt_of_not_ge hD
    have hr := radius_pos_of_defect_pos hθ hsum hD
    have hm : defect v t θ y / radius θ y ∈ defectQuotients A :=
      ⟨div_pos hD hr, v, t, n, θ, y, hv, hθ, hsum, hr, rfl⟩
    exact (div_le_iff₀ hr).mp ((le_csSup hb hm).trans hκsup)

/-- The optimization part of Proposition 5.4, with the analytic frame and
nonaffinity inputs isolated as hypotheses. -/
theorem extremizing_sequence_of_normalization
    (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop)
    (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (hC : ∀ r f z, C r f z = sSup (barycentricValues r f z))
    (hnorm : ∀ (v : E × ℝ → ℝ), A v → ∀ (x : E) (t R : ℝ), 0 < R →
      ∃ (p : E) (a : ℝ), A (fittedFrame v x t R p a) ∧
        Centered C0 (fittedFrame v x t R p a))
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ v, A v → Centered C0 v → ∀ K : ℝ, 2 ≤ K →
      ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (hpositive : (defectQuotients A).Nonempty) :
    ∃ (κ : ℝ) (u : ℕ → E × ℝ → ℝ), 0 < κ ∧
      (∀ k, A (u k) ∧ Centered C0 (u k) ∧ JensenBound κ (u k)) ∧
      Tendsto (fun n => C 1 (u n) (0, 1) - u n (0, 1)) atTop (𝓝 (κ ^ 2 / 2)) := by
  classical
  obtain ⟨G, hG, hg⟩ := hg
  have hb := defectQuotients_bddAbove A C0 hnorm hG hg
  let κ := sSup (defectQuotients A)
  have hκ : 0 < κ := by
    obtain ⟨q, hq⟩ := hpositive
    exact lt_of_lt_of_le hq.1 (le_csSup hb hq)
  have hj : ∀ v, A v → JensenBound κ v :=
    fun v hv => jensenBound_of_quotients A hb hκ.le le_rfl hv
  have hrealize : ∀ q ∈ defectQuotients A, ∃ u : E × ℝ → ℝ,
      A u ∧ Centered C0 u ∧ q ^ 2 / 2 ≤ C 1 u (0, 1) - u (0, 1) := by
    rintro q ⟨hq0, v, t, n, θ, y, hv, hθ, hsum, hr, hq⟩
    let R := radius θ y / q
    have hR : 0 < R := div_pos hr hq0
    obtain ⟨p, a, hu, hc⟩ := hnorm v hv (mean θ y) t R hR
    let u := fittedFrame v (mean θ y) t R p a
    let Y : Fin n → E := fun i => R⁻¹ • (y i - mean θ y)
    have hm : mean θ Y = 0 := mean_normalize hsum y R
    have hvar : variance θ Y = q ^ 2 := by
      rw [variance_normalize hsum, ← radius_sq (fun i => (hθ i).le) y]
      dsimp [R]
      field_simp
    have hd : defect u 1 θ Y = q ^ 2 := by
      rw [defect_fittedFrame hsum v t R p a y hR.ne']
      rw [show defect v t θ y = q * radius θ y from
        ((eq_div_iff hr.ne').mp hq).symm]
      dsimp [R]
      field_simp
    refine ⟨u, hu, hc, ?_⟩
    rw [hC]
    have h := configuration_le_barycentric_gap (r := 1) (by norm_num) (hj u hu)
      1 Y hθ hsum
    rw [hd, hvar, hm] at h
    norm_num at h ⊢
    linarith
  obtain ⟨q, hmono, ht, hmem⟩ := exists_seq_tendsto_sSup hpositive hb
  choose u hu hc hlower using fun n => hrealize (q n) (hmem n)
  refine ⟨κ, u, hκ, fun n => ⟨hu n, hc n, hj (u n) (hu n)⟩, ?_⟩
  have hupper (n : ℕ) : C 1 (u n) (0, 1) - u n (0, 1) ≤ κ ^ 2 / 2 := by
    rw [hC]
    simpa using (barycentric_gap_bounds (r := 1) (by norm_num)
      (hj (u n) (hu n)) (0, 1)).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ht.pow 2 |>.div_const 2)
    tendsto_const_nhds hlower hupper

end Submission.Obl.iharm_jensen_extremizing_sequence
