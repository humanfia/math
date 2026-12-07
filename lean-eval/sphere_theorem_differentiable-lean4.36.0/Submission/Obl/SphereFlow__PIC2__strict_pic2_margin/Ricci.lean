import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Basic

namespace Submission.Obl.SphereFlow__PIC2__strict_pic2_margin

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open scoped BigOperators

set_option maxHeartbeats 800000

lemma inner_toLp {n : ℕ} (u v : Vec n) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dot u v := by
  simp [EuclideanSpace.inner_toLp_toLp, dotProduct, dot_apply, mul_comm]

/-- Any orthonormal pair occupies positions zero and two of an orthonormal four-frame. -/
lemma extend_pair {n : ℕ} (hn : 4 ≤ n) (u v : Vec n)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    ∃ e : Frame n, IsFrame e ∧ e 0 = u ∧ e 2 = v := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have hvu : dot v u = 0 := by simpa [dot_apply, mul_comm] using huv
  let X : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i => if i = i0 then WithLp.toLp 2 u else WithLp.toLp 2 v
  have ho : Orthonormal ℝ (({i0, i2} : Set (Fin n)).domRestrict X) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    all_goals
      simp only [Set.domRestrict, X, ite_eq_left rfl, ite_eq_right (Ne.symm h02), inner_toLp,
        hu, hv, huv, hvu]
      simp [h02, Ne.symm h02]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e : Frame n := fun a => WithLp.ofLp (b (Fin.castLE hn a))
  have he : IsFrame e := by
    intro a c
    have h := b.inner_eq_ite (Fin.castLE hn a) (Fin.castLE hn c)
    rw [← WithLp.toLp_ofLp 2 (b (Fin.castLE hn a)),
      ← WithLp.toLp_ofLp 2 (b (Fin.castLE hn c)), inner_toLp] at h
    simpa only [Fin.castLE_inj] using h
  refine ⟨e, he, ?_, ?_⟩
  · have h : b i0 = WithLp.toLp 2 u := by simpa [X] using hb i0 (by simp)
    change WithLp.ofLp (b i0) = u
    rw [h]
  · have h : b i2 = WithLp.toLp 2 v := by simpa [X, Ne.symm h02] using hb i2 (by simp)
    change WithLp.ofLp (b i2) = v
    rw [h]

lemma sectional_nonneg_orthonormal {n : ℕ} (hn : 4 ≤ n) {R : Tensor n}
    (hR : PIC R) (u v : Vec n) (hu : dot u u = 1) (hv : dot v v = 1)
    (huv : dot u v = 0) : 0 ≤ form R u v u v := by
  obtain ⟨e, he, h0, h2⟩ := extend_pair hn u v hu hv huv
  have h := hR.2 e he 0 0 (by norm_num) (by norm_num)
  simpa only [test_zero, h0, h2] using h

/-- PIC2 implies nonnegative sectional numerators on arbitrary pairs. -/
lemma sectional_nonneg {n : ℕ} (hn : 4 ≤ n) {R : Tensor n}
    (hR : PIC R) (u v : Vec n) : 0 ≤ form R u v u v := by
  by_cases hu0 : dot u u = 0
  · rw [dot_self_zero hu0]
    simp
  have hu : 0 < dot u u := lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm hu0)
  let a : ℝ := dot u v / dot u u
  let w : Vec n := v - a • u
  have hau : a * dot u u = dot u v := by dsimp [a]; field_simp
  have huw : dot u w = 0 := by
    dsimp [w]
    rw [map_sub, map_smul, smul_eq_mul, hau, sub_self]
  have hv : v = w + a • u := by dsimp [w]; abel
  have hfirst (x y : Vec n) : form R u u x y = 0 := by
    have h := form_first hR.1 u u x y
    linarith
  have hlast (x y : Vec n) : form R x y u u = 0 := by
    have h := form_last hR.1 x y u u
    linarith
  have hsec : form R u v u v = form R u w u w := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hfirst, hlast, mul_zero, add_zero]
  rw [hsec]
  by_cases hw0 : dot w w = 0
  · rw [dot_self_zero hw0]
    simp
  have hw : 0 < dot w w := lt_of_le_of_ne (dot_self_nonneg w) (Ne.symm hw0)
  let s := Real.sqrt (dot u u)
  let t := Real.sqrt (dot w w)
  have hs : 0 < s := Real.sqrt_pos.mpr hu
  have ht : 0 < t := Real.sqrt_pos.mpr hw
  have hs2 : s ^ 2 = dot u u := Real.sq_sqrt hu.le
  have ht2 : t ^ 2 = dot w w := Real.sq_sqrt hw.le
  have h := sectional_nonneg_orthonormal hn hR (s⁻¹ • u) (t⁻¹ • w)
    (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← hs2]
      field_simp)
    (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← ht2]
      field_simp)
    (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, huw, mul_zero])
  have heq : form R u w u w =
      (s^2 * t^2) * form R (s⁻¹ • u) (t⁻¹ • w) (s⁻¹ • u) (t⁻¹ • w) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  rw [heq]
  exact mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg t)) h

noncomputable def ricForm {n : ℕ} (R : Tensor n) (v : Vec n) : ℝ :=
  ∑ i, ∑ j, (∑ k, R i k j k) * v i * v j

lemma form_single_pair {n : ℕ} (R : Tensor n) (v : Vec n) (k : Fin n) :
    form R v (Pi.single k 1) v (Pi.single k 1) =
      ∑ i, ∑ j, R i k j k * v i * v j := by
  classical
  simp [form_apply, Pi.single_apply, mul_ite, ite_mul]

lemma ricForm_eq_sum {n : ℕ} (R : Tensor n) (v : Vec n) :
    ricForm R v = ∑ k, form R v (Pi.single k 1) v (Pi.single k 1) := by
  simp only [ricForm, form_single_pair, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma ricForm_nonneg {n : ℕ} (hn : 4 ≤ n) {R : Tensor n}
    (hR : PIC R) (v : Vec n) : 0 ≤ ricForm R v := by
  rw [ricForm_eq_sum]
  exact Finset.sum_nonneg (fun k _ => sectional_nonneg hn hR _ _)

lemma ricForm_sub_smul {n : ℕ} (R S : Tensor n) (μ : ℝ) (v : Vec n) :
    ricForm (R - μ • S) v = ricForm R v - μ * ricForm S v := by
  simp only [ricForm_eq_sum, form_sub, form_smul, Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma ricForm_round {n : ℕ} (v : Vec n) :
    ricForm (round n) v = ((n : ℝ) - 1) * dot v v := by
  classical
  have h (k : Fin n) : form (round n) v (Pi.single k 1) v (Pi.single k 1) =
      dot v v - v k * v k := by
    rw [form_round]
    simp [dot_apply, Pi.single_apply, mul_ite, ite_mul]
  rw [ricForm_eq_sum]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← dot_apply]
  ring

/-- The round shift yielding PIC2 also yields the required Ricci lower bound. -/
lemma ricci_margin {n : ℕ} (hn : 4 ≤ n) {R : Tensor n} {μ : ℝ}
    (hμ : 0 < μ) (hR : PIC (R - μ • round n)) (v : Vec n) :
    μ * dot v v ≤ ricForm R v := by
  have h := ricForm_nonneg hn hR v
  rw [ricForm_sub_smul, ricForm_round] at h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  calc
    μ * dot v v ≤ (μ * ((n : ℝ) - 1)) * dot v v := by
      apply mul_le_mul_of_nonneg_right _ (dot_self_nonneg v)
      nlinarith
    _ ≤ ricForm R v := by nlinarith

end Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
