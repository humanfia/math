import Submission.Lib.CliffordNegative.Bound
import Submission.Lib.CliffordNegative.Weight

/-! # Summing the quadratic bounds over two nonuniform measures -/
open Set MeasureTheory
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

attribute [local irreducible] total Q.high matrix enclose

theorem frac_has {x : ℝ} {l u d : ℕ} (hd : 0 < d)
    (hl : (l:ℝ)/d ≤ x) (hu : x ≤ (u:ℝ)/d) : (frac l u d).Has x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hK := K_real
  apply Box.bracket_has
  · have h := (Box.round_bounds (l*K) d hd).1
    rw [Nat.cast_mul] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hK.le)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd').mpr h
  · have h := (Box.round_bounds (u*K) d hd).2
    rw [Nat.cast_mul] at h
    refine (mul_le_mul_of_nonneg_right hu hK.le).trans ?_
    rw [div_mul_eq_mul_div,Nat.cast_add,Nat.cast_one]
    exact (div_le_iff₀ hd').mpr h

def edge (m i : ℕ) := (node m i:ℝ)/↑(m^3:ℕ)
def face (n i : ℕ) := (i:ℝ)/n

theorem edge_mono (m : ℕ) : Monotone (edge m) := by
  intro i j h
  have hn : node m i ≤ node m j :=
    Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left h m) 3) _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

theorem face_mono (n : ℕ) : Monotone (face n) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem edge_zero (m : ℕ) : edge m 0 = 0 := by simp [edge,node]
theorem edge_last {m : ℕ} (h : 0 < m) : edge m m = 1 := by
  have h₀ : (↑(m^3:ℕ):ℝ) ≠ 0 := by positivity
  rw [edge,show node m m = m^3 by simp [node],div_self h₀]
theorem face_zero (n : ℕ) : face n 0 = 0 := by simp [face]
theorem face_last {n : ℕ} (h : 0 < n) : face n n = 1 :=
  div_self (show (n:ℝ) ≠ 0 by positivity)

theorem subslice {n i : ℕ} {p : ℕ → ℝ} (hm : Monotone p) (h0 : p 0 = 0) (h1 : p n = 1)
    (hi : i < n) : Ioo (p i) (p (i+1)) ⊆ Ioo 0 1 :=
  Ioo_subset_Ioo (h0.ge.trans (hm (Nat.zero_le i))) ((hm hi).trans h1.le)

theorem sum_high (q : ℕ → Q) (n : ℕ) (x y : ℝ) :
    (total q n).high x y = ∑ i ∈ Finset.range n, (q i).high x y := by
  induction n with
  | zero => rw [total]; simp [Q.high,Box.mid,Box.rad,Box.zero,quadratic]
  | succ n ih => rw [total,Q.add_high,ih,Finset.sum_range_succ]

theorem partition {n : ℕ} {p : ℕ → ℝ} (hm : Monotone p) (h0 : p 0 = 0) (h1 : p n = 1)
    {f : ℝ → ℝ} {q : ℕ → Q} {x y w : ℝ}
    (hf : IntegrableOn f (Ioo 0 1))
    (h : ∀ i < n, (∫ t in Ioo (p i) (p (i+1)), f t) ≤ w * (q i).high x y) :
    (∫ t in Ioo (0:ℝ) 1, f t) ≤ w * (total q n).high x y := by
  have hint (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hm (Nat.le_succ i))).mpr
      (hf.mono_set (subslice hm h0 h1 hi))
  have he := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h0,h1,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  rw [← he,sum_high,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_of_le (hm (Nat.le_succ i)),integral_Ioc_eq_integral_Ioo]
  exact h i (Finset.mem_range.mp hi)

theorem angle_bound {m : ℕ} (hm : 0 < m) {t : Box} {f : ℝ → ℝ} {x y w : ℝ}
    (hf : IntegrableOn f (Ioo 0 1)) (hw : 0 ≤ w)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, ∀ a : Box, a.Has z → f z ≤ w*(matrix a (enclose t a)).high x y) :
    (∫ z in Ioo (0:ℝ) 1, f z) ≤ w*(total (cell m t) m).high x y := by
  refine partition (edge_mono m) (edge_zero m) (edge_last hm) hf (fun i hi => ?_)
  have sub := subslice (edge_mono m) (edge_zero m) (edge_last hm) hi
  let a := frac (node m i) (node m (i+1)) (m^3)
  let q := matrix a (enclose t a)
  have hu := edge_mono m (Nat.le_succ i)
  have he : (∫ z in Ioo (edge m i) (edge m (i+1)), f z) ≤
      ∫ _z in Ioo (edge m i) (edge m (i+1)), w*q.high x y := by
    refine setIntegral_mono_on (hf.mono_set sub)
      (integrableOn_const (measure_Ioo_lt_top.ne)) measurableSet_Ioo (fun z hz => ?_)
    exact h z (sub hz) a (frac_has (by positivity) hz.1.le hz.2.le)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hu, smul_eq_mul,mul_left_comm] at he
  have hn : node m i ≤ node m (i+1) :=
    Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ i) m) 3) _
  have hd : edge m (i+1)-edge m i = (↑(node m (i+1)-node m i:ℕ):ℝ)/↑(m^3:ℕ) := by
    rw [Nat.cast_sub hn,sub_div]; rfl
  rw [hd] at he
  have hq := q.mul_high (frac_has (l := node m (i+1)-node m i)
    (u := node m (i+1)-node m i) (d := m^3) (by positivity) le_rfl le_rfl) x y
  exact he.trans (mul_le_mul_of_nonneg_left hq hw)

theorem weight_nonneg {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 0 ≤ r * weight r := by
  rw [weight_eq hr.2, Submission.Lib.CliffordWindow.rho]
  have := hr.1
  have := sub_pos.mpr hr.2
  positivity

theorem step_bound {n m : ℕ} (hn : 0 < n) (hn' : n ≤ 4194304) {f : ℝ → ℝ} {x y : ℝ}
    (hf : IntegrableOn f (Ioo 0 1))
    (h : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t : Box, t.Has (arg r) →
      f r ≤ 2*(r*weight r)*(r*(total (cell m t) m).high
        (x+(1-r)^3*y) ((1-r)*x+(1-r)^3*((1-r)-r*6)*y))) :
    (∫ r in Ioo (0:ℝ) 1, f r) ≤ 2*(total (step n m) n).high x y := by
  refine partition (face_mono n) (face_zero n) (face_last hn) hf (fun i hi => ?_)
  have sub := subslice (face_mono n) (face_zero n) (face_last hn) hi
  let t := argBox i (i+1) n
  let q := pull (total (cell m t) m) (frac i (i+1) n)
  have hiw : IntegrableOn (fun r => r*weight r) (Ioo (face n i) (face n (i+1))) :=
    (((continuous_id.mul weight_cont).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self).mono_set sub
  have he : (∫ r in Ioo (face n i) (face n (i+1)), f r) ≤
      ∫ r in Ioo (face n i) (face n (i+1)), 2*(r*weight r)*q.high x y := by
    refine setIntegral_mono_on (hf.mono_set sub)
      ((hiw.const_mul 2).mul_const _) measurableSet_Ioo (fun r hr => ?_)
    have ht := argBox_has (l := i) (u := i+1) hn hr.1.le hr.2.le
    exact (h r (sub hr) t ht).trans (mul_le_mul_of_nonneg_left
      (pull_high _ (frac_has hn hr.1.le hr.2.le) (sub hr).1.le x y)
      (mul_nonneg (by norm_num) (weight_nonneg (sub hr))))
  rw [integral_mul_const,integral_const_mul,mul_assoc] at he
  have hw := weight_has hn' hi
  rw [show (i:ℝ)/n = face n i from rfl,
    show ((i:ℝ)+1)/n = face n (i+1) by simp [face]] at hw
  exact he.trans (mul_le_mul_of_nonneg_left (q.mul_high hw x y) (by norm_num))

end Submission.Lib.CliffordNegative
