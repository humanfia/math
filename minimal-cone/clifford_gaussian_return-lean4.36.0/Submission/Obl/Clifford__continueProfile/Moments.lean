import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecificLimits.Basic

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Moments.lean.
/-! # Reflection coefficients for extension across the last coordinate

The n-th block corrects moment n without changing the preceding moments.
Increasing the size of the nodes makes all preceding absolute moments small.
-/
open Filter Set
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile

structure Row (n : ℕ) where
  t : Fin (n+1) → ℝ
  w : Fin (n+1) → ℝ
  ht : ∀ i, t i ≤ -1

variable {n : ℕ}

def Row.moment (r : Row n) (k : ℕ) := ∑ i, r.w i * r.t i ^ k

def Row.mass (r : Row n) (k : ℕ) := ∑ i, |r.w i| * |r.t i| ^ k

theorem Row.nonneg (r : Row n) (k : ℕ) : 0 ≤ r.mass k :=
  Finset.sum_nonneg fun i _ => by positivity

theorem Row.one_le (r : Row n) (i : Fin (n+1)) : 1 ≤ |r.t i| :=
  le_trans (neg_le_neg (r.ht i) |>.trans' (le_of_eq (neg_neg (1:ℝ)).symm)) (neg_le_abs _)

theorem raw_row (n : ℕ) (c : ℝ) :
    ∃ r : Row n, ∀ k ≤ n, r.moment k = if k = n then c else 0 := by
  let t (i : Fin (n+1)) := -((i.val:ℝ)+1)
  have hinj : Function.Injective t := by
    intro i j e
    simp only [t,neg_inj,add_left_inj,Nat.cast_inj] at e
    exact Fin.ext e
  have hi : IsUnit (Matrix.vandermonde t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hi
    (fun j => if j.val = n then c else 0)
  refine ⟨⟨t,w,fun i => neg_le_neg (le_add_of_nonneg_left (by positivity))⟩,?_⟩
  intro k hk
  have he := congrFun hw ⟨k,Nat.lt_succ_of_le hk⟩
  simpa [Matrix.vecMul,dotProduct,Matrix.vandermonde_apply,Row.moment] using he

def Row.scale (r : Row n) (M : ℝ) (hM : 1 ≤ M) : Row n where
  t i := M * r.t i
  w i := r.w i / M^n
  ht i := by nlinarith [r.ht i]

theorem scaled_row (n : ℕ) (c : ℝ) :
    ∃ r : Row n, (∀ k ≤ n, r.moment k = if k = n then c else 0) ∧
      ∀ k < n, r.mass k ≤ (1/2:ℝ)^n := by
  obtain ⟨s,hs⟩ := raw_row n c
  let ε := (1/2:ℝ)^n
  have he : 0 < ε := by unfold ε; positivity
  let M := max 1 (s.mass n / ε)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  refine ⟨s.scale M hM,?_,?_⟩
  · intro k hk
    have hm : (s.scale M hM).moment k = (M^k / M^n) * s.moment k := by
      rw [Row.moment,Row.moment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Row.scale,mul_pow]
      ring
    rw [hm,hs k hk]
    split
    · subst k
      rw [div_self (by positivity),one_mul]
    · exact mul_zero _
  · intro k hk
    have eq : (s.scale M hM).mass k = M^k / M^n * s.mass k := by
      rw [Row.mass,Row.mass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Row.scale,abs_mul,abs_div,abs_pow,abs_of_pos hM',mul_pow]
      ring
    have hmn : s.mass n ≤ M * ε := (div_le_iff₀ he).mp (le_max_right _ _)
    have hkm : s.mass k ≤ s.mass n := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.one_le i) hk.le) (abs_nonneg _)
    rw [eq, div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ M^k * (M * ε) := mul_le_mul_of_nonneg_left (hkm.trans hmn) (by positivity)
      _ = ε * M^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hk) he.le

def correction : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun k => correction n k -
      (scaled_row n (correction n n)).choose.moment k

def row (n : ℕ) := (scaled_row n (correction n n)).choose

theorem correction_succ (n k : ℕ) :
    correction (n+1) k = correction n k - (row n).moment k := by
  rw [correction]; rfl

theorem correction_zero (n k : ℕ) (h : k < n) : correction n k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [correction_succ]
    have hm := (scaled_row n (correction n n)).choose_spec.1 k (by omega)
    change (row n).moment k = _ at hm
    rw [hm]
    split
    · rename_i e
      subst k
      ring
    · rw [ih (by omega),sub_zero]

theorem moments (n k : ℕ) (h : k < n) :
    ∑ j ∈ Finset.range n, (row j).moment k = 1 := by
  have h' (j : ℕ) : (row j).moment k = correction j k - correction (j+1) k := by
    rw [correction_succ]; ring
  simp_rw [h']
  rw [Finset.sum_range_sub' (fun i => correction i k),correction_zero n k h]
  simp [correction]

theorem mass_summable (k : ℕ) : Summable (fun n => (row n).mass k) := by
  rw [← summable_nat_add_iff (k+1)]
  have h : Summable (fun n => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => (row _).nonneg _)
    (fun i => ?_) ((summable_nat_add_iff (k+1)).mpr h)
  exact (scaled_row (i+(k+1)) _).choose_spec.2 k (by omega)

end Submission.Obl.Clifford__continueProfile
