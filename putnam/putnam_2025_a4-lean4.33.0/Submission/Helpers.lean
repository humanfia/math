import Mathlib

namespace Submission.Helpers

noncomputable section

open scoped BigOperators

/-- The angle θ = π + π/2025. -/
def theta : ℝ := Real.pi + Real.pi / 2025

/-- The constant c = √(cos(π/2025)), so that c² = -cos θ. -/
def cst : ℝ := Real.sqrt (Real.cos (Real.pi / 2025))

/-- The vector u_n = (cos nθ, sin nθ, c). -/
def vec (n : ℕ) : Fin 3 → ℝ := ![Real.cos (n * theta), Real.sin (n * theta), cst]

/-- The rank-one matrix A_n = u_n u_nᵀ. -/
def mat (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r s => vec n r * vec n s

@[simp] lemma vec_zero (n : ℕ) : vec n 0 = Real.cos (n * theta) := rfl
@[simp] lemma vec_one (n : ℕ) : vec n 1 = Real.sin (n * theta) := rfl
@[simp] lemma vec_two (n : ℕ) : vec n 2 = cst := rfl

lemma theta_eq : theta = Real.pi * 2026 / 2025 := by
  rw [theta]; ring

lemma cos_theta_eq : Real.cos theta = -Real.cos (Real.pi / 2025) := by
  have h : theta = Real.pi / 2025 + Real.pi := by rw [theta]; ring
  rw [h, Real.cos_add_pi]

lemma cos_pi_div_2025_pos : 0 < Real.cos (Real.pi / 2025) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

lemma cst_sq : cst ^ 2 = Real.cos (Real.pi / 2025) := by
  rw [cst, Real.sq_sqrt (le_of_lt cos_pi_div_2025_pos)]

lemma cst_pos : 0 < cst := by
  rw [cst, Real.sqrt_pos]
  exact cos_pi_div_2025_pos

lemma cst_ne_zero : cst ≠ 0 := ne_of_gt cst_pos

/-- `2025 ∣ 2026 * t` implies `2025 ∣ t`, using `2026 = 2025 + 1`. -/
lemma dvd_of_dvd_mul_2026 {t : ℤ} (h : (2025 : ℤ) ∣ 2026 * t) : (2025 : ℤ) ∣ t := by
  have h2 : (2025 : ℤ) ∣ 2025 * t + t := by
    rw [show (2026 : ℤ) * t = 2025 * t + t by ring] at h
    exact h
  obtain ⟨u, hu⟩ := h2
  exact ⟨u - t, by linarith [hu]⟩

lemma exists_int_mul_pi_eq (t : ℤ) :
    (∃ k : ℤ, (k : ℝ) * Real.pi = (t : ℝ) * theta) ↔ (2025 : ℤ) ∣ t := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) * Real.pi = (t : ℝ) * Real.pi * 2026 / 2025 := by
      rw [theta_eq] at hk
      convert hk using 2
      ring
    have h3 : (k : ℝ) * Real.pi * 2025 = (t : ℝ) * Real.pi * 2026 := by
      field_simp at hk' ⊢
      linarith [hk']
    have h4 : k * 2025 = t * 2026 := by
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (by linarith [h3]) :
        (k : ℝ) * 2025 = (t : ℝ) * 2026)
    exact dvd_of_dvd_mul_2026 ⟨k, by linarith [h4]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨2026 * s, by rw [theta_eq]; push_cast; ring⟩

lemma exists_int_mul_pi_eq_half (t : ℤ) :
    (∃ k : ℤ, (k : ℝ) * Real.pi = (t : ℝ) * theta / 2) ↔ (2025 : ℤ) ∣ t := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) * Real.pi = (t : ℝ) * Real.pi * 2026 / (2 * 2025) := by
      rw [theta_eq] at hk
      rw [hk]
      ring
    have h3 : (k : ℝ) * Real.pi * (2 * 2025) = (t : ℝ) * Real.pi * 2026 := by
      field_simp at hk' ⊢
      linarith [hk']
    have h4 : k * (2 * 2025) = t * 2026 := by
      exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero (by linarith [h3]) :
        (k : ℝ) * (2 * 2025) = (t : ℝ) * 2026)
    have h5 : (2025 : ℤ) ∣ 2026 * t := ⟨2 * k, by linarith [h4]⟩
    exact dvd_of_dvd_mul_2026 h5
  · rintro ⟨s, rfl⟩
    exact ⟨1013 * s, by rw [theta_eq]; push_cast; ring⟩

lemma sin_half_zero_iff (t : ℤ) : Real.sin ((t : ℝ) * theta / 2) = 0 ↔ (2025 : ℤ) ∣ t := by
  rw [Real.sin_eq_zero_iff]
  exact exists_int_mul_pi_eq_half t

lemma cos_int_mul_theta_eq_one_iff (t : ℤ) :
    Real.cos ((t : ℝ) * theta) = 1 ↔ (2025 : ℤ) ∣ t := by
  rw [Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine (exists_int_mul_pi_eq t).mp ⟨2 * k, ?_⟩
    push_cast
    linarith [hk]
  · rintro ⟨s, rfl⟩
    exact ⟨1013 * s, by rw [theta_eq]; push_cast; ring⟩

lemma cos_eq_cos_theta_iff (m : ℕ) :
    Real.cos ((m : ℝ) * theta) = Real.cos theta ↔
      (2025 : ℤ) ∣ ((m : ℤ) + 1) ∨ (2025 : ℤ) ∣ ((m : ℤ) - 1) := by
  have h := Real.cos_sub_cos ((m : ℝ) * theta) theta
  have e1 : ((m : ℝ) * theta + theta) / 2 = ((((m : ℤ) + 1 : ℤ)) : ℝ) * theta / 2 := by
    push_cast; ring
  have e2 : ((m : ℝ) * theta - theta) / 2 = ((((m : ℤ) - 1 : ℤ)) : ℝ) * theta / 2 := by
    push_cast; ring
  rw [e1, e2] at h
  have hprod : ∀ a b : ℝ, (-2 * a * b = 0) ↔ (a = 0 ∨ b = 0) := by
    intro a b
    constructor
    · intro hh
      rcases mul_eq_zero.mp hh with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (by norm_num)
        · exact Or.inl h2
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact mul_eq_zero.mpr (Or.inl (mul_eq_zero.mpr (Or.inr h1)))
      · exact mul_eq_zero.mpr (Or.inr h1)
  have hiff : (Real.cos ((m : ℝ) * theta) = Real.cos theta) ↔
      (Real.sin ((((m : ℤ) + 1 : ℤ) : ℝ) * theta / 2) = 0 ∨
        Real.sin ((((m : ℤ) - 1 : ℤ) : ℝ) * theta / 2) = 0) := by
    have hzero : Real.cos ((m : ℝ) * theta) - Real.cos theta = 0 ↔
        -2 * Real.sin ((((m : ℤ) + 1 : ℤ) : ℝ) * theta / 2) *
          Real.sin ((((m : ℤ) - 1 : ℤ) : ℝ) * theta / 2) = 0 := by
      rw [h]
    rw [sub_eq_zero] at hzero
    rw [hzero, hprod]
  rw [hiff, sin_half_zero_iff, sin_half_zero_iff]

/-- The inner product of `vec m` and `vec n`. -/
lemma sum_vec_mul (m n : ℕ) :
    (∑ t : Fin 3, vec m t * vec n t) =
      Real.cos ((m : ℝ) * theta - (n : ℝ) * theta) + cst ^ 2 := by
  simp only [Fin.sum_univ_three, vec_zero, vec_one, vec_two]
  rw [Real.cos_sub]
  ring

lemma sum_vec_mul_comm (m n : ℕ) :
    (∑ t : Fin 3, vec m t * vec n t) = (∑ t : Fin 3, vec n t * vec m t) := by
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- `A_m * A_n = ⟨u_m, u_n⟩ • (u_m ⊗ u_n)`. -/
lemma mat_mul (m n : ℕ) :
    mat m * mat n =
      (∑ t : Fin 3, vec m t * vec n t) • Matrix.of (fun r s => vec m r * vec n s) := by
  ext r s
  simp only [mat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The outer products of `vec m` and `vec n` agree iff the vectors agree. -/
lemma outer_eq_iff (m n : ℕ) :
    Matrix.of (fun r s => vec m r * vec n s) = Matrix.of (fun r s => vec n r * vec m s) ↔
      vec m = vec n := by
  constructor
  · intro h
    funext s
    have h2 := congrFun (congrFun h 2) s
    simp only [Matrix.of_apply, vec_two] at h2
    exact (mul_left_cancel₀ cst_ne_zero h2).symm
  · intro h
    rw [h]

/-- If two of the vectors agree then `2025` divides the difference of the indices. -/
lemma vec_eq_imp_dvd (m n : ℕ) (h : vec m = vec n) :
    (2025 : ℤ) ∣ ((m : ℤ) - (n : ℤ)) := by
  have h0 : Real.cos ((m : ℝ) * theta) = Real.cos ((n : ℝ) * theta) := by
    have := congrFun h 0
    simpa using this
  have h1 : Real.sin ((m : ℝ) * theta) = Real.sin ((n : ℝ) * theta) := by
    have := congrFun h 1
    simpa using this
  have hcos : Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * theta) = 1 := by
    have hsub : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * theta = (m : ℝ) * theta - (n : ℝ) * theta := by
      push_cast; ring
    rw [hsub, Real.cos_sub, h0, h1]
    have := Real.sin_sq_add_cos_sq ((n : ℝ) * theta)
    nlinarith [this]
  exact cos_int_mul_theta_eq_one_iff _ |>.mp hcos

/-- The three-dimensional construction. -/
theorem three_mem :
    ∃ A : Fin 2025 → Matrix (Fin 3) (Fin 3) ℝ,
      ∀ i j : Fin 2025, i ≤ j →
        (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ)) := by
  refine ⟨fun i => mat i.val, ?_⟩
  intro i j hij
  by_cases hij' : i = j
  · subst hij'
    simp
  · have hle : i.val ≤ j.val := hij
    have hne : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hvec : vec i.val ≠ vec j.val := by
      intro hh
      have hd := vec_eq_imp_dvd i.val j.val hh
      have hi := i.isLt
      have hj := j.isLt
      have : i.val = j.val := by omega
      exact hne this
    have hsum_symm := sum_vec_mul_comm i.val j.val
    have hmul1 := mat_mul i.val j.val
    have hmul2 := mat_mul j.val i.val
    rw [← hsum_symm] at hmul2
    have hkey : (mat i.val * mat j.val = mat j.val * mat i.val) ↔
        (∑ t : Fin 3, vec i.val t * vec j.val t) = 0 := by
      rw [hmul1, hmul2, ← sub_eq_zero, ← smul_sub, smul_eq_zero]
      constructor
      · rintro (h0 | h0)
        · exact h0
        · exact absurd ((outer_eq_iff i.val j.val).mp (sub_eq_zero.mp h0)) hvec
      · exact Or.inl
    rw [hkey, sum_vec_mul]
    have hcos_theta : Real.cos theta = -cst ^ 2 := by rw [cos_theta_eq, ← cst_sq]
    have hcast : ((i.val : ℝ) * theta - (j.val : ℝ) * theta) =
        -(((j.val - i.val : ℕ) : ℝ) * theta) := by
      rw [Nat.cast_sub hle]; ring
    rw [hcast, Real.cos_neg]
    have hiff2 : Real.cos (((j.val - i.val : ℕ) : ℝ) * theta) + cst ^ 2 = 0 ↔
        Real.cos (((j.val - i.val : ℕ) : ℝ) * theta) = Real.cos theta := by
      rw [hcos_theta]
      constructor <;> intro hh <;> linarith
    rw [hiff2, cos_eq_cos_theta_iff]
    have hm0 : 0 < j.val - i.val := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
    have hmle : j.val - i.val ≤ 2024 := by omega
    have hmcast : (((j.val - i.val : ℕ) : ℤ)) = (j.val : ℤ) - i.val := by
      push_cast [Nat.cast_sub hle]
      ring
    constructor
    · rintro (h | h)
      · rw [hmcast] at h
        have hm : j.val - i.val = 2024 := by omega
        simp [hm]
      · rw [hmcast] at h
        have hm : j.val - i.val = 1 := by omega
        simp [hm]
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h
      · omega
      · right; simp [h]
      · left; simp [h]

/-! ### The lower bound: no `k ≤ 2` works -/

/-- Numeral normalisation for `Fin 2` indices produced by `fin_cases`. -/
@[simp] lemma fin_two_mk_zero (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := by ext; rfl
@[simp] lemma fin_two_mk_one (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := by ext; rfl

/-- The matrix ring of `k × k` real matrices is commutative when `k ≤ 1`. -/
lemma matrix_comm_of_le_one {k : ℕ} (hk : k ≤ 1) (X Y : Matrix (Fin k) (Fin k) ℝ) :
    X * Y = Y * X := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℝ) :=
      ⟨fun a b => funext fun i => Fin.elim0 i⟩
    exact Subsingleton.elim _ _
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]

/-- A matrix commuting with a `2 × 2` matrix whose `(0,1)` entry is nonzero is a linear
combination of the identity and that matrix. -/
lemma two_by_two_param_of_ne {A X : Matrix (Fin 2) (Fin 2) ℝ} (hb : A 0 1 ≠ 0)
    (h : A * X = X * A) :
    ∃ t : ℝ, X 0 1 = A 0 1 * t ∧ X 1 0 = A 1 0 * t ∧
      X 1 1 = X 0 0 + t * (A 1 1 - A 0 0) := by
  have h00 : A 0 1 * X 1 0 = A 1 0 * X 0 1 := by
    have hh := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
    nlinarith
  have h01 : A 0 1 * (X 1 1 - X 0 0) = X 0 1 * (A 1 1 - A 0 0) := by
    have hh := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
    nlinarith
  refine ⟨X 0 1 / A 0 1, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, eq_div_iff hb]
    ring
  · rw [← mul_div_assoc, eq_div_iff hb]
    linarith
  · rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hb]
    linarith

/-- A matrix commuting with a `2 × 2` matrix whose `(1,0)` entry is nonzero is a linear
combination of the identity and that matrix. -/
lemma two_by_two_param_of_ne' {A X : Matrix (Fin 2) (Fin 2) ℝ} (hc : A 1 0 ≠ 0)
    (h : A * X = X * A) :
    ∃ t : ℝ, X 0 1 = A 0 1 * t ∧ X 1 0 = A 1 0 * t ∧
      X 1 1 = X 0 0 + t * (A 1 1 - A 0 0) := by
  have h00 : A 0 1 * X 1 0 = A 1 0 * X 0 1 := by
    have hh := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
    nlinarith
  have h10 : A 1 0 * (X 0 0 - X 1 1) = X 1 0 * (A 0 0 - A 1 1) := by
    have hh := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
    nlinarith
  refine ⟨X 1 0 / A 1 0, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, eq_div_iff hc]
    linarith
  · rw [← mul_div_assoc, eq_div_iff hc]
    ring
  · rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hc]
    linarith

/-- Two matrices lying in the span of `1` and `A` commute. -/
lemma commute_of_param {A B C : Matrix (Fin 2) (Fin 2) ℝ} {t t' : ℝ}
    (h1 : B 0 1 = A 0 1 * t) (h2 : B 1 0 = A 1 0 * t)
    (h3 : B 1 1 = B 0 0 + t * (A 1 1 - A 0 0))
    (h4 : C 0 1 = A 0 1 * t') (h5 : C 1 0 = A 1 0 * t')
    (h6 : C 1 1 = C 0 0 + t' * (A 1 1 - A 0 0)) : B * C = C * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, fin_two_mk_zero, fin_two_mk_one] <;>
    simp only [h1, h2, h3, h4, h5, h6] <;> ring

/-- The centralizer of a non-scalar `2 × 2` real matrix is commutative. -/
lemma two_by_two_centralizer {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1)
    (hB : A * B = B * A) (hC : A * C = C * A) : B * C = C * B := by
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have had : A 0 0 ≠ A 1 1 := by
        rcases hA with h | h | h
        · exact absurd hb h
        · exact absurd hc h
        · exact h
      have hB01 : B 0 1 = 0 := by
        have hh : A 0 1 * (B 1 1 - B 0 0) = B 0 1 * (A 1 1 - A 0 0) := by
          have h2 := congrFun (congrFun hB 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
          nlinarith
        rw [hb, zero_mul] at hh
        rcases mul_eq_zero.mp hh.symm with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h).symm had
      have hB10 : B 1 0 = 0 := by
        have hh : A 1 0 * (B 0 0 - B 1 1) = B 1 0 * (A 0 0 - A 1 1) := by
          have h2 := congrFun (congrFun hB 1) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
          nlinarith
        rw [hc, zero_mul] at hh
        rcases mul_eq_zero.mp hh.symm with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) had
      have hC01 : C 0 1 = 0 := by
        have hh : A 0 1 * (C 1 1 - C 0 0) = C 0 1 * (A 1 1 - A 0 0) := by
          have h2 := congrFun (congrFun hC 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
          nlinarith
        rw [hb, zero_mul] at hh
        rcases mul_eq_zero.mp hh.symm with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h).symm had
      have hC10 : C 1 0 = 0 := by
        have hh : A 1 0 * (C 0 0 - C 1 1) = C 1 0 * (A 0 0 - A 1 1) := by
          have h2 := congrFun (congrFun hC 1) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
          nlinarith
        rw [hc, zero_mul] at hh
        rcases mul_eq_zero.mp hh.symm with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) had
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, fin_two_mk_zero, fin_two_mk_one] <;>
        simp only [hB01, hB10, hC01, hC10] <;> ring
    · obtain ⟨t, h1, h2, h3⟩ := two_by_two_param_of_ne' hc hB
      obtain ⟨t', h4, h5, h6⟩ := two_by_two_param_of_ne' hc hC
      exact commute_of_param h1 h2 h3 h4 h5 h6
  · obtain ⟨t, h1, h2, h3⟩ := two_by_two_param_of_ne hb hB
    obtain ⟨t', h4, h5, h6⟩ := two_by_two_param_of_ne hb hC
    exact commute_of_param h1 h2 h3 h4 h5 h6

/-- No `k ≤ 2` allows a family of matrices whose commuting graph is the cycle `C_2025`. -/
lemma three_le_of_good (k : ℕ)
    (hk : ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
      ∀ i j : Fin 2025, i ≤ j →
        (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))) :
    3 ≤ k := by
  by_contra h
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  obtain ⟨A, hA⟩ := hk
  rcases hk' with rfl | rfl | rfl
  · have h02 := hA (0 : Fin 2025) (2 : Fin 2025) (by decide)
    have hcomm : A 0 * A 2 = A 2 * A 0 := matrix_comm_of_le_one (by omega) _ _
    rw [hcomm] at h02
    exact absurd (h02.mp rfl) (by decide)
  · have h02 := hA (0 : Fin 2025) (2 : Fin 2025) (by decide)
    have hcomm : A 0 * A 2 = A 2 * A 0 := matrix_comm_of_le_one (by omega) _ _
    rw [hcomm] at h02
    exact absurd (h02.mp rfl) (by decide)
  · have h01 : A 0 * A 1 = A 1 * A 0 :=
      (hA (0 : Fin 2025) (1 : Fin 2025) (by decide)).mpr (by decide)
    have h12 : A 1 * A 2 = A 2 * A 1 :=
      (hA (1 : Fin 2025) (2 : Fin 2025) (by decide)).mpr (by decide)
    have hns : (A 1) 0 1 ≠ 0 ∨ (A 1) 1 0 ≠ 0 ∨ (A 1) 0 0 ≠ (A 1) 1 1 := by
      by_contra hcon
      simp only [not_or, not_ne_iff] at hcon
      obtain ⟨hc01, hc10, hcd⟩ := hcon
      have hscalar : A 1 = (A 1) 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.smul_apply, hc01, hc10, hcd]
      have h13 : A 1 * A 3 = A 3 * A 1 := by
        rw [hscalar]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.smul_apply] <;>
          ring
      have hbad := (hA (1 : Fin 2025) (3 : Fin 2025) (by decide)).mp h13
      exact absurd hbad (by decide)
    have h02comm : A 0 * A 2 = A 2 * A 0 :=
      two_by_two_centralizer hns h01.symm h12
    have hbad := (hA (0 : Fin 2025) (2 : Fin 2025) (by decide)).mp h02comm
    exact absurd hbad (by decide)

end

end Submission.Helpers
