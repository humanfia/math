import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.nonneg_sectional_trace_bounds`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__nonneg_sectional_trace_bounds/`
belong to this obligation.

## Proof

Write `K(x, y) = S(x, y, x, y)`. Nonnegative sectional curvature, antisymmetry and
pair symmetry give `K(x, y) ≥ 0` for *all* `x, y` (normalize an orthogonal pair; in
general replace `y` by `y - (⟨x,y⟩/|x|²) x`, which does not change `K`). So the forms
`y ↦ K(x, y)` (matrix `secMat S x`) and Ricci (`ric S`) are positive semidefinite, and
the trace of `secMat S x` is `Ric(x, x)`. For a positive semidefinite `M`,
`∑ k, ∑ l, M(w_kl, w_kl) = 2 (|u|² tr M - M(u, u))` with `w_kl = u_k e_l - u_l e_k`
gives `M(u, u) ≤ |u|² tr M`. Hence `K(u, v) ≤ Ric(u, u) ≤ scal` and `0 ≤ Ric(u, u)`,
`0 ≤ scal` (the trace bound at a unit vector). The Bianchi identity is not needed.
-/

namespace Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds

variable {n : ℕ}

/-- The quadrilinear form `S(a, b, c, d)` of a 4-tensor. -/
def Q (S : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * a i * b j * c k * d l

/-- The quadratic form of a matrix. -/
def qf (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * u i * u j

/-- The matrix of the quadratic form `y ↦ S(x, y, x, y)`. -/
def secMat (S : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun j l => ∑ i, ∑ k, S i j k l * x i * x k

/-- The Ricci contraction `Ric(i, j) = ∑ k, S(i, k, j, k)`. -/
def ric (S : Fin n → Fin n → Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => ∑ k, S i k j k

/-- The vector `u_k e_l - u_l e_k`. -/
def wvec (u : Fin n → ℝ) (k l : Fin n) : Fin n → ℝ :=
  fun m => u k * (if m = l then 1 else 0) - u l * (if m = k then 1 else 0)

lemma eq_zero_of_sum_mul_self_eq_zero {x : Fin n → ℝ} (h : ∑ i, x i * x i = 0) (i : Fin n) :
    x i = 0 :=
  mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp h i (Finset.mem_univ i)

lemma Q_self_left (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hA : ∀ i j k l, S i j k l = -S j i k l) (x c d : Fin n → ℝ) : Q S x x c d = 0 := by
  have h : Q S x x c d = -Q S x x c d := by
    unfold Q
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination (x i * x j * c k * d l) * hA j i k l
  linarith

lemma Q_self_right (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hA2 : ∀ i j k l, S i j k l = -S i j l k) (a b x : Fin n → ℝ) : Q S a b x x = 0 := by
  have h : Q S a b x x = -Q S a b x x := by
    unfold Q
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination (a i * b j * x k * x l) * hA2 i j l k
  linarith

lemma Q_shift (S : Fin n → Fin n → Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Q S x (fun j => y j - t * x j) x (fun l => y l - t * x l) =
      Q S x y x y - t * Q S x x x y - t * Q S x y x x + t ^ 2 * Q S x x x x := by
  simp only [Q, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma Q_div (S : Fin n → Fin n → Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (a b : ℝ) :
    Q S (fun i => x i / a) (fun j => y j / b) (fun k => x k / a) (fun l => y l / b) =
      Q S x y x y / (a * a * (b * b)) := by
  simp only [Q, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Nonnegative sectional curvature gives `S(x, y, x, y) ≥ 0` for orthogonal `x, y`. -/
lemma orth_nonneg (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (Hsec : ∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 →
      (∑ i, u i * v i) = 0 → 0 ≤ Q S u v u v)
    (x y : Fin n → ℝ) (hxy : ∑ i, x i * y i = 0) : 0 ≤ Q S x y x y := by
  by_cases hx : ∑ i, x i * x i = 0
  · simp [Q, eq_zero_of_sum_mul_self_eq_zero hx]
  by_cases hy : ∑ i, y i * y i = 0
  · simp [Q, eq_zero_of_sum_mul_self_eq_zero hy]
  have hx0 : 0 < ∑ i, x i * x i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm hx)
  have hy0 : 0 < ∑ i, y i * y i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) (Ne.symm hy)
  obtain ⟨a, ha0, haa⟩ : ∃ a : ℝ, 0 < a ∧ a * a = ∑ i, x i * x i :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hx0, Real.mul_self_sqrt hx0.le⟩
  obtain ⟨b, hb0, hbb⟩ : ∃ b : ℝ, 0 < b ∧ b * b = ∑ i, y i * y i :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hy0, Real.mul_self_sqrt hy0.le⟩
  have h := Hsec (fun i => x i / a) (fun j => y j / b) ?_ ?_ ?_
  · rw [Q_div] at h
    have hc : 0 < a * a * (b * b) := by positivity
    have := mul_nonneg h hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  · simp only [div_mul_div_comm, ← Finset.sum_div, ← haa]
    exact div_self (by positivity)
  · simp only [div_mul_div_comm, ← Finset.sum_div, ← hbb]
    exact div_self (by positivity)
  · simp only [div_mul_div_comm, ← Finset.sum_div, hxy, zero_div]

/-- Nonnegative sectional curvature gives `S(x, y, x, y) ≥ 0` for all `x, y`. -/
lemma all_nonneg (S : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hA : ∀ i j k l, S i j k l = -S j i k l) (hA2 : ∀ i j k l, S i j k l = -S i j l k)
    (Hsec : ∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 →
      (∑ i, u i * v i) = 0 → 0 ≤ Q S u v u v)
    (x y : Fin n → ℝ) : 0 ≤ Q S x y x y := by
  by_cases hx : ∑ i, x i * x i = 0
  · simp [Q, eq_zero_of_sum_mul_self_eq_zero hx]
  have horth : ∑ i, x i * (y i - (∑ i, x i * y i) / (∑ i, x i * x i) * x i) = 0 := by
    have e : ∑ i, x i * ((∑ i, x i * y i) / (∑ i, x i * x i) * x i) =
        (∑ i, x i * y i) / (∑ i, x i * x i) * ∑ i, x i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [show (∑ i, x i * (y i - (∑ i, x i * y i) / (∑ i, x i * x i) * x i)) =
        (∑ i, x i * y i) - ∑ i, x i * ((∑ i, x i * y i) / (∑ i, x i * x i) * x i) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring,
      e, div_mul_cancel₀ _ hx, sub_self]
  have h := orth_nonneg S Hsec x _ horth
  rw [Q_shift] at h
  simp only [Q_self_left S hA, Q_self_right S hA2, mul_zero, sub_zero, add_zero] at h
  exact h

lemma sum_delta (f : Fin n → ℝ) (a b : ℝ) (p q : Fin n) :
    ∑ m, f m * (a * (if m = p then 1 else 0) - b * (if m = q then 1 else 0)) =
      a * f p - b * f q := by
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
  ring

lemma qf_wvec (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (k l : Fin n) :
    qf M (wvec u k l) =
      u k * (u k * M l l - u l * M l k) - u l * (u k * M k l - u l * M k k) := by
  have h1 : ∀ i, ∑ j, M i j * wvec u k l i * wvec u k l j =
      (u k * M i l - u l * M i k) * wvec u k l i := by
    intro i
    rw [← sum_delta (M i) (u k) (u l) l k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [wvec]; ring
  unfold qf
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact sum_delta (fun i => u k * M i l - u l * M i k) (u k) (u l) l k

lemma sum_qf_wvec (M : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    ∑ k, ∑ l, qf M (wvec u k l) = 2 * ((∑ i, u i * u i) * (∑ i, M i i) - qf M u) := by
  have e1 : ∑ k, ∑ l, u k * u k * M l l = (∑ i, u i * u i) * ∑ i, M i i := by
    rw [Finset.sum_mul_sum]
  have e2 : ∑ k, ∑ l, u l * u l * M k k = (∑ i, u i * u i) * ∑ i, M i i := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have e3 : ∑ k, ∑ l, u k * u l * M l k = qf M u := by
    unfold qf
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ k, ∑ l, u l * u k * M k l = qf M u := by
    unfold qf
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ k l, qf M (wvec u k l) = u k * u k * M l l - u k * u l * M l k -
      u l * u k * M k l + u l * u l * M k k := by
    intro k l; rw [qf_wvec]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, e4]
  ring

/-- A positive semidefinite form is bounded by `|u|^2` times its trace. -/
lemma qf_le_trace (M : Fin n → Fin n → ℝ) (hM : ∀ y, 0 ≤ qf M y) (u : Fin n → ℝ) :
    qf M u ≤ (∑ i, u i * u i) * ∑ i, M i i := by
  have h := sum_qf_wvec M u
  have h0 : 0 ≤ ∑ k, ∑ l, qf M (wvec u k l) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hM _
  linarith

lemma trace_nonneg (M : Fin n → Fin n → ℝ) (hM : ∀ y, 0 ≤ qf M y) (hn : 0 < n) :
    0 ≤ ∑ i, M i i := by
  have he : ∑ i, (fun m : Fin n => if m = ⟨0, hn⟩ then (1 : ℝ) else 0) i *
      (fun m : Fin n => if m = ⟨0, hn⟩ then (1 : ℝ) else 0) i = 1 := by
    simp
  have h := qf_le_trace M hM (fun m => if m = ⟨0, hn⟩ then 1 else 0)
  rw [he, one_mul] at h
  exact (hM _).trans h

lemma Q_eq_qf_secMat (S : Fin n → Fin n → Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    Q S x y x y = qf (secMat S x) y := by
  unfold Q qf secMat
  calc ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * x i * y j * x k * y l
      = ∑ j, ∑ i, ∑ k, ∑ l, S i j k l * x i * y j * x k * y l := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, S i j k l * x i * y j * x k * y l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ k, S i j k l * x i * y j * x k * y l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ l, (∑ i, ∑ k, S i j k l * x i * x k) * y j * y l := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

lemma trace_secMat (S : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ j, secMat S x j j = qf (ric S) x := by
  unfold qf secMat ric
  calc ∑ c, ∑ a, ∑ b, S a c b c * x a * x b
      = ∑ a, ∑ c, ∑ b, S a c b c * x a * x b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, S a c b c * x a * x b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, (∑ c, S a c b c) * x a * x b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ S : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = S k l i j) ∧ ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) → (∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l)) → 0 ≤ (∑ i, ∑ j, S i j i j) ∧ (∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l) ≤ (∑ i, ∑ j, S i j i j)) ∧ (∀ u : Fin n → ℝ, (∑ i, u i * u i) = 1 → 0 ≤ (∑ i, ∑ j, (∑ k, S i k j k) * u i * u j) ∧ (∑ i, ∑ j, (∑ k, S i k j k) * u i * u j) ≤ (∑ i, ∑ j, S i j i j)) := by
  intro n hn S hS Hsec
  obtain ⟨hA, hP, -⟩ := hS
  have hA2 : ∀ i j k l, S i j k l = -S i j l k := fun i j k l => by
    rw [hP i j k l, hA k l i j, hP l k i j]
  have hn0 : 0 < n := by omega
  have hsec : ∀ x y : Fin n → ℝ, 0 ≤ qf (secMat S x) y := fun x y => by
    rw [← Q_eq_qf_secMat]
    exact all_nonneg S hA hA2 Hsec x y
  have hric : ∀ x : Fin n → ℝ, 0 ≤ qf (ric S) x := fun x => by
    rw [← trace_secMat]
    exact trace_nonneg _ (hsec x) hn0
  have hT : 0 ≤ ∑ i, ric S i i := trace_nonneg _ hric hn0
  have hRT : ∀ u : Fin n → ℝ, (∑ i, u i * u i) = 1 → qf (ric S) u ≤ ∑ i, ric S i i := by
    intro u hu
    have h := qf_le_trace _ hric u
    rwa [hu, one_mul] at h
  refine ⟨hT, fun u v hu hv huv => ?_, fun u hu => ⟨hric u, hRT u hu⟩⟩
  have h1 := qf_le_trace _ (hsec u) v
  rw [hv, one_mul, trace_secMat] at h1
  have h2 := h1.trans (hRT u hu)
  rw [← Q_eq_qf_secMat] at h2
  exact h2

end Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds

theorem Submission.SphereFlow.PIC2.nonneg_sectional_trace_bounds : ∀ n : ℕ, 2 ≤ n → ∀ S : Fin n → Fin n → Fin n → Fin n → ℝ, ((∀ i j k l, S i j k l = -S j i k l) ∧ (∀ i j k l, S i j k l = S k l i j) ∧ ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) → (∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l)) → 0 ≤ (∑ i, ∑ j, S i j i j) ∧ (∀ u v : Fin n → ℝ, (∑ i, u i * u i) = 1 → (∑ i, v i * v i) = 1 → (∑ i, u i * v i) = 0 → (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * u i * v j * u k * v l) ≤ (∑ i, ∑ j, S i j i j)) ∧ (∀ u : Fin n → ℝ, (∑ i, u i * u i) = 1 → 0 ≤ (∑ i, ∑ j, (∑ k, S i k j k) * u i * u j) ∧ (∑ i, ∑ j, (∑ k, S i k j k) * u i * u j) ≤ (∑ i, ∑ j, S i j i j)) :=
  Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds.main
