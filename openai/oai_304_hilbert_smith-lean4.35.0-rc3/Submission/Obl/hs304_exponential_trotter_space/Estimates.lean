import Mathlib

/-!
Quantitative group estimates used in the Trotter construction. All distances here
are written explicitly as `l (x⁻¹ * y)`, so that the estimates do not change the
given topology on the group.
-/

namespace Submission.Obl.hs304_exponential_trotter_space

variable {G : Type*} [Group G]

theorem norm_pow_le (l : GroupNorm G) (x : G) (n : ℕ) :
    l (x ^ n) ≤ (n : ℝ) * l x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      l (x ^ (n + 1)) ≤ l (x ^ n) + l x := by
        simpa only [pow_succ] using map_mul_le_add l (x ^ n) x
      _ ≤ ((n + 1 : ℕ) : ℝ) * l x := by push_cast; linarith

theorem norm_triangle (l : GroupNorm G) (x y z : G) :
    l (x⁻¹ * z) ≤ l (x⁻¹ * y) + l (y⁻¹ * z) := by
  convert map_mul_le_add l (x⁻¹ * y) (y⁻¹ * z) using 1 <;> group

theorem norm_symm (l : GroupNorm G) (x y : G) :
    l (x⁻¹ * y) = l (y⁻¹ * x) := by
  convert map_inv_eq_map l (y⁻¹ * x) using 1 <;> group

/-- A bound for conjugation by a fixed group element. -/
def ConjBound (l : GroupNorm G) (g : G) (A : ℝ) : Prop :=
  ∀ x : G, l (g * x * g⁻¹) ≤ A * l x

theorem ConjBound.one (l : GroupNorm G) : ConjBound l 1 1 := by
  intro x
  simp

theorem ConjBound.mul {l : GroupNorm G} {g h : G} {A B : ℝ}
    (hg : ConjBound l g A) (hh : ConjBound l h B) (hA : 0 ≤ A) :
    ConjBound l (g * h) (A * B) := by
  intro x
  calc
    l ((g * h) * x * (g * h)⁻¹) = l (g * (h * x * h⁻¹) * g⁻¹) := by
      congr 1
      group
    _ ≤ A * l (h * x * h⁻¹) := hg _
    _ ≤ A * (B * l x) := mul_le_mul_of_nonneg_left (hh x) hA
    _ = A * B * l x := by ring

theorem ConjBound.pow {l : GroupNorm G} {g : G} {A : ℝ}
    (hg : ConjBound l g A) (hA : 0 ≤ A) (n : ℕ) :
    ConjBound l (g ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using ConjBound.one l
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hg (pow_nonneg hA n)

theorem conjBound_of_commutator (l : GroupNorm G) {R C : ℝ}
    (hR : 0 < R)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {g : G} (hg : l g < R) :
    ConjBound l g (1 + max C (2 / R) * l g) := by
  intro x
  by_cases hx : l x < R
  · have h := map_mul_le_add l (g * x * g⁻¹ * x⁻¹) x
    have hid : (g * x * g⁻¹ * x⁻¹) * x = g * x * g⁻¹ := by group
    rw [hid] at h
    have hcomm' := hcomm g x hg hx
    have hC := mul_le_mul_of_nonneg_right (le_max_left C (2 / R))
      (mul_nonneg (apply_nonneg l g) (apply_nonneg l x))
    nlinarith
  · have hxR : R ≤ l x := le_of_not_gt hx
    have h1 := map_mul_le_add l (g * x) g⁻¹
    have h2 := map_mul_le_add l g x
    rw [map_inv_eq_map] at h1
    have hK : 2 ≤ max C (2 / R) * l x := calc
      2 = (2 / R) * R := by field_simp
      _ ≤ (2 / R) * l x := mul_le_mul_of_nonneg_left hxR (by positivity)
      _ ≤ max C (2 / R) * l x :=
        mul_le_mul_of_nonneg_right (le_max_right C (2 / R)) (apply_nonneg l x)
    have hKg := mul_le_mul_of_nonneg_right hK (apply_nonneg l g)
    nlinarith

theorem ConjBound.right_mul {l : GroupNorm G} {g : G} {A : ℝ}
    (hg : ConjBound l g⁻¹ A) (x y : G) :
    l ((x * g)⁻¹ * (y * g)) ≤ A * l (x⁻¹ * y) := by
  convert hg (x⁻¹ * y) using 1 <;> group

/-- Comparing powers costs only the accumulated distortion under conjugation. -/
theorem norm_pow_difference_le (l : GroupNorm G) {x y : G} {A : ℝ}
    (hA : 1 ≤ A) (hy : ConjBound l y⁻¹ A) (n : ℕ) :
    l ((x ^ n)⁻¹ * y ^ n) ≤ (n : ℝ) * A ^ n * l (x⁻¹ * y) := by
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : A ^ n ≤ A ^ (n + 1) := by
      exact pow_le_pow_right₀ hA (Nat.le_succ n)
    have hD := apply_nonneg l (x⁻¹ * y)
    calc
      l ((x ^ (n + 1))⁻¹ * y ^ (n + 1)) ≤
          l ((x ^ n * x)⁻¹ * (x ^ n * y)) +
          l ((x ^ n * y)⁻¹ * (y ^ n * y)) := by
        simpa only [pow_succ] using
          norm_triangle l (x ^ n * x) (x ^ n * y) (y ^ n * y)
      _ = l (x⁻¹ * y) + l ((x ^ n * y)⁻¹ * (y ^ n * y)) := by
        congr 2
        group
      _ ≤ l (x⁻¹ * y) + A * l ((x ^ n)⁻¹ * y ^ n) :=
        add_le_add le_rfl (hy.right_mul (x ^ n) (y ^ n))
      _ ≤ l (x⁻¹ * y) + A * ((n : ℝ) * A ^ n * l (x⁻¹ * y)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hA0)
      _ ≤ ((n + 1 : ℕ) : ℝ) * A ^ (n + 1) * l (x⁻¹ * y) := by
        have hp : 1 ≤ A ^ (n + 1) := one_le_pow₀ hA
        have hD' := mul_le_mul_of_nonneg_right hp hD
        rw [pow_succ] at hD' ⊢
        push_cast
        nlinarith only [hD']

theorem ConjBound.mono {l : GroupNorm G} {g : G} {A B : ℝ}
    (hg : ConjBound l g A) (hAB : A ≤ B) : ConjBound l g B := by
  intro x
  exact (hg x).trans (mul_le_mul_of_nonneg_right hAB (apply_nonneg l x))

theorem conjBound_exp (l : GroupNorm G) {R C : ℝ} (hR : 0 < R)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {g : G} (hg : l g < R) :
    ConjBound l g (Real.exp (max C (2 / R) * l g)) := by
  apply (conjBound_of_commutator l hR hcomm hg).mono
  simpa only [add_comm] using Real.add_one_le_exp (max C (2 / R) * l g)

theorem norm_pow_difference_exp (l : GroupNorm G) {R C : ℝ} (hR : 0 < R)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {x y : G} (hy : l y < R) (n : ℕ) :
    l ((x ^ n)⁻¹ * y ^ n) ≤
      (n : ℝ) * Real.exp ((n : ℝ) * max C (2 / R) * l y) * l (x⁻¹ * y) := by
  have hK : 0 ≤ max C (2 / R) := le_trans (by positivity) (le_max_right _ _)
  have hA : 1 ≤ Real.exp (max C (2 / R) * l y) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hK (apply_nonneg l y))
  have hy' : l y⁻¹ < R := by simpa using hy
  have hconj : ConjBound l y⁻¹ (Real.exp (max C (2 / R) * l y)) := by
    simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm hy'
  have h := norm_pow_difference_le l (x := x) hA hconj n
  simpa only [map_inv_eq_map, ← Real.exp_nat_mul, mul_assoc] using h

/-- The error in replacing two half steps by one full step. -/
theorem norm_reblock_two (l : GroupNorm G) {R C : ℝ} (hR : 0 < R)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {a b : G} (ha : l a < R) (hb : l b < R) :
    l ((a ^ 2 * b ^ 2)⁻¹ * (a * b) ^ 2) ≤
      Real.exp (max C (2 / R) * l b) * C * l a * l b := by
  have hb' : l b⁻¹ < R := by simpa using hb
  have ha' : l a⁻¹ < R := by simpa using ha
  have hconj := conjBound_exp l hR hcomm hb'
  have h := hconj (b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹)
  have hid : b⁻¹ * (b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹) * (b⁻¹)⁻¹ =
      (a ^ 2 * b ^ 2)⁻¹ * (a * b) ^ 2 := by
    simp only [pow_two]
    group
  rw [hid, map_inv_eq_map] at h
  have hc := hcomm b⁻¹ a⁻¹ hb' ha'
  simp only [map_inv_eq_map] at hc
  calc
    l ((a ^ 2 * b ^ 2)⁻¹ * (a * b) ^ 2) ≤
        Real.exp (max C (2 / R) * l b) *
          l (b⁻¹ * a⁻¹ * (b⁻¹)⁻¹ * (a⁻¹)⁻¹) := h
    _ ≤ Real.exp (max C (2 / R) * l b) * (C * l b * l a) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
    _ = Real.exp (max C (2 / R) * l b) * C * l a * l b := by ring

/-- Reordering a block of `n` equal increments has a quadratic cost. -/
theorem norm_reblock_with_bound (l : GroupNorm G) (a b : G) {E M : ℝ}
    (hE : 1 ≤ E) (hM : 0 ≤ M)
    (hb : ConjBound l b⁻¹ E) (hab : ConjBound l (a * b)⁻¹ E)
    (n : ℕ)
    (hc : ∀ k : ℕ, k ≤ n → l ((b ^ k)⁻¹ * a⁻¹ * b ^ k * a) ≤ (k : ℝ) * M) :
    l ((a ^ n * b ^ n)⁻¹ * (a * b) ^ n) ≤ (n : ℝ) ^ 2 * E ^ n * M := by
  have hE0 : 0 ≤ E := le_trans zero_le_one hE
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hc k (hk.trans (Nat.le_succ n)))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpow : E ≤ E ^ (n + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hE (Nat.succ_le_succ (Nat.zero_le n))
    have hfirst : l ((a ^ (n + 1) * b ^ (n + 1))⁻¹ * (a ^ n * b ^ n * (a * b))) ≤
        E * ((n : ℝ) * M) := by
      calc
        _ = l (b⁻¹ * ((b ^ n)⁻¹ * a⁻¹ * b ^ n * a) * (b⁻¹)⁻¹) := by
          congr 1
          simp only [pow_succ]
          group
        _ ≤ E * l ((b ^ n)⁻¹ * a⁻¹ * b ^ n * a) := hb _
        _ ≤ E * ((n : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (hc n (Nat.le_succ n)) hE0
    calc
      l ((a ^ (n + 1) * b ^ (n + 1))⁻¹ * (a * b) ^ (n + 1)) ≤
          l ((a ^ (n + 1) * b ^ (n + 1))⁻¹ * (a ^ n * b ^ n * (a * b))) +
          l ((a ^ n * b ^ n * (a * b))⁻¹ * ((a * b) ^ n * (a * b))) := by
        simpa only [pow_succ] using norm_triangle l
          (a ^ (n + 1) * b ^ (n + 1)) (a ^ n * b ^ n * (a * b))
          ((a * b) ^ (n + 1))
      _ ≤ E * ((n : ℝ) * M) + E * l ((a ^ n * b ^ n)⁻¹ * (a * b) ^ n) :=
        add_le_add hfirst (hab.right_mul _ _)
      _ ≤ E * ((n : ℝ) * M) + E * ((n : ℝ) ^ 2 * E ^ n * M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih' hE0)
      _ ≤ E ^ (n + 1) * ((n : ℝ) * M) + E * ((n : ℝ) ^ 2 * E ^ n * M) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hpow (mul_nonneg hn0 hM)) le_rfl
      _ = ((n : ℝ) + (n : ℝ) ^ 2) * E ^ (n + 1) * M := by
        rw [pow_succ]
        ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * E ^ (n + 1) * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hE0 _)
        push_cast
        nlinarith

theorem norm_reblock_exp (l : GroupNorm G) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    {a b : G} (ha : l a < R) (hb : l b < R) (n : ℕ)
    (hnb : (n : ℝ) * l b < R) :
    l ((a ^ n * b ^ n)⁻¹ * (a * b) ^ n) ≤
      (n : ℝ) ^ 2 * Real.exp ((n : ℝ) * max C (2 / R) * (l a + l b)) *
        (C * l a * l b) := by
  let K := max C (2 / R)
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hsum : 0 ≤ K * (l a + l b) :=
    mul_nonneg hK (add_nonneg (apply_nonneg l a) (apply_nonneg l b))
  have ha' : ConjBound l a⁻¹ (Real.exp (K * l a)) := by
    simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm (g := a⁻¹) (by simpa using ha)
  have hb' : ConjBound l b⁻¹ (Real.exp (K * l b)) := by
    simpa only [map_inv_eq_map] using conjBound_exp l hR hcomm (g := b⁻¹) (by simpa using hb)
  have hconj : ConjBound l (a * b)⁻¹ (Real.exp (K * (l a + l b))) := by
    have h := hb'.mul ha' (Real.exp_nonneg _)
    simpa only [mul_inv_rev, ← Real.exp_add, ← mul_add, add_comm (l b)] using h
  have hconjb : ConjBound l b⁻¹ (Real.exp (K * (l a + l b))) := by
    apply hb'.mono
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hK (apply_nonneg l a)]
  have hc : ∀ k : ℕ, k ≤ n →
      l ((b ^ k)⁻¹ * a⁻¹ * b ^ k * a) ≤ (k : ℝ) * (C * l a * l b) := by
    intro k hk
    have hk' : (k : ℝ) * l b < R :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (apply_nonneg l b)).trans_lt hnb
    have hbk : l ((b ^ k)⁻¹) < R := by
      rw [map_inv_eq_map]
      exact (norm_pow_le l b k).trans_lt hk'
    have h := hcomm (b ^ k)⁻¹ a⁻¹ hbk (by simpa using ha)
    simp only [map_inv_eq_map, inv_inv] at h
    calc
      _ ≤ C * l (b ^ k) * l a := h
      _ ≤ C * ((k : ℝ) * l b) * l a := by
        gcongr
        exact norm_pow_le l b k
      _ = (k : ℝ) * (C * l a * l b) := by ring
  have h := norm_reblock_with_bound l a b (Real.one_le_exp_iff.mpr hsum)
    (mul_nonneg (mul_nonneg hC (apply_nonneg l a)) (apply_nonneg l b)) hconjb hconj n hc
  simpa only [← Real.exp_nat_mul, mul_assoc] using h

end Submission.Obl.hs304_exponential_trotter_space
