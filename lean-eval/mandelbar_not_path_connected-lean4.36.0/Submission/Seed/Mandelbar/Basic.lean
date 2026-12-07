import Submission.Port.RealIrreducible
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Mandelbar (tricorn): elementary facts

Seed library for `mandelbar_not_path_connected`.

* the critical orbit `orbit c n = (Tantibar c)^[n] 0` and its recursion;
* the second iterate is the holomorphic quartic `(z² + c̄)² + c`;
* symmetries: `c ↦ c̄` and `c ↦ ω c` (`ω³ = 1`) preserve the tricorn;
* escape radius two: `c ∈ Mandelbar ↔ ∀ n, ‖orbit c n‖ ≤ 2`, the tricorn is closed,
  contained in `closedBall 0 2`, compact;
* the real segment `[-2, 1/4]` lies in the tricorn; `0 ∈ Mandelbar` (child C4);
* the parameter `cW` used by the first split (centre region of a non-symmetric period-5
  hyperbolic component) and the root reduction `not_isPathConnected_of`.

The escape-radius part is a port (from `z² + c` to `z̄² + c`) of `Submission.Helpers` of our
accepted `mandelbrot_connected` answer (see `Submission.Seed.MandelbrotConnected.Helpers`).
-/

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Seed.Mandelbar

/-! ### The critical orbit -/

/-- The critical orbit `n ↦ f_c^n(0)` of `f_c(z) = z̄² + c`. -/
def orbit (c : ℂ) (n : ℕ) : ℂ := (Tantibar c)^[n] 0

@[simp]
theorem orbit_zero (c : ℂ) : orbit c 0 = 0 := by
  simp [orbit]

@[simp]
theorem orbit_succ (c : ℂ) (n : ℕ) : orbit c (n + 1) = conj (orbit c n) ^ 2 + c := by
  simp [orbit, Function.iterate_succ_apply', Tantibar]

theorem tantibar_apply (c z : ℂ) : Tantibar c z = conj z ^ 2 + c := rfl

theorem mem_mandelbar_iff_orbit (c : ℂ) :
    c ∈ Mandelbar ↔ ∃ M : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ M := Iff.rfl

@[simp]
theorem orbit_zero_parameter (n : ℕ) : orbit 0 n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- **Child C4.** The centre of the main hyperbolic component lies in the tricorn. -/
theorem zero_mem_mandelbar : (0 : ℂ) ∈ Mandelbar :=
  ⟨0, fun n => by
    rw [show (Tantibar 0)^[n] 0 = orbit 0 n from rfl, orbit_zero_parameter, norm_zero]⟩

/-! ### Real and imaginary parts, second iterate -/

@[simp]
theorem tantibar_re (c z : ℂ) : (Tantibar c z).re = z.re ^ 2 - z.im ^ 2 + c.re := by
  simp [Tantibar, sq]

@[simp]
theorem tantibar_im (c z : ℂ) : (Tantibar c z).im = -(2 * z.re * z.im) + c.im := by
  simp [Tantibar, sq]
  ring

/-- The second iterate is the holomorphic quartic `(z² + c̄)² + c`. -/
theorem tantibar_two (c z : ℂ) :
    Tantibar c (Tantibar c z) = (z ^ 2 + conj c) ^ 2 + c := by
  simp [Tantibar, map_add, map_pow]

theorem tantibar_conj (c z : ℂ) :
    Tantibar (conj c) (conj z) = conj (Tantibar c z) := by
  simp [Tantibar, map_add, map_pow]

theorem orbit_conj (c : ℂ) (n : ℕ) : orbit (conj c) n = conj (orbit c n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbit_succ, orbit_succ, ih]; simp [map_add, map_pow]

/-- The norm of `Tantibar` only sees `‖z‖²`: the same estimates as for `z² + c`. -/
theorem norm_tantibar_le (c z : ℂ) : ‖Tantibar c z‖ ≤ ‖z‖ ^ 2 + ‖c‖ := by
  calc ‖Tantibar c z‖ = ‖conj z ^ 2 + c‖ := rfl
    _ ≤ ‖conj z ^ 2‖ + ‖c‖ := norm_add_le _ _
    _ = ‖z‖ ^ 2 + ‖c‖ := by rw [norm_pow, Complex.norm_conj]

theorem norm_sq_sub_norm_le_norm_tantibar (c z : ℂ) :
    ‖z‖ ^ 2 - ‖c‖ ≤ ‖Tantibar c z‖ := by
  calc
    ‖z‖ ^ 2 - ‖c‖ = ‖conj z ^ 2‖ - ‖c‖ := by rw [norm_pow, Complex.norm_conj]
    _ ≤ ‖conj z ^ 2 + c‖ := norm_sub_le_norm_add _ _
    _ = ‖Tantibar c z‖ := rfl

/-- `‖f_c(z) - f_c(a)‖ = ‖z - a‖ ‖z + a‖`. -/
theorem norm_tantibar_sub (c z a : ℂ) :
    ‖Tantibar c z - Tantibar c a‖ = ‖z - a‖ * ‖z + a‖ := by
  have : Tantibar c z - Tantibar c a = conj ((z - a) * (z + a)) := by
    simp only [Tantibar, map_mul, map_sub, map_add]
    ring
  rw [this, Complex.norm_conj, norm_mul]

/-! ### Symmetries -/

/-- Rotation by a cube root of unity `ω` (with `ω̄ = ω²`) conjugates `f_c` to `f_{ωc}`. -/
theorem tantibar_rot {ω : ℂ} (h3 : ω ^ 3 = 1) (hc : conj ω = ω ^ 2) (c z : ℂ) :
    Tantibar (ω * c) (ω * z) = ω * Tantibar c z := by
  simp only [Tantibar, map_mul, hc]
  have : (ω ^ 2) ^ 2 = ω := by
    calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [h3, one_mul]
  rw [mul_pow, this]; ring

theorem tantibar_rot_iter {ω : ℂ} (h3 : ω ^ 3 = 1) (hc : conj ω = ω ^ 2) (c z : ℂ)
    (n : ℕ) : (Tantibar (ω * c))^[n] (ω * z) = ω * (Tantibar c)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, tantibar_rot h3 hc]

theorem mandelbar_rot {ω : ℂ} (h3 : ω ^ 3 = 1) (hc : conj ω = ω ^ 2) {c : ℂ}
    (h : c ∈ Mandelbar) : ω * c ∈ Mandelbar := by
  obtain ⟨M, hM⟩ := h
  have hω : ‖ω‖ = 1 := by
    have h' : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h'
  refine ⟨M, fun n => ?_⟩
  have := tantibar_rot_iter h3 hc c 0 n
  rw [mul_zero] at this
  rw [this, norm_mul, hω, one_mul]; exact hM n

theorem mandelbar_conj {c : ℂ} (h : c ∈ Mandelbar) : conj c ∈ Mandelbar := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun n => ?_⟩
  have := orbit_conj c n
  simp only [orbit] at this
  rw [this, Complex.norm_conj]; exact hM n

theorem conj_mem_mandelbar_iff (c : ℂ) : conj c ∈ Mandelbar ↔ c ∈ Mandelbar :=
  ⟨fun h => by simpa using mandelbar_conj h, mandelbar_conj⟩

/-! ### Escape radius two -/

/-- Once an orbit point lies outside both the radius-two disk and the parameter disk, the next
orbit point has strictly larger norm. -/
theorem norm_lt_norm_tantibar {c z : ℂ} (h₂ : 2 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) :
    ‖z‖ < ‖Tantibar c z‖ := by
  have hsq : ‖z‖ + ‖c‖ < ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg c]
  calc
    ‖z‖ < ‖z‖ ^ 2 - ‖c‖ := by linarith
    _ ≤ ‖Tantibar c z‖ := norm_sq_sub_norm_le_norm_tantibar c z

theorem norm_parameter_le_orbit_of_two_lt {c : ℂ} (hc : 2 < ‖c‖) :
    ∀ n : ℕ, 1 ≤ n → ‖c‖ ≤ ‖orbit c n‖ := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
          have hprev : ‖c‖ ≤ ‖orbit c (n + 1)‖ := ih (by omega)
          have hnext :=
            norm_lt_norm_tantibar (c := c) (z := orbit c (n + 1)) (hc.trans_le hprev) hprev
          have heq : orbit c (n + 1 + 1) = Tantibar c (orbit c (n + 1)) := by
            rw [orbit_succ]; rfl
          rw [heq]
          exact hprev.trans hnext.le

theorem norm_parameter_le_orbit_of_orbit_two_lt {c : ℂ} {n : ℕ}
    (hn : 2 < ‖orbit c n‖) : ‖c‖ ≤ ‖orbit c n‖ := by
  by_cases hc : ‖c‖ ≤ 2
  · exact hc.trans hn.le
  · apply norm_parameter_le_orbit_of_two_lt (lt_of_not_ge hc) n
    exact Nat.one_le_iff_ne_zero.mpr fun hn0 => by
      subst n
      norm_num at hn

/-- An orbit that crosses radius two grows at least linearly thereafter. -/
theorem orbit_linear_escape {c : ℂ} {n : ℕ} (hn : 2 < ‖orbit c n‖) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, ‖orbit c n‖ + (k : ℝ) * δ ≤ ‖orbit c (n + k)‖ := by
  let a := ‖orbit c n‖
  let δ := a * (a - 2)
  have ha : 2 < a := hn
  have hc : ‖c‖ ≤ a := norm_parameter_le_orbit_of_orbit_two_lt hn
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith
  refine ⟨δ, hδ, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcur : a ≤ ‖orbit c (n + k)‖ := by
        nlinarith
      have hprod :
          0 ≤ (‖orbit c (n + k)‖ - a) *
            (‖orbit c (n + k)‖ + a - 1) := by
        apply mul_nonneg
        · linarith
        · nlinarith [norm_nonneg (orbit c (n + k))]
      have hinc :
          ‖orbit c (n + k)‖ + δ ≤
            ‖orbit c (n + k)‖ ^ 2 - ‖c‖ := by
        dsimp [δ]
        nlinarith [hprod]
      have heq : orbit c (n + (k + 1)) = Tantibar c (orbit c (n + k)) := by
        rw [← Nat.add_assoc, orbit_succ]; rfl
      calc
        a + (↑(k + 1) : ℝ) * δ =
            (a + (k : ℝ) * δ) + δ := by
              push_cast
              ring
        _ ≤ ‖orbit c (n + k)‖ + δ := by linarith
        _ ≤ ‖orbit c (n + k)‖ ^ 2 - ‖c‖ := hinc
        _ ≤ ‖Tantibar c (orbit c (n + k))‖ :=
          norm_sq_sub_norm_le_norm_tantibar c (orbit c (n + k))
        _ = ‖orbit c (n + (k + 1))‖ := by rw [heq]

/-- Once the orbit leaves the closed disk of radius two it never returns. -/
theorem two_lt_orbit_add {c : ℂ} {n : ℕ} (hn : 2 < ‖orbit c n‖) (k : ℕ) :
    2 < ‖orbit c (n + k)‖ := by
  obtain ⟨δ, hδ, h⟩ := orbit_linear_escape hn
  have := h k
  have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
  linarith [h k]

theorem orbit_norm_le_two_of_bounded {c : ℂ}
    (hbounded : ∃ M : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ M) (n : ℕ) :
    ‖orbit c n‖ ≤ 2 := by
  rcases hbounded with ⟨M, hM⟩
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  rcases orbit_linear_escape hn' with ⟨δ, hδ, hgrow⟩
  obtain ⟨k : ℕ, hk⟩ :=
    exists_nat_gt ((M - ‖orbit c n‖) / δ)
  have hlarge : M < ‖orbit c n‖ + (k : ℝ) * δ := by
    have hk' : M - ‖orbit c n‖ < (k : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hk
    linarith
  exact (not_lt_of_ge (hM (n + k))) (hlarge.trans_le (hgrow k))

/-- Escape radius two. -/
theorem mem_mandelbar_iff (c : ℂ) :
    c ∈ Mandelbar ↔ ∀ n : ℕ, ‖orbit c n‖ ≤ 2 := by
  change (∃ M : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ M) ↔ _
  constructor
  · exact fun h n => orbit_norm_le_two_of_bounded h n
  · exact fun h => ⟨2, h⟩

/-- If the orbit stays bounded by two along the multiples of `p > 0`, it is bounded. -/
theorem mem_mandelbar_of_orbit_mul_le {c : ℂ} {p : ℕ} (hp : 0 < p)
    (h : ∀ m : ℕ, ‖orbit c (p * m)‖ ≤ 2) : c ∈ Mandelbar := by
  rw [mem_mandelbar_iff]
  intro n
  by_contra hn
  have hn' : 2 < ‖orbit c n‖ := lt_of_not_ge hn
  have hle : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  have := two_lt_orbit_add hn' (p * n - n)
  rw [Nat.add_sub_cancel' hle] at this
  exact absurd (h n) (not_le.mpr this)

/-- The `n`th closed escape-time approximant. -/
def escapeSet (n : ℕ) : Set ℂ := {c | ‖orbit c n‖ ≤ 2}

theorem mandelbar_eq_iInter_escapeSet :
    Mandelbar = ⋂ n : ℕ, escapeSet n := by
  ext c
  simp [mem_mandelbar_iff, escapeSet]

theorem continuous_orbit : ∀ n : ℕ, Continuous fun c : ℂ => orbit c n
  | 0 => by
      simpa [orbit] using
        (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
  | n + 1 => by
      simp only [orbit_succ]
      exact ((Complex.continuous_conj.comp (continuous_orbit n)).pow 2).add continuous_id

/-- The orbit is jointly continuous in the parameter and the starting point. -/
theorem continuous_iterate_tantibar (n : ℕ) :
    Continuous fun p : ℂ × ℂ => (Tantibar p.1)^[n] p.2 := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
      simp only [iterate_succ_apply', Tantibar]
      exact ((Complex.continuous_conj.comp ih).pow 2).add continuous_fst

theorem isClosed_escapeSet (n : ℕ) : IsClosed (escapeSet n) :=
  isClosed_le (continuous_orbit n).norm continuous_const

theorem isClosed_mandelbar : IsClosed Mandelbar := by
  rw [mandelbar_eq_iInter_escapeSet]
  exact isClosed_iInter isClosed_escapeSet

theorem mandelbar_subset_closedBall :
    Mandelbar ⊆ Metric.closedBall (0 : ℂ) 2 := by
  intro c hc
  have h := (mem_mandelbar_iff c).mp hc 1
  simpa [Metric.mem_closedBall, dist_eq_norm] using h

theorem isCompact_mandelbar : IsCompact Mandelbar := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  exact ⟨isClosed_mandelbar, Metric.isBounded_closedBall.subset mandelbar_subset_closedBall⟩

/-! ### Real parameters: on `ℝ` the tricorn is the real Mandelbrot slice `[-2, 1/4]` -/

/-- The critical orbit restricted to real parameters (`conj` is trivial on `ℝ`). -/
def realOrbit (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => realOrbit x n ^ 2 + x

@[simp]
theorem realOrbit_zero (x : ℝ) : realOrbit x 0 = 0 := rfl

@[simp]
theorem realOrbit_succ (x : ℝ) (n : ℕ) :
    realOrbit x (n + 1) = realOrbit x n ^ 2 + x := rfl

theorem orbit_ofReal (x : ℝ) :
    ∀ n : ℕ, orbit (x : ℂ) n = (realOrbit x n : ℂ)
  | 0 => by simp
  | n + 1 => by
      rw [orbit_succ, realOrbit_succ, orbit_ofReal x n, Complex.conj_ofReal]
      norm_cast

theorem orbit_norm_le_half_of_norm_parameter_le_quarter {c : ℂ}
    (hc : ‖c‖ ≤ (1 / 4 : ℝ)) :
    ∀ n : ℕ, ‖orbit c n‖ ≤ (1 / 2 : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have := norm_tantibar_le c (orbit c n)
      have heq : orbit c (n + 1) = Tantibar c (orbit c n) := by rw [orbit_succ]; rfl
      rw [heq]
      calc ‖Tantibar c (orbit c n)‖ ≤ ‖orbit c n‖ ^ 2 + ‖c‖ := this
        _ ≤ (1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) := by gcongr
        _ = (1 / 2 : ℝ) := by norm_num

/-- The closed parameter disk of radius `1/4` lies in the tricorn. -/
theorem closedBall_quarter_subset_mandelbar :
    Metric.closedBall (0 : ℂ) (1 / 4) ⊆ Mandelbar := by
  intro c hc
  rw [Metric.mem_closedBall, dist_zero_right] at hc
  exact ⟨1 / 2, orbit_norm_le_half_of_norm_parameter_le_quarter hc⟩

theorem realOrbit_mem_interval_of_nonpos {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 0) :
    ∀ n : ℕ,
      x ≤ realOrbit x (n + 1) ∧
        realOrbit x (n + 1) ≤ x ^ 2 + x := by
  have hu_neg : x ^ 2 + x ≤ -x := by
    have hprod :=
      mul_nonpos_of_nonpos_of_nonneg hupper (by linarith : 0 ≤ x + 2)
    nlinarith
  intro n
  induction n with
  | zero =>
      simp only [realOrbit_succ, realOrbit_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_add]
      constructor
      · exact le_rfl
      · nlinarith [sq_nonneg x]
  | succ n ih =>
      let z := realOrbit x (n + 1)
      have hzlower : x ≤ z := by simpa only [z] using ih.1
      have hzupper : z ≤ -x := by
        dsimp [z]
        exact ih.2.trans hu_neg
      have hprod :=
        mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hzlower) (by linarith : z + x ≤ 0)
      change x ≤ z ^ 2 + x ∧ z ^ 2 + x ≤ x ^ 2 + x
      constructor
      · nlinarith [sq_nonneg z]
      · nlinarith

theorem orbit_norm_le_two_of_real_parameter {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 1 / 4) :
    ∀ n : ℕ, ‖orbit (x : ℂ) n‖ ≤ 2 := by
  intro n
  by_cases hx : x ≤ 0
  · cases n with
    | zero => simp
    | succ n =>
        have hinter :=
          realOrbit_mem_interval_of_nonpos hlower hx n
        have hu_neg : x ^ 2 + x ≤ -x := by
          have hprod :=
            mul_nonpos_of_nonpos_of_nonneg hx (by linarith : 0 ≤ x + 2)
          nlinarith
        have habs : |realOrbit x (n + 1)| ≤ -x := by
          rw [abs_le]
          constructor
          · simpa only [neg_neg] using hinter.1
          · exact hinter.2.trans hu_neg
        rw [orbit_ofReal, Complex.norm_real, Real.norm_eq_abs]
        linarith
  · have hx0 : 0 ≤ x := le_of_not_ge hx
    have hnorm : ‖(x : ℂ)‖ ≤ (1 / 4 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      exact hupper
    have hhalf :=
      orbit_norm_le_half_of_norm_parameter_le_quarter hnorm n
    linarith

/-- The real segment `[-2, 1/4]` lies in the tricorn (the tricorn and the Mandelbrot set agree
on `ℝ`). -/
theorem ofReal_mem_mandelbar {x : ℝ}
    (hlower : -2 ≤ x) (hupper : x ≤ 1 / 4) :
    (x : ℂ) ∈ Mandelbar :=
  (mem_mandelbar_iff (x : ℂ)).2 (orbit_norm_le_two_of_real_parameter hlower hupper)

/-! ### The first split: base point `cW` and the root reduction -/

/-- A parameter in the non-symmetric period-5 hyperbolic component `W` used by the first split:
`cW = -5883/5000 + (447/2500) i` (the centre of `W` is ≈ `-1.176639 + 0.178793 i`). -/
noncomputable def cW : ℂ := ⟨-5883 / 5000, 447 / 2500⟩

@[simp] theorem cW_re : cW.re = -5883 / 5000 := rfl
@[simp] theorem cW_im : cW.im = 447 / 2500 := rfl

/-- `cW` written out, as the frozen statements of the split write it (a frozen type cannot
name a seed definition): `Complex.mk (-5883 / 5000) (447 / 2500)`. -/
theorem cW_eq_mk : cW = Complex.mk (-5883 / 5000) (447 / 2500) := rfl

/-- Root reduction: two points of `F` that cannot be joined inside `F`. -/
theorem not_isPathConnected_of {X : Type*} [TopologicalSpace X] {F : Set X} {x y : X}
    (hx : x ∈ F) (hy : y ∈ F) (h : ¬ JoinedIn F x y) : ¬ IsPathConnected F := by
  intro hF
  exact h (hF.joinedIn x hx y hy)

end Submission.Seed.Mandelbar
