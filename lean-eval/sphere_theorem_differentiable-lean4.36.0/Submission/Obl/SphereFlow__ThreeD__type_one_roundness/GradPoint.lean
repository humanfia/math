import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradientAlgebra

/-!
# Pointwise inequalities for Hamilton's gradient estimate, in an orthonormal frame

At a point, in a frame orthonormal for the metric, write `Rc` for the Ricci tensor (symmetric,
positive semidefinite), `A k i j = (∇ₖ Ric)ᵢⱼ` (symmetric in `i, j`), and `s k = ∂ₖ S`, with
`s k = Σᵢ A k i i` (trace) and `Σᵢ A i i k = s k / 2` (contracted Bianchi). Put

* `S = Σ Rcᵢᵢ`, `N = |Ric|²`, `U = N - S²/3 = |Ric°|²`,
* `G = |∇S|²`, `D = |∇Ric|²`, `H = D - G/3 = |∇Ric°|²`,
* `dN k = 2 Σ Rcᵢⱼ A k i j` (the derivative of `N`), `dU k = dN k - (2/3) S s k`.

The inequalities fed into the maximum principle of `HamiltonEstimate` hold.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace GradPoint

open Finset

variable (Rc : Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ)

/-- The scalar curvature. -/
def sc : ℝ := ∑ i, Rc i i

/-- `|Ric|²`. -/
def nn : ℝ := ∑ i, ∑ j, Rc i j ^ 2

/-- `|∇S|²`. -/
def gg : ℝ := ∑ k, s k ^ 2

/-- `|∇Ric|²`. -/
def dd : ℝ := ∑ k, ∑ i, ∑ j, A k i j ^ 2

/-- The derivative of `|Ric|²`. -/
def dN (k : Fin 3) : ℝ := 2 * ∑ i, ∑ j, Rc i j * A k i j

/-- `C₃ = tr (Ric³)`. -/
def cub : ℝ := ∑ i, ∑ j, ∑ k, Rc i j * Rc j k * Rc k i

/-- Positive semidefiniteness of a matrix, as a quadratic form. -/
def PSD (X : Fin 3 → Fin 3 → ℝ) : Prop := ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, X i j * v i * v j

theorem sq_sc_le : sc Rc ^ 2 ≤ 3 * nn Rc := by
  simp only [sc, nn, Fin.sum_univ_three]
  nlinarith [sq_nonneg (Rc 0 0 - Rc 1 1), sq_nonneg (Rc 1 1 - Rc 2 2),
    sq_nonneg (Rc 0 0 - Rc 2 2), sq_nonneg (Rc 0 1), sq_nonneg (Rc 0 2), sq_nonneg (Rc 1 0),
    sq_nonneg (Rc 1 2), sq_nonneg (Rc 2 0), sq_nonneg (Rc 2 1)]

/-- A nonnegative binary quadratic form has nonnegative discriminant part. -/
theorem quad_minor {a b c : ℝ} (hq : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using hq 1 0
  have hc : 0 ≤ c := by simpa using hq 0 1
  rcases eq_or_lt_of_le hc with h0 | hpos
  · have hb : b = 0 := by
      by_contra hne
      have h2 := hq 1 (-(a + 1) / (2 * b))
      have e : 2 * b * 1 * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp
      rw [← h0, e] at h2
      nlinarith
    rw [hb, ← h0]; simp
  · have h2 := hq c (-b)
    nlinarith [h2]

theorem psd_diag (X : Fin 3 → Fin 3 → ℝ) (hpsd : PSD X) (i : Fin 3) : 0 ≤ X i i := by
  have h := hpsd (fun k => if k = i then 1 else 0)
  fin_cases i <;> simpa [Fin.sum_univ_three] using h

theorem psd_minor01 (X : Fin 3 → Fin 3 → ℝ) (hX : ∀ i j, X i j = X j i) (hpsd : PSD X) :
    X 0 1 ^ 2 ≤ X 0 0 * X 1 1 := by
  refine quad_minor fun x y => ?_
  have h := hpsd ![x, y, 0]
  simp [Fin.sum_univ_three, hX 1 0] at h
  nlinarith [h]

theorem psd_minor02 (X : Fin 3 → Fin 3 → ℝ) (hX : ∀ i j, X i j = X j i) (hpsd : PSD X) :
    X 0 2 ^ 2 ≤ X 0 0 * X 2 2 := by
  refine quad_minor fun x y => ?_
  have h := hpsd ![x, 0, y]
  simp [Fin.sum_univ_three, hX 2 0] at h
  nlinarith [h]

theorem psd_minor12 (X : Fin 3 → Fin 3 → ℝ) (hX : ∀ i j, X i j = X j i) (hpsd : PSD X) :
    X 1 2 ^ 2 ≤ X 1 1 * X 2 2 := by
  refine quad_minor fun x y => ?_
  have h := hpsd ![0, x, y]
  simp [Fin.sum_univ_three, hX 2 1] at h
  nlinarith [h]

theorem nn_le_sq_sc (hRs : ∀ i j, Rc i j = Rc j i) (hpsd : PSD Rc) :
    nn Rc ≤ sc Rc ^ 2 := by
  have m01 := psd_minor01 Rc hRs hpsd
  have m02 := psd_minor02 Rc hRs hpsd
  have m12 := psd_minor12 Rc hRs hpsd
  simp only [sc, nn, Fin.sum_univ_three]
  rw [hRs 1 0, hRs 2 0, hRs 2 1]
  nlinarith

theorem sc_nonneg (hpsd : PSD Rc) : 0 ≤ sc Rc := by
  simp only [sc, Fin.sum_univ_three]
  linarith [psd_diag Rc hpsd 0, psd_diag Rc hpsd 1, psd_diag Rc hpsd 2]

/-- The reaction term of `|Ric°|²`: `S ⟪Ric, Ric⟫ ≤ 3 tr (Ric³)`, i.e.
`10 S N - 8 C₃ - 2 S³ - (4/3) S N ≤ 6 S U`. -/
theorem reaction_tracefree (hRs : ∀ i j, Rc i j = Rc j i) (hpsd : PSD Rc) :
    10 * sc Rc * nn Rc - 8 * cub Rc - 2 * sc Rc ^ 3 - 4 / 3 * sc Rc * nn Rc ≤
      6 * sc Rc * (nn Rc - sc Rc ^ 2 / 3) := by
  set S := sc Rc with hS
  -- `3 C₃ - S N = Σᵢ Q(N°ᵢ)` with `Q = 3 Rc + S I ⪰ 0` and `N°` the tracefree part
  let Nt : Fin 3 → Fin 3 → ℝ := fun i j => Rc i j - S / 3 * (if i = j then 1 else 0)
  let X : Fin 3 → Fin 3 → ℝ := fun j k => 3 * Rc j k + S * (if j = k then 1 else 0)
  have hXpsd : PSD X := by
    intro v
    have h1 := hpsd v
    have h2 : 0 ≤ S * ∑ i, v i ^ 2 :=
      mul_nonneg (sc_nonneg Rc hpsd) (sum_nonneg fun i _ => sq_nonneg _)
    have e : ∑ i, ∑ j, X i j * v i * v j =
        3 * ∑ i, ∑ j, Rc i j * v i * v j + S * ∑ i, v i ^ 2 := by
      simp only [X, Fin.sum_univ_three]
      simp
      ring
    rw [e]; linarith
  have hsum : 0 ≤ ∑ i, ∑ j, ∑ k, X j k * Nt i j * Nt i k :=
    sum_nonneg fun i _ => hXpsd (fun j => Nt i j)
  have hid : ∑ i, ∑ j, ∑ k, X j k * Nt i j * Nt i k = 3 * cub Rc - S * nn Rc := by
    simp only [X, Nt, cub, nn, hS, sc, Fin.sum_univ_three]
    simp
    rw [hRs 1 0, hRs 2 0, hRs 2 1]
    ring
  rw [hid] at hsum
  nlinarith

/-! ### First-order terms -/

/-- The tracefree part of `∇Ric`. -/
noncomputable def Bt (k i j : Fin 3) : ℝ := A k i j - s k / 3 * (if i = j then 1 else 0)

/-- The tracefree part of `Ric`. -/
noncomputable def Rt (i j : Fin 3) : ℝ := Rc i j - sc Rc / 3 * (if i = j then 1 else 0)

theorem dd_decomp (htrace : ∀ k, ∑ i, A k i i = s k) :
    dd A = (∑ k, ∑ i, ∑ j, Bt A s k i j ^ 2) + gg s / 3 :=
  ricci_derivative_norm_decomposition A (Bt A s) s (fun _ _ _ => rfl) htrace

theorem hh_nonneg (htrace : ∀ k, ∑ i, A k i i = s k) : 0 ≤ dd A - gg s / 3 := by
  rw [dd_decomp A s htrace]
  have : 0 ≤ ∑ k, ∑ i, ∑ j, Bt A s k i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem gg_le_hh (htrace : ∀ k, ∑ i, A k i i = s k) (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    gg s ≤ 108 * (dd A - gg s / 3) := by
  have h1 := tracefree_derivative_divergence A (Bt A s) s (fun _ _ _ => rfl) hdiv
  have h2 := tracefree_bianchi_gradient_bound (Bt A s) s h1
  rw [dd_decomp A s htrace]
  simp only [gg] at h2 ⊢
  linarith

theorem gg_nonneg : 0 ≤ gg s := sum_nonneg fun _ _ => sq_nonneg _

theorem dd_nonneg : 0 ≤ dd A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem gg_le_dd (htrace : ∀ k, ∑ i, A k i i = s k) : gg s ≤ 3 * dd A := by
  rw [dd_decomp A s htrace]
  have : 0 ≤ ∑ k, ∑ i, ∑ j, Bt A s k i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have := gg_nonneg s
  linarith

theorem rt_sq :
    ∑ i, ∑ j, Rt Rc i j ^ 2 = nn Rc - sc Rc ^ 2 / 3 := by
  simp only [Rt, nn, sc, Fin.sum_univ_three]
  simp
  ring

theorem rt_bt (htrace : ∀ k, ∑ i, A k i i = s k) (k : Fin 3) :
    2 * ∑ i, ∑ j, Rt Rc i j * Bt A s k i j = dN Rc A k - 2 / 3 * sc Rc * s k := by
  have ht := htrace k
  simp only [Fin.sum_univ_three] at ht
  simp only [Rt, Bt, dN, sc, Fin.sum_univ_three]
  simp
  rw [← ht]
  ring

/-- The mixed term `P = 2 ⟪∇S, ∇U⟫` satisfies `P² ≤ 16 G U H`. -/
theorem mixed_bound (hRs : ∀ i j, Rc i j = Rc j i) (htrace : ∀ k, ∑ i, A k i i = s k) :
    (2 * ∑ k, s k * (dN Rc A k - 2 / 3 * sc Rc * s k)) ^ 2 ≤
      16 * gg s * (nn Rc - sc Rc ^ 2 / 3) * (dd A - gg s / 3) := by
  have h := scalar_tracefree_mixed_bound (Rt Rc) (Bt A s) s
  have e1 : 2 * ∑ k, s k * (dN Rc A k - 2 / 3 * sc Rc * s k) =
      4 * ∑ i, s i * ∑ j, ∑ k, Rt Rc j k * Bt A s i j k := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← rt_bt Rc A s htrace k]
    ring
  have hdd : ∑ k, ∑ i, ∑ j, Bt A s k i j ^ 2 = dd A - gg s / 3 := by
    rw [dd_decomp A s htrace]; ring
  rw [rt_sq Rc, hdd] at h
  rw [e1]
  calc _ ≤ _ := h
    _ = _ := by simp only [gg]

/-- Cauchy-Schwarz for the gradient reaction term `V = 4 ⟪∇S, ∇|Ric|²⟫`. -/
theorem cross_bound :
    (4 * ∑ k, s k * dN Rc A k) ^ 2 ≤ 64 * gg s * nn Rc * dd A := by
  let q : Fin 3 → ℝ := fun k => ∑ i, ∑ j, Rc i j * A k i j
  have hrow (k : Fin 3) : q k ^ 2 ≤ nn Rc * ∑ i, ∑ j, A k i j ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3))
      (fun p => Rc p.1 p.2) (fun p => A k p.1 p.2)
    simpa only [Fintype.sum_prod_type, nn] using h
  have hrows : ∑ k, q k ^ 2 ≤ nn Rc * dd A := by
    rw [dd, mul_sum]
    exact sum_le_sum fun k _ => hrow k
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3)) s q
  have e : 4 * ∑ k, s k * dN Rc A k = 8 * ∑ k, s k * q k := by
    simp only [dN, q, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  have hg := gg_nonneg s
  have hscale := mul_le_mul_of_nonneg_left hrows hg
  simp only [gg] at hg hscale ⊢
  nlinarith

/-- The gradient reaction bound `4 ⟪∇S, ∇|Ric|²⟫ ≤ 592 S H`. -/
theorem gradient_reaction (hRs : ∀ i j, Rc i j = Rc j i) (hpsd : PSD Rc)
    (htrace : ∀ k, ∑ i, A k i i = s k) (hdiv : ∀ k, ∑ i, A i i k = s k / 2) :
    4 * ∑ k, s k * dN Rc A k ≤ 592 * sc Rc * (dd A - gg s / 3) :=
  scalar_gradient_evolution_bound (sc_nonneg Rc hpsd) (dd_nonneg A) (nn_le_sq_sc Rc hRs hpsd)
    (gg_nonneg s) (gg_le_dd A s htrace) (by ring) (gg_le_hh A s htrace hdiv)
    (cross_bound Rc A s) le_rfl

end GradPoint

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
