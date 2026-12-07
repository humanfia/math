import Mathlib

open MvPolynomial
open Filter
open scoped Topology

private lemma putnam_2003_a4_quadratic_discrim_nonpos {u v w : ℝ}
    (h : ∀ x : ℝ, 0 ≤ u * x ^ 2 + v * x + w) :
    v ^ 2 - 4 * u * w ≤ 0 := by
  simpa [discrim, pow_two] using
    (discrim_le_zero (K := ℝ) (a := u) (b := v) (c := w)
      (by simpa [pow_two] using h))

private lemma putnam_2003_a4_monic_leading_abs_le {α β γ K : ℝ}
    (h : ∀ x : ℝ, |α * x ^ 2 + β * x + γ| ≤ |x ^ 2 + K|) :
    |α| ≤ 1 := by
  have hx2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
    exact tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have hβ : Tendsto (fun x : ℝ => β / x) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop tendsto_id
  have hγ : Tendsto (fun x : ℝ => γ / x ^ 2) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop hx2
  have hK : Tendsto (fun x : ℝ => K / x ^ 2) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop hx2
  have hL : Tendsto (fun x : ℝ => |α + β / x + γ / x ^ 2|) atTop (𝓝 |α|) := by
    simpa using ((tendsto_const_nhds.add hβ).add hγ).abs
  have hR : Tendsto (fun x : ℝ => |1 + K / x ^ 2|) atTop (𝓝 (1 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hK).abs
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have hdiv := div_le_div_of_nonneg_right (h x) hx2pos.le
  convert hdiv using 1
  · calc
      |α + β / x + γ / x ^ 2| = |(α * x ^ 2 + β * x + γ) / x ^ 2| := by
        congr 1
        field_simp [hx0]
      _ = |α * x ^ 2 + β * x + γ| / |x ^ 2| := by rw [abs_div]
      _ = |α * x ^ 2 + β * x + γ| / x ^ 2 := by rw [abs_of_pos hx2pos]
  · calc
      |1 + K / x ^ 2| = |(x ^ 2 + K) / x ^ 2| := by
        congr 1
        field_simp [hx0]
      _ = |x ^ 2 + K| / |x ^ 2| := by rw [abs_div]
      _ = |x ^ 2 + K| / x ^ 2 := by rw [abs_of_pos hx2pos]

private lemma putnam_2003_a4_monic_abs_discrim_le_of_pos {α β γ K : ℝ} (hK : 0 < K)
    (h : ∀ x : ℝ, |α * x ^ 2 + β * x + γ| ≤ |x ^ 2 + K|) :
    |β ^ 2 - 4 * α * γ| ≤ |-4 * K| := by
  have hα : |α| ≤ 1 := putnam_2003_a4_monic_leading_abs_le h
  have hγ : |γ| ≤ K := by
    have := h 0
    simpa [abs_of_nonneg hK.le] using this
  have hαγ : α * γ ≤ K := by
    calc
      α * γ ≤ |α * γ| := le_abs_self _
      _ = |α| * |γ| := by rw [abs_mul]
      _ ≤ 1 * K := by
        exact mul_le_mul hα hγ (abs_nonneg _) (by norm_num)
      _ = K := by ring
  have hplus : ∀ x : ℝ, 0 ≤ (1 + α) * x ^ 2 + β * x + (K + γ) := by
    intro x
    have hp : 0 ≤ x ^ 2 + K := add_nonneg (sq_nonneg x) hK.le
    have hx := abs_le.mp (by simpa [abs_of_nonneg hp] using h x)
    have : 0 ≤ (x ^ 2 + K) + (α * x ^ 2 + β * x + γ) := by linarith [hx.1]
    convert this using 1
    ring
  have hminus : ∀ x : ℝ, 0 ≤ (1 - α) * x ^ 2 + (-β) * x + (K - γ) := by
    intro x
    have hp : 0 ≤ x ^ 2 + K := add_nonneg (sq_nonneg x) hK.le
    have hx := abs_le.mp (by simpa [abs_of_nonneg hp] using h x)
    have : 0 ≤ (x ^ 2 + K) - (α * x ^ 2 + β * x + γ) := by linarith [hx.2]
    convert this using 1
    ring
  have hdplus := putnam_2003_a4_quadratic_discrim_nonpos hplus
  have hdminus := putnam_2003_a4_quadratic_discrim_nonpos hminus
  have hupper : β ^ 2 - 4 * α * γ ≤ 4 * K := by
    nlinarith [hdplus, hdminus]
  have hlower : -4 * K ≤ β ^ 2 - 4 * α * γ := by
    have hb2 : 0 ≤ β ^ 2 := sq_nonneg β
    nlinarith
  have hright : |-4 * K| = 4 * K := by
    rw [abs_of_nonpos (by nlinarith : -4 * K ≤ 0)]
    ring
  rw [hright, abs_le]
  constructor <;> nlinarith

private lemma putnam_2003_a4_monic_abs_discrim_le_of_zero {α β γ : ℝ}
    (h : ∀ x : ℝ, |α * x ^ 2 + β * x + γ| ≤ |x ^ 2 + 0|) :
    |β ^ 2 - 4 * α * γ| ≤ |-4 * 0| := by
  have hγ0 : γ = 0 := by
    have h0 := h 0
    have hγabs : |γ| ≤ 0 := by simpa using h0
    exact abs_eq_zero.mp (le_antisymm hγabs (abs_nonneg γ))
  have hplus : ∀ x : ℝ, 0 ≤ (1 + α) * x ^ 2 + β * x + γ := by
    intro x
    have hp : 0 ≤ x ^ 2 := sq_nonneg x
    have hx := abs_le.mp (by simpa [abs_of_nonneg hp] using h x)
    have : 0 ≤ x ^ 2 + (α * x ^ 2 + β * x + γ) := by linarith [hx.1]
    convert this using 1
    ring
  have hdplus := putnam_2003_a4_quadratic_discrim_nonpos hplus
  have hβsq_le : β ^ 2 ≤ 0 := by
    simpa [hγ0] using hdplus
  have hβsq : β ^ 2 = 0 := le_antisymm hβsq_le (sq_nonneg β)
  have hβ0 : β = 0 := by
    exact sq_eq_zero_iff.mp hβsq
  simp [hβ0, hγ0]

private lemma putnam_2003_a4_monic_abs_discrim_le_of_neg {α β γ K : ℝ} (hK : K < 0)
    (h : ∀ x : ℝ, |α * x ^ 2 + β * x + γ| ≤ |x ^ 2 + K|) :
    |β ^ 2 - 4 * α * γ| ≤ |-4 * K| := by
  have hα : |α| ≤ 1 := putnam_2003_a4_monic_leading_abs_le h
  let s : ℝ := Real.sqrt (-K)
  have hs2 : s ^ 2 = -K := by
    dsimp [s]
    rw [Real.sq_sqrt]
    linarith
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 (by linarith)
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hroot_pos : α * s ^ 2 + β * s + γ = 0 := by
    have hz : |s ^ 2 + K| = 0 := by
      rw [hs2]
      simp
    have hle := h s
    rw [hz] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hroot_neg : α * (-s) ^ 2 + β * (-s) + γ = 0 := by
    have hz : |(-s) ^ 2 + K| = 0 := by
      rw [neg_sq, hs2]
      simp
    have hle := h (-s)
    rw [hz] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hβs : β * s = 0 := by
    nlinarith [hroot_pos, hroot_neg]
  have hβ0 : β = 0 := by
    exact (mul_eq_zero.mp hβs).resolve_right hs0
  have hγ : γ = α * K := by
    rw [hβ0] at hroot_pos
    have htmp : γ = -α * s ^ 2 := by nlinarith [hroot_pos]
    rw [hs2] at htmp
    nlinarith
  have hαsq : α ^ 2 ≤ 1 := by
    have hαbounds := abs_le.mp hα
    have hleft : 0 ≤ 1 + α := by linarith [hαbounds.1]
    have hright : 0 ≤ 1 - α := by linarith [hαbounds.2]
    nlinarith [mul_nonneg hright hleft]
  have hright : |-4 * K| = -4 * K := by
    rw [abs_of_pos]
    nlinarith
  rw [hβ0, hγ, hright]
  have hnonneg : 0 ≤ 0 ^ 2 - 4 * α * (α * K) := by
    nlinarith [sq_nonneg α]
  rw [abs_of_nonneg hnonneg]
  nlinarith [hαsq]

private lemma putnam_2003_a4_monic_abs_discrim_le {α β γ K : ℝ}
    (h : ∀ x : ℝ, |α * x ^ 2 + β * x + γ| ≤ |x ^ 2 + K|) :
    |β ^ 2 - 4 * α * γ| ≤ |-4 * K| := by
  rcases lt_trichotomy K 0 with hK | hK | hK
  · exact putnam_2003_a4_monic_abs_discrim_le_of_neg hK h
  · subst K
    exact putnam_2003_a4_monic_abs_discrim_le_of_zero h
  · exact putnam_2003_a4_monic_abs_discrim_le_of_pos hK h

/--
Suppose that $a,b,c,A,B,C$ are real numbers, $a \ne 0$ and $A \ne 0$, such that $|ax^2+bx+c| \leq |Ax^2+Bx+C|$ for all real numbers $x$. Show that $|b^2-4ac| \leq |B^2-4AC|$.
-/
theorem putnam_2003_a4
    (a b c A B C : ℝ)
    (aAne0 : a ≠ 0 ∧ A ≠ 0)
    (hle : ∀ x : ℝ, |a * x ^ 2 + b * x + c| ≤ |A * x ^ 2 + B * x + C|) :
    |b ^ 2 - 4 * a * c| ≤ |B ^ 2 - 4 * A * C| := by
  have hA : A ≠ 0 := aAne0.2
  let α : ℝ := a / A
  let β : ℝ := b / A - a * B / A ^ 2
  let γ : ℝ := a * B ^ 2 / (4 * A ^ 3) - b * B / (2 * A ^ 2) + c / A
  let K : ℝ := C / A - B ^ 2 / (4 * A ^ 2)
  have hnorm : ∀ y : ℝ, |α * y ^ 2 + β * y + γ| ≤ |y ^ 2 + K| := by
    intro y
    let x : ℝ := y - B / (2 * A)
    have hAabs : 0 < |A| := abs_pos.mpr hA
    have hdiv := div_le_div_of_nonneg_right (hle x) hAabs.le
    convert hdiv using 1
    · calc
        |α * y ^ 2 + β * y + γ| = |(a * x ^ 2 + b * x + c) / A| := by
          congr 1
          dsimp [α, β, γ, x]
          field_simp [hA]
          ring
        _ = |a * x ^ 2 + b * x + c| / |A| := by rw [abs_div]
    · calc
        |y ^ 2 + K| = |(A * x ^ 2 + B * x + C) / A| := by
          congr 1
          dsimp [K, x]
          field_simp [hA]
          ring
        _ = |A * x ^ 2 + B * x + C| / |A| := by rw [abs_div]
  have hmono := putnam_2003_a4_monic_abs_discrim_le hnorm
  have hscaled :
      |(b ^ 2 - 4 * a * c) / A ^ 2| ≤ |(B ^ 2 - 4 * A * C) / A ^ 2| := by
    convert hmono using 1
    · dsimp [α, β, γ]
      congr 1
      field_simp [hA]
      ring
    · dsimp [K]
      congr 1
      field_simp [hA]
      ring
  have hA2pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hscaled' :
      |b ^ 2 - 4 * a * c| / A ^ 2 ≤ |B ^ 2 - 4 * A * C| / A ^ 2 := by
    convert hscaled using 1 <;> rw [abs_div, abs_of_pos hA2pos]
  exact (div_le_div_iff_of_pos_right hA2pos).mp hscaled'
