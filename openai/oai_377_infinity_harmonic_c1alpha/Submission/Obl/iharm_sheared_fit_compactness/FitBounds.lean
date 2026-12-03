import Mathlib

/-!
# Estimates from eventual sheared fits

For a sequence `v i : E × ℝ → ℝ` with the eventual sheared fits of
`Submission.iharm_sheared_fit_compactness`, the values at every fixed point are eventually
bounded (a chain of short steps from the origin, where `v i` vanishes), and the family is
eventually equicontinuous at every point (one fit at the point itself, at a small radius).
-/

namespace Submission.Obl.iharm_sheared_fit_compactness

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sheared-fit hypothesis of `Submission.iharm_sheared_fit_compactness`, verbatim. -/
def ShearedFits (v : ℕ → E × ℝ → ℝ) : Prop :=
  ∀ (K S : ℝ), 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ (x : E) (t : ℝ),
    ‖x‖ ≤ K → |t| ≤ K → ∃ (p : E) (q : ℝ), ‖p‖ + |q| ≤ B ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ S →
      ‖h - ℓ • p‖ ≤ S → |v i (x + h, t + ℓ) - v i (x, t) - inner ℝ p h - q * ℓ| ≤ 128 * S

/-- One sheared fit with bounded coefficients bounds the increment over a small straight box. -/
lemma abs_sub_le_of_sheared_fit {f : E × ℝ → ℝ} {x : E} {t S B : ℝ} {p : E} {q : ℝ}
    (hpq : ‖p‖ + |q| ≤ B)
    (hf : ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ S → ‖h - ℓ • p‖ ≤ S →
      |f (x + h, t + ℓ) - f (x, t) - inner ℝ p h - q * ℓ| ≤ 128 * S)
    {h : E} {ℓ δ : ℝ} (hh : ‖h‖ ≤ δ) (hℓ : |ℓ| ≤ δ) (hδ : δ * (1 + B) ≤ S) :
    |f (x + h, t + ℓ) - f (x, t)| ≤ 128 * S + 2 * B * δ := by
  have hB : 0 ≤ B := (add_nonneg (norm_nonneg p) (abs_nonneg q)).trans hpq
  have hpB : ‖p‖ ≤ B := by linarith [abs_nonneg q]
  have hqB : |q| ≤ B := by linarith [norm_nonneg p]
  have hδ0 : 0 ≤ δ := (abs_nonneg ℓ).trans hℓ
  have hℓS : |ℓ| ≤ S := by nlinarith
  have hhS : ‖h - ℓ • p‖ ≤ S := by
    calc
      ‖h - ℓ • p‖ ≤ ‖h‖ + ‖ℓ • p‖ := norm_sub_le _ _
      _ = ‖h‖ + |ℓ| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ δ + δ * B := add_le_add hh (mul_le_mul hℓ hpB (norm_nonneg p) hδ0)
      _ = δ * (1 + B) := by ring
      _ ≤ S := hδ
  have hfit := hf h ℓ hℓS hhS
  have hin : |inner ℝ p h| ≤ B * δ :=
    (abs_real_inner_le_norm p h).trans (mul_le_mul hpB hh (norm_nonneg h) hB)
  have hql : |q * ℓ| ≤ B * δ := by
    rw [abs_mul]
    exact mul_le_mul hqB hℓ (abs_nonneg ℓ) hB
  calc
    |f (x + h, t + ℓ) - f (x, t)| =
        |(f (x + h, t + ℓ) - f (x, t) - inner ℝ p h - q * ℓ) + inner ℝ p h + q * ℓ| := by
      congr 1
      ring
    _ ≤ |f (x + h, t + ℓ) - f (x, t) - inner ℝ p h - q * ℓ| + |inner ℝ p h| + |q * ℓ| :=
      abs_add_three _ _ _
    _ ≤ 128 * S + B * δ + B * δ := add_le_add (add_le_add hfit hin) hql
    _ = 128 * S + 2 * B * δ := by ring

/-- Unit-radius fits at every center of a box, with bounded coefficients, bound a function
vanishing at the origin on that box: a chain of `N` equal steps from the origin. -/
lemma abs_le_of_unit_fits {f : E × ℝ → ℝ} {K B : ℝ} (hK : 1 ≤ K) (hB : 0 < B)
    (hf0 : f (0, 0) = 0)
    (hfit : ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → ∃ (p : E) (q : ℝ), ‖p‖ + |q| ≤ B ∧
      ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h - ℓ • p‖ ≤ 1 →
        |f (x + h, t + ℓ) - f (x, t) - inner ℝ p h - q * ℓ| ≤ 128 * 1)
    (N : ℕ) (hN : K * (1 + B) ≤ N) {x : E} {t : ℝ} (hx : ‖x‖ ≤ K) (ht : |t| ≤ K) :
    |f (x, t)| ≤ 128 * N + 2 * B * K := by
  have hK0 : 0 < K := by linarith
  have hNpos : (0 : ℝ) < N := by
    have : 0 < K * (1 + B) := by positivity
    linarith
  let δ : ℝ := K / N
  have hδN : δ * N = K := by
    dsimp [δ]
    field_simp
  have hδ1 : δ * (1 + B) ≤ 1 := by
    have h1 : δ * (1 + B) * N ≤ 1 * N := by
      calc
        δ * (1 + B) * N = K * (1 + B) := by rw [← hδN]; ring
        _ ≤ N := hN
        _ = 1 * N := by ring
    exact le_of_mul_le_mul_right h1 hNpos
  have hhx : ‖(N : ℝ)⁻¹ • x‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    dsimp [δ]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hNpos.le)
  have hht : |t / N| ≤ δ := by
    rw [abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right ht hNpos.le
  have key : ∀ j : ℕ, j ≤ N →
      |f (((j : ℝ) / N) • x, ((j : ℝ) / N) * t)| ≤ j * (128 * 1 + 2 * B * δ) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hf0]
    | succ j ih =>
      intro hj
      have hjN : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_succ_le hj
      have ih' := ih (Nat.le_of_succ_le hj)
      have hr : 0 ≤ (j : ℝ) / N := by positivity
      have hr1 : (j : ℝ) / N ≤ 1 := div_le_one_of_le₀ hjN hNpos.le
      have hcx : ‖((j : ℝ) / N) • x‖ ≤ K := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
        calc
          (j : ℝ) / N * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg x)
          _ ≤ K := by linarith
      have hct : |((j : ℝ) / N) * t| ≤ K := by
        rw [abs_mul, abs_of_nonneg hr]
        calc
          (j : ℝ) / N * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg t)
          _ ≤ K := by linarith
      obtain ⟨p, q, hpq, hfp⟩ := hfit _ _ hcx hct
      have hstep := abs_sub_le_of_sheared_fit hpq hfp hhx hht hδ1
      have hx' : ((j : ℝ) / N) • x + (N : ℝ)⁻¹ • x = (((j + 1 : ℕ) : ℝ) / N) • x := by
        rw [← add_smul]
        congr 1
        push_cast
        ring
      have ht' : ((j : ℝ) / N) * t + t / N = (((j + 1 : ℕ) : ℝ) / N) * t := by
        push_cast
        ring
      rw [hx', ht'] at hstep
      have htri := abs_sub_abs_le_abs_sub (f ((((j + 1 : ℕ) : ℝ) / N) • x,
        (((j + 1 : ℕ) : ℝ) / N) * t)) (f (((j : ℝ) / N) • x, ((j : ℝ) / N) * t))
      calc
        |f ((((j + 1 : ℕ) : ℝ) / N) • x, (((j + 1 : ℕ) : ℝ) / N) * t)| ≤
            j * (128 * 1 + 2 * B * δ) + (128 * 1 + 2 * B * δ) := by linarith
        _ = ((j + 1 : ℕ) : ℝ) * (128 * 1 + 2 * B * δ) := by push_cast; ring
  have hfin := key N le_rfl
  rw [div_self hNpos.ne', one_smul, one_mul] at hfin
  calc
    |f (x, t)| ≤ N * (128 * 1 + 2 * B * δ) := hfin
    _ = 128 * N + 2 * B * (δ * N) := by ring
    _ = 128 * N + 2 * B * K := by rw [hδN]

/-- Sheared fits and the normalization at the origin bound the values at every fixed point,
eventually in the index. -/
theorem eventually_abs_le_of_fits (v : ℕ → E × ℝ → ℝ) (h0 : ∀ i, v i (0, 0) = 0)
    (hfit : ShearedFits v) (z : E × ℝ) : ∃ M : ℝ, ∀ᶠ i in atTop, |v i z| ≤ M := by
  obtain ⟨x, t⟩ := z
  let K : ℝ := max 1 (max ‖x‖ |t|)
  have hK : 1 ≤ K := le_max_left _ _
  have hx : ‖x‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ht : |t| ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B, hB, hev⟩ := hfit K 1 hK one_pos
  obtain ⟨N, hN⟩ := exists_nat_ge (K * (1 + B))
  refine ⟨128 * N + 2 * B * K, ?_⟩
  filter_upwards [hev] with i hi
  exact abs_le_of_unit_fits hK hB (h0 i) hi N hN hx ht

/-- Sheared fits make the family equicontinuous at every point, eventually in the index. -/
theorem eventually_dist_lt_of_fits (v : ℕ → E × ℝ → ℝ) (hfit : ShearedFits v) (z : E × ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in atTop, ∀ y : E × ℝ, dist y z < δ → dist (v i y) (v i z) < ε := by
  obtain ⟨x, t⟩ := z
  let K : ℝ := max 1 (max ‖x‖ |t|)
  have hK : 1 ≤ K := le_max_left _ _
  have hx : ‖x‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ht : |t| ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let S : ℝ := ε / 256
  have hS : 0 < S := by positivity
  obtain ⟨B, hB, hev⟩ := hfit K S hK hS
  let δ : ℝ := S / (1 + B)
  have hδ : 0 < δ := by positivity
  have hδS : δ * (1 + B) = S := by
    dsimp [δ]
    field_simp
  have hBδ : B * δ ≤ S := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with i hi
  intro y hy
  obtain ⟨p, q, hpq, hfp⟩ := hi x t hx ht
  have hy1 : ‖y.1 - x‖ ≤ δ := by
    have h1 : dist y.1 x ≤ dist y (x, t) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [← dist_eq_norm]
    linarith
  have hy2 : |y.2 - t| ≤ δ := by
    have h2 : dist y.2 t ≤ dist y (x, t) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    rw [← Real.dist_eq]
    linarith
  have hstep := abs_sub_le_of_sheared_fit hpq hfp hy1 hy2 hδS.le
  rw [add_sub_cancel, add_sub_cancel] at hstep
  rw [Real.dist_eq]
  calc
    |v i y - v i (x, t)| = |v i (y.1, y.2) - v i (x, t)| := rfl
    _ ≤ 128 * S + 2 * B * δ := hstep
    _ ≤ 128 * S + 2 * S := by linarith
    _ < ε := by dsimp [S]; linarith

end Submission.Obl.iharm_sheared_fit_compactness
