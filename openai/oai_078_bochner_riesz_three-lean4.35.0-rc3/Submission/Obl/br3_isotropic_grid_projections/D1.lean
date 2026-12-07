import Mathlib

/-!
# The `d = 1` case of `br3_isotropic_grid_projections`

For two slopes `v₀, v₁` with `|vⱼ| ≤ 2` and `0 < D ≤ |v₁ - v₀|`, a finite set `E ⊆ ℤ²` satisfies
`|E| ≤ 102400 / D^6 * |P₀ E| * |P₁ E|`, where `Pⱼ x = ⌊x₁ - vⱼ x₀⌋`.

Two points with the same pair of intercept cells differ by `< 2/D` in `x₀` and by `< 1 + 4/D`
in `x₁`, so each fibre of `x ↦ (P₀ x, P₁ x)` has at most `(2⌊1 + 4/D⌋ + 1)^2 ≤ (20/D)^2` points.
-/

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset

/-- Packing bound: if two points of `E` with the same `Φ`-value differ by at most `m` in each
coordinate, then `|E| ≤ (2m+1)^n |Φ(E)|`. -/
theorem card_le_cube_mul_card_image {n : ℕ} {β : Type*} [DecidableEq β]
    (E : Finset (Fin n → ℤ)) (Φ : (Fin n → ℤ) → β) (m : ℕ)
    (h : ∀ x ∈ E, ∀ y ∈ E, Φ x = Φ y → ∀ k, |x k - y k| ≤ m) :
    E.card ≤ (2 * m + 1) ^ n * (E.image Φ).card := by
  apply card_le_mul_card_image
  intro b hb
  obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hb
  have hIcc : (Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
    rw [Int.card_Icc]; omega
  calc #{x ∈ E | Φ x = Φ x0} ≤ (Fintype.piFinset fun _ : Fin n => Icc (-(m : ℤ)) m).card := by
        apply card_le_card_of_injOn (fun x => x - x0)
        · intro x hx
          rw [coe_filter, Set.mem_ofPred_eq] at hx
          rw [mem_coe, Fintype.mem_piFinset]
          intro k
          have := h x hx.1 x0 hx0 hx.2 k
          rw [abs_le] at this
          rw [mem_Icc]
          exact this
        · intro x _ y _ hxy
          exact sub_left_injective hxy
    _ = (2 * m + 1) ^ n := by
        simp [Fintype.card_piFinset, hIcc]

/-- An integer whose absolute value is at most `R` is at most `⌊R⌋₊` in absolute value. -/
theorem abs_le_natFloor_of_abs_le {z : ℤ} {R : ℝ} (h : |(z : ℝ)| ≤ R) :
    |z| ≤ (⌊R⌋₊ : ℤ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h
  have h1 : ((|z| : ℤ) : ℝ) ≤ R := by rw [Int.cast_abs]; exact h
  have h2 : (|z|).toNat ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    have : ((|z|).toNat : ℝ) = ((|z| : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg z)]
    rw [this]; exact h1
  have h3 : ((|z|).toNat : ℤ) = |z| := Int.toNat_of_nonneg (abs_nonneg z)
  omega

/-- The determinant of the `2 × 2` slope matrix. -/
theorem det_two_slopes (v : Fin 2 → Fin 1 → ℝ) :
    Matrix.det (fun i j : Fin 2 => Fin.cases (1 : ℝ) (fun k => v j k) i) = v 1 0 - v 0 0 := by
  refine (Matrix.det_fin_two _).trans ?_
  simp
  rfl

/-- The `d = 1` case, with the explicit constant `102400`. -/
theorem d1_bound (v : Fin 2 → Fin 1 → ℝ) (hv : ∀ j k, |v j k| ≤ 2) (D : ℝ) (hD : 0 < D)
    (hdet : D ≤ |Matrix.det (fun i j : Fin 2 => Fin.cases (1 : ℝ) (fun k => v j k) i)|)
    (E : Finset (Fin 2 → ℤ)) :
    (E.card : ℝ) ^ 1 ≤ 102400 / D ^ 6 * ∏ j : Fin 2,
      ((E.image (fun x => fun k : Fin 1 => ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ) := by
  rw [det_two_slopes] at hdet
  rw [pow_one, Fin.prod_univ_two]
  have ha : |v 0 0| ≤ 2 := hv 0 0
  have hb : |v 1 0| ≤ 2 := hv 1 0
  have hD4 : D ≤ 4 := by
    calc D ≤ |v 1 0 - v 0 0| := hdet
      _ ≤ |v 1 0| + |v 0 0| := abs_sub _ _
      _ ≤ 4 := by linarith
  set m : ℕ := ⌊1 + 4 / D⌋₊ with hm_def
  set P0 : (Fin 2 → ℤ) → Fin 1 → ℤ := fun x k => ⌊(x k.succ : ℝ) - v 0 k * (x 0 : ℝ)⌋ with hP0
  set P1 : (Fin 2 → ℤ) → Fin 1 → ℤ := fun x k => ⌊(x k.succ : ℝ) - v 1 k * (x 0 : ℝ)⌋ with hP1
  have hfib : ∀ x ∈ E, ∀ y ∈ E, (fun x => (P0 x, P1 x)) x = (fun x => (P0 x, P1 x)) y →
      ∀ k, |x k - y k| ≤ m := by
    intro x _ y _ hxy k
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h0, h1⟩ := hxy
    have e0 := congrFun h0 0
    have e1 := congrFun h1 0
    simp only [hP0, hP1, Fin.succ_zero_eq_one] at e0 e1
    have i0 := Int.abs_sub_lt_one_of_floor_eq_floor e0
    have i1 := Int.abs_sub_lt_one_of_floor_eq_floor e1
    set u : ℝ := (x 0 : ℝ) - (y 0 : ℝ) with hu
    set w : ℝ := (x 1 : ℝ) - (y 1 : ℝ) with hw
    have i0' : |w - v 0 0 * u| < 1 := by
      have : w - v 0 0 * u = ((x 1 : ℝ) - v 0 0 * x 0) - ((y 1 : ℝ) - v 0 0 * y 0) := by
        rw [hu, hw]; ring
      rw [this]; exact i0
    have i1' : |w - v 1 0 * u| < 1 := by
      have : w - v 1 0 * u = ((x 1 : ℝ) - v 1 0 * x 0) - ((y 1 : ℝ) - v 1 0 * y 0) := by
        rw [hu, hw]; ring
      rw [this]; exact i1
    have hdu : D * |u| ≤ 2 := by
      have : |v 1 0 - v 0 0| * |u| ≤ 2 := by
        rw [← abs_mul]
        have : (v 1 0 - v 0 0) * u = (w - v 0 0 * u) - (w - v 1 0 * u) := by ring
        rw [this]
        calc |(w - v 0 0 * u) - (w - v 1 0 * u)| ≤ |w - v 0 0 * u| + |w - v 1 0 * u| :=
              abs_sub _ _
          _ ≤ 2 := by linarith
      calc D * |u| ≤ |v 1 0 - v 0 0| * |u| := mul_le_mul_of_nonneg_right hdet (abs_nonneg _)
        _ ≤ 2 := this
    have hu' : |u| ≤ 2 / D := by
      rw [le_div_iff₀ hD]; linarith
    have hw' : |w| ≤ 1 + 4 / D := by
      have : w = (w - v 0 0 * u) + v 0 0 * u := by ring
      rw [this]
      calc |(w - v 0 0 * u) + v 0 0 * u| ≤ |w - v 0 0 * u| + |v 0 0 * u| := abs_add_le _ _
        _ = |w - v 0 0 * u| + |v 0 0| * |u| := by rw [abs_mul]
        _ ≤ 1 + 2 * (2 / D) := by
            have := mul_le_mul ha hu' (abs_nonneg _) (by norm_num)
            linarith
        _ = 1 + 4 / D := by ring
    have hk : |((x k - y k : ℤ) : ℝ)| ≤ 1 + 4 / D := by
      push_cast
      fin_cases k
      · show |u| ≤ 1 + 4 / D
        have : 2 / D ≤ 4 / D := div_le_div_of_nonneg_right (by norm_num) hD.le
        linarith
      · exact hw'
    exact abs_le_natFloor_of_abs_le hk
  have hcard := card_le_cube_mul_card_image E (fun x => (P0 x, P1 x)) m hfib
  have hprod : (E.image (fun x => (P0 x, P1 x))).card ≤ (E.image P0).card * (E.image P1).card := by
    rw [← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have hm : (m : ℝ) ≤ 1 + 4 / D := Nat.floor_le (by positivity)
  have hmD : (2 * m + 1 : ℝ) ≤ 20 / D := by
    rw [le_div_iff₀ hD]
    have : (m : ℝ) * D ≤ D + 4 := by
      calc (m : ℝ) * D ≤ (1 + 4 / D) * D := mul_le_mul_of_nonneg_right hm hD.le
        _ = D + 4 := by field_simp
    nlinarith
  have hC : (2 * m + 1 : ℝ) ^ 2 ≤ 102400 / D ^ 6 := by
    have h20 : (2 * m + 1 : ℝ) ^ 2 ≤ (20 / D) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hmD
    have h400 : (20 / D) ^ 2 ≤ 102400 / D ^ 6 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : D ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ hD.le hD4 4
      nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.2 h4)]
    linarith
  have hcardR : (E.card : ℝ) ≤ (2 * m + 1 : ℝ) ^ 2 *
      (((E.image P0).card : ℝ) * ((E.image P1).card : ℝ)) := by
    have := Nat.le_trans hcard (Nat.mul_le_mul_left _ hprod)
    exact_mod_cast this
  calc (E.card : ℝ) ≤ (2 * m + 1 : ℝ) ^ 2 * (((E.image P0).card : ℝ) * ((E.image P1).card : ℝ)) :=
        hcardR
    _ ≤ 102400 / D ^ 6 * (((E.image P0).card : ℝ) * ((E.image P1).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)

end Submission.Obl.br3_isotropic_grid_projections
