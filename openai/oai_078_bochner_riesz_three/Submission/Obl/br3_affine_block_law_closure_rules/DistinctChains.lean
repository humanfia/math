import Submission.Obl.br3_affine_block_law_closure_rules.BlockWindows
import Submission.Lib.BR3RateClosure

-- Relocated by session x0840 for o211 from this tree's o134 repository, branch x0484
-- (commit 2f33578e), file Submission/Obl/br3_selected_critical_information_profile/DistinctChains.lean, written there by
-- session x0484 (its own provenance note follows). Only the namespace and imports changed.

/-!
# The four distinct-clock projection tests

Written by session x0484 for o134, from the supplied paper (Section 7, the
first projection tests, distinct clocks) and Mathlib.

From a block law (`BlockLaw`), fix one positive label `θ₀` and sample a second
label independently given the point.  The four tests of the paper are
* `x → y`: points `(X, Y_θ₀)`, slopes `c θ₀ - c θ`, projection `Y_θ`;
* `x → w`: points `(X, W_θ₀)`, slopes `r θ₀ - r θ`, projection `W_θ`;
* `w → z`: on a typical `(X, Y_θ₀)` bin slice, points `(W_θ₀, Z_θ₀)`, slopes
  `c θ₀ - c θ`, projection `Z_θ - (r θ - r θ₀) Y_θ`;
* `y → z`: on a typical `(X, W_θ₀)` bin slice, points `(Y_θ₀, Z_θ₀)`, slopes
  `r θ₀ - r θ`, projection `Z_θ - (c θ - c θ₀) W_θ₀ - (c θ - c θ₀)(r θ - r θ₀) X`.

`separateRates_of_blockLaws`: block laws at arbitrarily small precision with
vanishing losses give `SeparateRates s x y w z` of the accepted
`BR3RateClosure`, through the frozen projection hypothesis.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3RateModel Submission.Lib.BR3RateClosure

/-- A window enlarged by the precision costs at most a factor two per
coordinate of dimension at most one. -/
theorem add_rpow_le_two_mul {ρ ℓ a : ℝ} (hρ : 0 < ρ) (hℓ : ρ ≤ ℓ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (ℓ + ρ) ^ a ≤ 2 * ℓ ^ a := by
  have hℓ0 : 0 ≤ ℓ := hρ.le.trans hℓ
  calc (ℓ + ρ) ^ a ≤ (2 * ℓ) ^ a :=
        Real.rpow_le_rpow (by linarith) (by linarith) ha
    _ = 2 ^ a * ℓ ^ a := Real.mul_rpow (by norm_num) hℓ0
    _ ≤ 2 * ℓ ^ a := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hℓ0 a)
        calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
          _ = 2 := Real.rpow_one 2

namespace BlockLaw

variable {ρ κ : ℝ} {rate : Fin 4 → ℝ} {s σ : ℝ} (B : BlockLaw ρ κ rate s σ)

/-- A projection test from a block law: a point law in one positive label
column, two point coordinates, one slope per label, and projections within `ρ`
of a translated sheared coordinate. -/
theorem nonempty_chainTest (hρ : 0 < ρ) (hρ1 : ρ < 1) {κ' d sl tr : ℝ} (hκ : κ ≤ κ')
    (θ₀ : Fin B.nl) (ν : Fin B.np → ℝ) (hν : ∀ P, 0 ≤ ν P) (hν1 : ∑ P, ν P = 1)
    (hνs : ∀ P, 0 < ν P → 0 < B.π P θ₀)
    (u v : Fin B.np → ℝ) (huv : ∀ P, |u P| ≤ 1 ∧ |v P| ≤ 1)
    (a : Fin B.nl → ℝ) (ha : ∀ θ, |a θ| ≤ 1)
    (hpf : ∀ z₀ z₁ ℓ : ℝ, ρ ≤ ℓ → ℓ ≤ 1 →
      ∑ P ∈ univ.filter (fun P => |u P - z₀| ≤ ℓ ∧ |v P - z₁| ≤ ℓ), ν P ≤ ρ ^ (-κ') * ℓ ^ d)
    (hlf : ∀ t ℓ : ℝ, ρ ≤ ℓ → ℓ ≤ 1 →
      ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ ℓ), labelMarginal B.π θ ≤ ρ ^ (-κ') * ℓ ^ sl)
    (jt : Fin 4) (T : Fin B.nl → ℝ)
    (hproj : ∀ P θ, 0 < ν P → 0 < B.π P θ →
      |v P - a θ * u P - (B.Q P θ jt - T θ)| ≤ ρ)
    (hM : 6 * ρ ^ (-rate jt - κ) ≤ ρ ^ (-tr - κ')) :
    Nonempty (ChainTest ρ κ' d sl tr) := by
  classical
  have hNnn : 0 ≤ ρ ^ (-rate jt - κ) := Real.rpow_nonneg hρ.le _
  let N : ℕ := ⌊ρ ^ (-rate jt - κ)⌋₊
  refine ⟨{
    np := B.np, nl := B.nl, π := B.π, nonneg := B.nonneg, total := B.total,
    K := B.K, K_pos := B.K_pos,
    K_le := B.K_le.trans (rpow_neg_le_rpow_neg hρ hρ1 hκ),
    pair := B.pair, ν := ν, ν_nonneg := hν, ν_total := hν1,
    ν_supp := fun P hP => B.pointMarginal_pos_of (hνs P hP),
    x := u, y := v, xy_le := huv, a := a, a_le := ha,
    point_frostman := hpf, label_frostman := hlf,
    M := 6 * N,
    M_le := ?_, cover := ?_ }⟩
  · calc ((6 * N : ℕ) : ℝ) = 6 * (N : ℝ) := by push_cast; ring
      _ ≤ 6 * ρ ^ (-rate jt - κ) := by
          have := Nat.floor_le hNnn
          linarith
      _ ≤ _ := hM
  · intro θ
    by_cases hθ : 0 < B.lam θ
    · let Ks : Finset ℤ := (univ.filter (fun P => 0 < B.π P θ)).image
        (fun P => bin ρ (shear (B.X P) (B.Y P) (B.W P) (B.Z P) (B.c θ) (B.r θ) jt))
      have hKs : Ks.card ≤ N := Nat.le_floor (B.support θ hθ jt)
      obtain ⟨S, hS, hcov⟩ := cover_of_bins hρ 2 Ks (T θ)
        {y | ∃ P, 0 < ν P ∧ 0 < B.π P θ ∧ y = v P - a θ * u P}
        (by
          rintro y ⟨P, hP, hPθ, rfl⟩
          refine ⟨bin ρ (B.Q P θ jt), mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ P, hPθ⟩), ?_⟩
          have h1 := hproj P θ hP hPθ
          have h2 := abs_sub_bin_le hρ (B.Q P θ jt)
          have : v P - a θ * u P - (↑(bin ρ (B.Q P θ jt)) * ρ - T θ) =
              (v P - a θ * u P - (B.Q P θ jt - T θ)) +
                (B.Q P θ jt - ↑(bin ρ (B.Q P θ jt)) * ρ) := by ring
          rw [this]
          calc _ ≤ |v P - a θ * u P - (B.Q P θ jt - T θ)| +
                |B.Q P θ jt - ↑(bin ρ (B.Q P θ jt)) * ρ| := abs_add_le _ _
            _ ≤ ρ + ρ := add_le_add h1 h2
            _ = ((2 : ℕ) : ℝ) * ρ := by push_cast; ring)
      refine ⟨S, ?_, fun P hP hPθ => hcov _ ⟨P, hP, hPθ, rfl⟩⟩
      calc S.card ≤ (2 * 2 + 2) * Ks.card := hS
        _ ≤ 6 * N := by
            have := Nat.mul_le_mul_left 6 hKs
            simpa using this
    · refine ⟨∅, Nat.zero_le _, fun P _ hPθ => ?_⟩
      exact absurd (B.lam_pos_of hPθ) hθ

/-- A positive label exists. -/
theorem exists_lam_pos : ∃ θ, 0 < B.lam θ := by
  by_contra h
  push Not at h
  have h1 : ∑ θ, B.lam θ ≤ 0 := sum_nonpos fun θ _ => h θ
  have h2 : ∑ θ, B.lam θ = 1 := sum_labelMarginal B.total
  linarith

/-- The label slopes `c θ₀ - c θ` inherit the parameter caps of `c`. -/
theorem slope_c_frostman (θ₀ : Fin B.nl) {κ'} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : κ ≤ κ')
    (t ℓ : ℝ) (hℓ : ρ ≤ ℓ) :
    ∑ θ ∈ univ.filter (fun θ => |(B.c θ₀ - B.c θ) - t| ≤ ℓ), labelMarginal B.π θ ≤
      ρ ^ (-κ') * ℓ ^ s := by
  have h := B.c_caps (B.c θ₀ - t) ℓ hℓ
  have hfilt : univ.filter (fun θ => |(B.c θ₀ - B.c θ) - t| ≤ ℓ) =
      univ.filter (fun θ => |B.c θ - (B.c θ₀ - t)| ≤ ℓ) := by
    ext θ
    simp only [mem_filter, mem_univ, true_and]
    rw [show B.c θ - (B.c θ₀ - t) = -((B.c θ₀ - B.c θ) - t) by ring, abs_neg]
  rw [hfilt]
  refine h.trans (mul_le_mul_of_nonneg_right (rpow_neg_le_rpow_neg hρ hρ1 hκ)
    (Real.rpow_nonneg (hρ.le.trans hℓ) _))

/-- The label slopes `r θ₀ - r θ` inherit the parameter caps of `r`. -/
theorem slope_r_frostman (θ₀ : Fin B.nl) {κ'} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : κ ≤ κ')
    (t ℓ : ℝ) (hℓ : ρ ≤ ℓ) :
    ∑ θ ∈ univ.filter (fun θ => |(B.r θ₀ - B.r θ) - t| ≤ ℓ), labelMarginal B.π θ ≤
      ρ ^ (-κ') * ℓ ^ σ := by
  have h := B.r_caps (B.r θ₀ - t) ℓ hℓ
  have hfilt : univ.filter (fun θ => |(B.r θ₀ - B.r θ) - t| ≤ ℓ) =
      univ.filter (fun θ => |B.r θ - (B.r θ₀ - t)| ≤ ℓ) := by
    ext θ
    simp only [mem_filter, mem_univ, true_and]
    rw [show B.r θ - (B.r θ₀ - t) = -((B.r θ₀ - B.r θ) - t) by ring, abs_neg]
  rw [hfilt]
  refine h.trans (mul_le_mul_of_nonneg_right (rpow_neg_le_rpow_neg hρ hρ1 hκ)
    (Real.rpow_nonneg (hρ.le.trans hℓ) _))

theorem abs_c_sub_le (θ θ₀ : Fin B.nl) : |B.c θ₀ - B.c θ| ≤ 1 / 2 := by
  have h1 := (B.label_le θ).1
  have h2 := (B.label_le θ₀).1
  calc |B.c θ₀ - B.c θ| ≤ |B.c θ₀| + |B.c θ| := abs_sub _ _
    _ ≤ 1 / 2 := by linarith

theorem abs_r_sub_le (θ θ₀ : Fin B.nl) : |B.r θ₀ - B.r θ| ≤ 1 / 2 := by
  have h1 := (B.label_le θ).2
  have h2 := (B.label_le θ₀).2
  calc |B.r θ₀ - B.r θ| ≤ |B.r θ₀| + |B.r θ| := abs_sub _ _
    _ ≤ 1 / 2 := by linarith

end BlockLaw

/-! ### Power bookkeeping -/

theorem rpow_neg_three_mul_ge {ρ κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ) :
    ρ ^ (-κ) ≤ ρ ^ (-(3 * κ)) :=
  rpow_neg_le_rpow_neg hρ hρ1 (by linarith)

theorem rpow_neg_mul_three {ρ κ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-κ) = ρ ^ (-(3 * κ)) := by
  rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; ring_nf

theorem cells_le_of_const {ρ κ κ' a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 ≤ κ)
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ')) :
    6 * ρ ^ (-a - κ) ≤ ρ ^ (-a - κ') := by
  rw [sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_add hρ]
  have h1 := rpow_neg_three_mul_ge hρ hρ1 hκ
  have h2 : 0 ≤ ρ ^ (-a) := Real.rpow_nonneg hρ.le _
  have h3 : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  nlinarith

/-- The window bound in final form: `C K ρ^(-2κ) (ℓ+ρ)^a (ℓ+ρ)^b ≤ ρ^(-κ') ℓ^(a+b)`
when `C ≤ 2`. -/
theorem window_final {ρ κ κ' K C ℓ a b : ℝ} (hρ : 0 < ρ) (_hρ1 : ρ < 1) (_hκ : 0 ≤ κ)
    (_hK : 0 < K) (hKle : K ≤ ρ ^ (-κ)) (hC : 0 ≤ C) (hC2 : C ≤ 2) (hℓ : ρ ≤ ℓ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ')) :
    C * (K * (ρ ^ (-κ) * (ℓ + ρ) ^ a) * (ρ ^ (-κ) * (ℓ + ρ) ^ b)) ≤ ρ ^ (-κ') * ℓ ^ (a + b) := by
  have hℓ0 : 0 < ℓ := hρ.trans_le hℓ
  have hA := add_rpow_le_two_mul hρ hℓ ha ha1
  have hB := add_rpow_le_two_mul hρ hℓ hb hb1
  have hAn : 0 ≤ (ℓ + ρ) ^ a := Real.rpow_nonneg (by linarith) _
  have hBn : 0 ≤ (ℓ + ρ) ^ b := Real.rpow_nonneg (by linarith) _
  have hk : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  have hla : 0 ≤ ℓ ^ a := Real.rpow_nonneg hℓ0.le _
  have hlb : 0 ≤ ℓ ^ b := Real.rpow_nonneg hℓ0.le _
  rw [Real.rpow_add hℓ0, ← rpow_neg_mul_three hρ] at *
  have h3 : C * (K * (ρ ^ (-κ) * (ℓ + ρ) ^ a) * (ρ ^ (-κ) * (ℓ + ρ) ^ b)) ≤
      2 * (ρ ^ (-κ) * (ρ ^ (-κ) * (2 * ℓ ^ a)) * (ρ ^ (-κ) * (2 * ℓ ^ b))) := by
    have e1 : K * (ρ ^ (-κ) * (ℓ + ρ) ^ a) ≤ ρ ^ (-κ) * (ρ ^ (-κ) * (2 * ℓ ^ a)) :=
      mul_le_mul hKle (mul_le_mul_of_nonneg_left hA hk) (by positivity) hk
    have e2 : ρ ^ (-κ) * (ℓ + ρ) ^ b ≤ ρ ^ (-κ) * (2 * ℓ ^ b) :=
      mul_le_mul_of_nonneg_left hB hk
    have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
    calc _ ≤ C * (ρ ^ (-κ) * (ρ ^ (-κ) * (2 * ℓ ^ a)) * (ρ ^ (-κ) * (2 * ℓ ^ b))) :=
          mul_le_mul_of_nonneg_left e3 hC
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (by positivity)
  calc _ ≤ 2 * (ρ ^ (-κ) * (ρ ^ (-κ) * (2 * ℓ ^ a)) * (ρ ^ (-κ) * (2 * ℓ ^ b))) := h3
    _ = 8 * (ρ ^ (-κ) * ρ ^ (-κ) * ρ ^ (-κ)) * (ℓ ^ a * ℓ ^ b) := by ring
    _ ≤ ρ ^ (-κ') * (ℓ ^ a * ℓ ^ b) := by
        rw [mul_comm 8]
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hla hlb)

namespace BlockLaw

variable {ρ κ : ℝ} {rate : Fin 4 → ℝ} {s σ : ℝ} (B : BlockLaw ρ κ rate s σ)

theorem bins_eq (θ : Fin B.nl) (P : Fin B.np) (j : Fin 4) :
    B.bins θ P j = bin ρ (B.Q P θ j) := rfl

theorem abs_Q_sub_bins_le (hρ : 0 < ρ) (θ : Fin B.nl) (P : Fin B.np) (j : Fin 4) :
    |B.Q P θ j - (B.bins θ P j : ℝ) * ρ| ≤ ρ := abs_sub_bin_le hρ _

/-- The column law of a positive label. -/
theorem column_law (θ₀ : Fin B.nl) (hθ₀ : 0 < B.lam θ₀) :
    (∀ P, 0 ≤ B.π P θ₀ / B.lam θ₀) ∧ (∑ P, B.π P θ₀ / B.lam θ₀ = 1) ∧
      (∀ P, 0 < B.π P θ₀ / B.lam θ₀ → 0 < B.π P θ₀) := by
  refine ⟨fun P => div_nonneg (B.nonneg P θ₀) hθ₀.le, ?_, fun P hP => ?_⟩
  · rw [← sum_div]; exact div_self hθ₀.ne'
  · by_contra h
    have : B.π P θ₀ = 0 := le_antisymm (not_lt.mp h) (B.nonneg P θ₀)
    rw [this, zero_div] at hP; exact lt_irrefl _ hP

include B in
/-- The `x → y` test. -/
theorem chainTest_xy (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) {κ' : ℝ} (hκ : κ ≤ κ')
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ'))
    (h0 : 0 ≤ rate 0 ∧ rate 0 ≤ 1) (h1 : 0 ≤ rate 1 ∧ rate 1 ≤ 1) :
    Nonempty (ChainTest ρ κ' (rate 0 + rate 1) s (rate 1)) := by
  obtain ⟨θ₀, hθ₀⟩ := B.exists_lam_pos
  obtain ⟨hν, hν1, hνs⟩ := B.column_law θ₀ hθ₀
  refine B.nonempty_chainTest hρ hρ1 hκ θ₀ (fun P => B.π P θ₀ / B.lam θ₀) hν hν1 hνs
    (fun P => B.Q P θ₀ 0) (fun P => B.Q P θ₀ 1)
    (fun P => ⟨B.abs_Q_le P θ₀ 0, B.abs_Q_le P θ₀ 1⟩)
    (fun θ => B.c θ₀ - B.c θ) (fun θ => (B.abs_c_sub_le θ θ₀).trans (by norm_num))
    ?_ (fun t ℓ hℓ _ => B.slope_c_frostman θ₀ hρ hρ1 hκ t ℓ hℓ) 1 (fun _ => 0) ?_
    (cells_le_of_const hρ hρ1 hκ0 hconst)
  · intro z₀ z₁ ℓ hℓ _
    have hw := B.mass_window01 hρ θ₀ hθ₀ z₀ z₁ ℓ (hρ.le.trans hℓ)
    have hl3 : 0 < B.lam θ₀ ^ 3 := pow_pos hθ₀ 3
    rw [← sum_div, div_le_iff₀ hθ₀]
    have hw' : (∑ P ∈ univ.filter (fun P => |B.Q P θ₀ 0 - z₀| ≤ ℓ ∧ |B.Q P θ₀ 1 - z₁| ≤ ℓ),
        B.π P θ₀) ≤ 1 * (B.K * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 0) * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 1))
          * B.lam θ₀ := by
      have e : B.K * ((ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ₀) *
          (ρ ^ (-κ) * (ℓ + ρ) ^ rate 1 * B.lam θ₀) * B.lam θ₀ * B.lam θ₀) =
          (1 * (B.K * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 0) * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 1))
            * B.lam θ₀) * B.lam θ₀ ^ 3 := by ring
      rw [e] at hw
      exact le_of_mul_le_mul_right hw hl3
    refine hw'.trans (mul_le_mul_of_nonneg_right ?_ hθ₀.le)
    exact window_final hρ hρ1 hκ0 B.K_pos B.K_le zero_le_one one_le_two hℓ h0.1 h0.2 h1.1 h1.2
      hconst
  · intro P θ _ _
    simp only [BlockLaw.Q, shear, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    have : B.Y P + B.c θ₀ * B.X P - (B.c θ₀ - B.c θ) * B.X P - (B.Y P + B.c θ * B.X P) = 0 := by
      ring
    rw [this, abs_zero]; exact hρ.le

include B in
/-- The `x → w` test. -/
theorem chainTest_xw (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) {κ' : ℝ} (hκ : κ ≤ κ')
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ'))
    (h0 : 0 ≤ rate 0 ∧ rate 0 ≤ 1) (h2 : 0 ≤ rate 2 ∧ rate 2 ≤ 1) :
    Nonempty (ChainTest ρ κ' (rate 0 + rate 2) σ (rate 2)) := by
  obtain ⟨θ₀, hθ₀⟩ := B.exists_lam_pos
  obtain ⟨hν, hν1, hνs⟩ := B.column_law θ₀ hθ₀
  refine B.nonempty_chainTest hρ hρ1 hκ θ₀ (fun P => B.π P θ₀ / B.lam θ₀) hν hν1 hνs
    (fun P => B.Q P θ₀ 0) (fun P => B.Q P θ₀ 2)
    (fun P => ⟨B.abs_Q_le P θ₀ 0, B.abs_Q_le P θ₀ 2⟩)
    (fun θ => B.r θ₀ - B.r θ) (fun θ => (B.abs_r_sub_le θ θ₀).trans (by norm_num))
    ?_ (fun t ℓ hℓ _ => B.slope_r_frostman θ₀ hρ hρ1 hκ t ℓ hℓ) 2 (fun _ => 0) ?_
    (cells_le_of_const hρ hρ1 hκ0 hconst)
  · intro z₀ z₁ ℓ hℓ _
    have hw := B.mass_window02 hρ θ₀ hθ₀ z₀ z₁ ℓ (hρ.le.trans hℓ)
    have hl3 : 0 < B.lam θ₀ ^ 3 := pow_pos hθ₀ 3
    rw [← sum_div, div_le_iff₀ hθ₀]
    have hw' : (∑ P ∈ univ.filter (fun P => |B.Q P θ₀ 0 - z₀| ≤ ℓ ∧ |B.Q P θ₀ 2 - z₁| ≤ ℓ),
        B.π P θ₀) ≤ 1 * (B.K * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 0) * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 2))
          * B.lam θ₀ := by
      have e : B.K * ((ρ ^ (-κ) * (ℓ + ρ) ^ rate 0 * B.lam θ₀) * B.lam θ₀ *
          (ρ ^ (-κ) * (ℓ + ρ) ^ rate 2 * B.lam θ₀) * B.lam θ₀) =
          (1 * (B.K * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 0) * (ρ ^ (-κ) * (ℓ + ρ) ^ rate 2))
            * B.lam θ₀) * B.lam θ₀ ^ 3 := by ring
      rw [e] at hw
      exact le_of_mul_le_mul_right hw hl3
    refine hw'.trans (mul_le_mul_of_nonneg_right ?_ hθ₀.le)
    exact window_final hρ hρ1 hκ0 B.K_pos B.K_le zero_le_one one_le_two hℓ h0.1 h0.2 h2.1 h2.2
      hconst
  · intro P θ _ _
    simp only [BlockLaw.Q, shear, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_zero]
    have : B.W P + B.r θ₀ * B.X P - (B.r θ₀ - B.r θ) * B.X P - (B.W P + B.r θ * B.X P) = 0 := by
      ring
    rw [this, abs_zero]; exact hρ.le


/-- The normalized law of a fixed pair of bins in one label column. -/
theorem slice_law (θ₀ : Fin B.nl) (i j : Fin 4) (k : ℤ × ℤ) (hk : 0 < B.cm2 θ₀ i j k) :
    let ν : Fin B.np → ℝ := fun P =>
      if (B.bins θ₀ P i, B.bins θ₀ P j) = k then B.π P θ₀ / B.cm2 θ₀ i j k else 0
    (∀ P, 0 ≤ ν P) ∧ (∑ P, ν P = 1) ∧
      (∀ P, 0 < ν P → 0 < B.π P θ₀ ∧ B.bins θ₀ P i = k.1 ∧ B.bins θ₀ P j = k.2) := by
  intro ν
  refine ⟨fun P => ?_, ?_, fun P hP => ?_⟩
  · simp only [ν]; split_ifs
    · exact div_nonneg (B.nonneg P θ₀) hk.le
    · exact le_refl 0
  · simp only [ν]
    rw [← sum_filter, ← sum_div]
    exact div_self hk.ne'
  · simp only [ν] at hP
    split_ifs at hP with h
    · refine ⟨?_, by rw [← h], by rw [← h]⟩
      by_contra hc
      have : B.π P θ₀ = 0 := le_antisymm (not_lt.mp hc) (B.nonneg P θ₀)
      rw [this, zero_div] at hP; exact lt_irrefl _ hP
    · exact absurd hP (lt_irrefl 0)

/-- Rewriting a window sum of the slice law. -/
theorem slice_window_sum (θ₀ : Fin B.nl) (i j : Fin 4) (k : ℤ × ℤ) (p q : Fin 4)
    (z₀ z₁ ℓ : ℝ) :
    ∑ P ∈ univ.filter (fun P => |B.Q P θ₀ p - z₀| ≤ ℓ ∧ |B.Q P θ₀ q - z₁| ≤ ℓ),
        (if (B.bins θ₀ P i, B.bins θ₀ P j) = k then B.π P θ₀ / B.cm2 θ₀ i j k else 0) =
      (∑ P ∈ univ.filter (fun P => B.bins θ₀ P i = k.1 ∧ B.bins θ₀ P j = k.2 ∧
          |B.Q P θ₀ p - z₀| ≤ ℓ ∧ |B.Q P θ₀ q - z₁| ≤ ℓ), B.π P θ₀) / B.cm2 θ₀ i j k := by
  rw [sum_filter, sum_filter, sum_div]
  refine sum_congr rfl fun P _ => ?_
  by_cases hw : |B.Q P θ₀ p - z₀| ≤ ℓ ∧ |B.Q P θ₀ q - z₁| ≤ ℓ
  · by_cases hb : (B.bins θ₀ P i, B.bins θ₀ P j) = k
    · have hb' : B.bins θ₀ P i = k.1 ∧ B.bins θ₀ P j = k.2 := by rw [← hb]; exact ⟨rfl, rfl⟩
      simp [hw, hb, hb']
    · have hb' : ¬ (B.bins θ₀ P i = k.1 ∧ B.bins θ₀ P j = k.2) := by
        rintro ⟨h1, h2⟩; exact hb (Prod.ext h1 h2)
      simp only [hw, and_self, if_true, hb, if_false]
      rw [if_neg (fun h => hb' ⟨h.1, h.2.1⟩), zero_div]
  · have : ¬ (B.bins θ₀ P i = k.1 ∧ B.bins θ₀ P j = k.2 ∧
        |B.Q P θ₀ p - z₀| ≤ ℓ ∧ |B.Q P θ₀ q - z₁| ≤ ℓ) := fun h => hw ⟨h.2.2.1, h.2.2.2⟩
    rw [if_neg hw, if_neg this, zero_div]

include B in
/-- The `w → z` test on a typical `(X, Y_θ₀)` slice. -/
theorem chainTest_wz (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) {κ' : ℝ} (hκ : κ ≤ κ')
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ'))
    (h2 : 0 ≤ rate 2 ∧ rate 2 ≤ 1) (h3 : 0 ≤ rate 3 ∧ rate 3 ≤ 1) :
    Nonempty (ChainTest ρ κ' (rate 2 + rate 3) s (rate 3)) := by
  obtain ⟨θ₀, hθ₀⟩ := B.exists_lam_pos
  obtain ⟨k, hk, htyp⟩ := B.exists_typical_slice θ₀ hθ₀ 0 1
  obtain ⟨hν, hν1, hνs⟩ := B.slice_law θ₀ 0 1 k hk
  refine B.nonempty_chainTest hρ hρ1 hκ θ₀ _ hν hν1 (fun P hP => (hνs P hP).1)
    (fun P => B.Q P θ₀ 2) (fun P => B.Q P θ₀ 3)
    (fun P => ⟨B.abs_Q_le P θ₀ 2, B.abs_Q_le P θ₀ 3⟩)
    (fun θ => B.c θ₀ - B.c θ) (fun θ => (B.abs_c_sub_le θ θ₀).trans (by norm_num))
    ?_ (fun t ℓ hℓ _ => B.slope_c_frostman θ₀ hρ hρ1 hκ t ℓ hℓ) 3
    (fun θ => (B.r θ - B.r θ₀) * ((k.2 : ℝ) + (B.c θ - B.c θ₀) * k.1) * ρ) ?_
    (cells_le_of_const hρ hρ1 hκ0 hconst)
  · intro z₀ z₁ ℓ hℓ _
    rw [B.slice_window_sum θ₀ 0 1 k 2 3 z₀ z₁ ℓ, div_le_iff₀ hk]
    have hw := B.mass_slice01 hρ θ₀ hθ₀ k.1 k.2 z₀ z₁ ℓ (hρ.le.trans hℓ)
    have hl3 : 0 < B.lam θ₀ ^ 3 := pow_pos hθ₀ 3
    set A2 := ρ ^ (-κ) * (ℓ + ρ) ^ rate 2
    set A3 := ρ ^ (-κ) * (ℓ + ρ) ^ rate 3
    have hA2 : 0 ≤ A2 := mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (by linarith) _)
    have hA3 : 0 ≤ A3 := mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (by linarith) _)
    have hw2 : (∑ P ∈ univ.filter (fun P => B.bins θ₀ P 0 = k.1 ∧ B.bins θ₀ P 1 = k.2 ∧
        |B.Q P θ₀ 2 - z₀| ≤ ℓ ∧ |B.Q P θ₀ 3 - z₁| ≤ ℓ), B.π P θ₀) * B.lam θ₀ ^ 3 ≤
        (2 * (B.K * A2 * A3) * B.cm2 θ₀ 0 1 k) * B.lam θ₀ ^ 3 := by
      refine hw.trans ?_
      have e1 : B.K * (B.cm θ₀ 0 k.1 * B.cm θ₀ 1 k.2 * (A2 * B.lam θ₀) * (A3 * B.lam θ₀)) =
          (B.K * A2 * A3 * B.lam θ₀ ^ 2) * (B.cm θ₀ 0 k.1 * B.cm θ₀ 1 k.2) := by ring
      rw [e1]
      calc (B.K * A2 * A3 * B.lam θ₀ ^ 2) * (B.cm θ₀ 0 k.1 * B.cm θ₀ 1 k.2)
          ≤ (B.K * A2 * A3 * B.lam θ₀ ^ 2) * (2 * B.lam θ₀ * B.cm2 θ₀ 0 1 k) :=
            mul_le_mul_of_nonneg_left htyp (by
              have := B.K_pos; positivity)
        _ = _ := by ring
    have hw3 := le_of_mul_le_mul_right hw2 hl3
    refine hw3.trans (mul_le_mul_of_nonneg_right ?_ hk.le)
    exact window_final hρ hρ1 hκ0 B.K_pos B.K_le zero_le_two le_rfl hℓ h2.1 h2.2 h3.1 h3.2
      hconst
  · intro P θ hP _
    obtain ⟨_, hb0, hb1⟩ := hνs P hP
    have e0 := B.abs_Q_sub_bins_le hρ θ₀ P 0
    have e1 := B.abs_Q_sub_bins_le hρ θ₀ P 1
    rw [hb0] at e0
    rw [hb1] at e1
    have hc := B.abs_c_sub_le θ₀ θ
    have hr := B.abs_r_sub_le θ₀ θ
    have key : B.Q P θ₀ 3 - (B.c θ₀ - B.c θ) * B.Q P θ₀ 2 -
        (B.Q P θ 3 - (B.r θ - B.r θ₀) * ((k.2 : ℝ) + (B.c θ - B.c θ₀) * k.1) * ρ) =
        -(B.r θ - B.r θ₀) * ((B.Q P θ₀ 1 - k.2 * ρ) + (B.c θ - B.c θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)) := by
      simp only [BlockLaw.Q, shear, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [key, abs_mul, abs_neg]
    have hinner : |(B.Q P θ₀ 1 - k.2 * ρ) + (B.c θ - B.c θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)| ≤
        ρ + 1 / 2 * ρ := by
      refine (abs_add_le _ _).trans (add_le_add e1 ?_)
      rw [abs_mul]
      exact mul_le_mul hc e0 (abs_nonneg _) (by norm_num)
    calc |B.r θ - B.r θ₀| * |(B.Q P θ₀ 1 - k.2 * ρ) + (B.c θ - B.c θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)|
        ≤ 1 / 2 * (ρ + 1 / 2 * ρ) := mul_le_mul hr hinner (abs_nonneg _) (by norm_num)
      _ ≤ ρ := by linarith

include B in
/-- The `y → z` test on a typical `(X, W_θ₀)` slice. -/
theorem chainTest_yz (hρ : 0 < ρ) (hρ1 : ρ < 1) (hκ0 : 0 ≤ κ) {κ' : ℝ} (hκ : κ ≤ κ')
    (hconst : 8 * ρ ^ (-(3 * κ)) ≤ ρ ^ (-κ'))
    (h1 : 0 ≤ rate 1 ∧ rate 1 ≤ 1) (h3 : 0 ≤ rate 3 ∧ rate 3 ≤ 1) :
    Nonempty (ChainTest ρ κ' (rate 1 + rate 3) σ (rate 3)) := by
  obtain ⟨θ₀, hθ₀⟩ := B.exists_lam_pos
  obtain ⟨k, hk, htyp⟩ := B.exists_typical_slice θ₀ hθ₀ 0 2
  obtain ⟨hν, hν1, hνs⟩ := B.slice_law θ₀ 0 2 k hk
  refine B.nonempty_chainTest hρ hρ1 hκ θ₀ _ hν hν1 (fun P hP => (hνs P hP).1)
    (fun P => B.Q P θ₀ 1) (fun P => B.Q P θ₀ 3)
    (fun P => ⟨B.abs_Q_le P θ₀ 1, B.abs_Q_le P θ₀ 3⟩)
    (fun θ => B.r θ₀ - B.r θ) (fun θ => (B.abs_r_sub_le θ θ₀).trans (by norm_num))
    ?_ (fun t ℓ hℓ _ => B.slope_r_frostman θ₀ hρ hρ1 hκ t ℓ hℓ) 3
    (fun θ => (B.c θ - B.c θ₀) * k.2 * ρ + (B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * k.1 * ρ) ?_
    (cells_le_of_const hρ hρ1 hκ0 hconst)
  · intro z₀ z₁ ℓ hℓ _
    rw [B.slice_window_sum θ₀ 0 2 k 1 3 z₀ z₁ ℓ, div_le_iff₀ hk]
    have hw := B.mass_slice02 hρ θ₀ hθ₀ k.1 k.2 z₀ z₁ ℓ (hρ.le.trans hℓ)
    have hl3 : 0 < B.lam θ₀ ^ 3 := pow_pos hθ₀ 3
    set A1 := ρ ^ (-κ) * (ℓ + ρ) ^ rate 1
    set A3 := ρ ^ (-κ) * (ℓ + ρ) ^ rate 3
    have hA1 : 0 ≤ A1 := mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (by linarith) _)
    have hA3 : 0 ≤ A3 := mul_nonneg (Real.rpow_nonneg hρ.le _)
      (Real.rpow_nonneg (by linarith) _)
    have hw2 : (∑ P ∈ univ.filter (fun P => B.bins θ₀ P 0 = k.1 ∧ B.bins θ₀ P 2 = k.2 ∧
        |B.Q P θ₀ 1 - z₀| ≤ ℓ ∧ |B.Q P θ₀ 3 - z₁| ≤ ℓ), B.π P θ₀) * B.lam θ₀ ^ 3 ≤
        (2 * (B.K * A1 * A3) * B.cm2 θ₀ 0 2 k) * B.lam θ₀ ^ 3 := by
      refine hw.trans ?_
      have e1 : B.K * (B.cm θ₀ 0 k.1 * (A1 * B.lam θ₀) * B.cm θ₀ 2 k.2 * (A3 * B.lam θ₀)) =
          (B.K * A1 * A3 * B.lam θ₀ ^ 2) * (B.cm θ₀ 0 k.1 * B.cm θ₀ 2 k.2) := by ring
      rw [e1]
      calc (B.K * A1 * A3 * B.lam θ₀ ^ 2) * (B.cm θ₀ 0 k.1 * B.cm θ₀ 2 k.2)
          ≤ (B.K * A1 * A3 * B.lam θ₀ ^ 2) * (2 * B.lam θ₀ * B.cm2 θ₀ 0 2 k) :=
            mul_le_mul_of_nonneg_left htyp (by
              have := B.K_pos; positivity)
        _ = _ := by ring
    have hw3 := le_of_mul_le_mul_right hw2 hl3
    refine hw3.trans (mul_le_mul_of_nonneg_right ?_ hk.le)
    exact window_final hρ hρ1 hκ0 B.K_pos B.K_le zero_le_two le_rfl hℓ h1.1 h1.2 h3.1 h3.2
      hconst
  · intro P θ hP _
    obtain ⟨_, hb0, hb2⟩ := hνs P hP
    have e0 := B.abs_Q_sub_bins_le hρ θ₀ P 0
    have e2 := B.abs_Q_sub_bins_le hρ θ₀ P 2
    rw [hb0] at e0
    rw [hb2] at e2
    have hc := B.abs_c_sub_le θ₀ θ
    have hr := B.abs_r_sub_le θ₀ θ
    have key : B.Q P θ₀ 3 - (B.r θ₀ - B.r θ) * B.Q P θ₀ 1 -
        (B.Q P θ 3 - ((B.c θ - B.c θ₀) * k.2 * ρ + (B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * k.1 * ρ)) =
        -((B.c θ - B.c θ₀) * (B.Q P θ₀ 2 - k.2 * ρ)) -
          (B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * (B.Q P θ₀ 0 - k.1 * ρ) := by
      simp only [BlockLaw.Q, shear, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [key]
    have t1 : |(B.c θ - B.c θ₀) * (B.Q P θ₀ 2 - k.2 * ρ)| ≤ 1 / 2 * ρ := by
      rw [abs_mul]; exact mul_le_mul hc e2 (abs_nonneg _) (by norm_num)
    have t2 : |(B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)| ≤ 1 / 4 * ρ := by
      rw [abs_mul, abs_mul]
      have : |B.c θ - B.c θ₀| * |B.r θ - B.r θ₀| ≤ 1 / 2 * (1 / 2) :=
        mul_le_mul hc hr (abs_nonneg _) (by norm_num)
      calc |B.c θ - B.c θ₀| * |B.r θ - B.r θ₀| * |B.Q P θ₀ 0 - k.1 * ρ| ≤ 1 / 2 * (1 / 2) * ρ :=
            mul_le_mul this e0 (abs_nonneg _) (by norm_num)
        _ = 1 / 4 * ρ := by ring
    calc |-((B.c θ - B.c θ₀) * (B.Q P θ₀ 2 - k.2 * ρ)) -
          (B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)|
        ≤ |-((B.c θ - B.c θ₀) * (B.Q P θ₀ 2 - k.2 * ρ))| +
          |(B.c θ - B.c θ₀) * (B.r θ - B.r θ₀) * (B.Q P θ₀ 0 - k.1 * ρ)| := abs_sub _ _
      _ ≤ 1 / 2 * ρ + 1 / 4 * ρ := by rw [abs_neg]; exact add_le_add t1 t2
      _ ≤ ρ := by linarith

end BlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
