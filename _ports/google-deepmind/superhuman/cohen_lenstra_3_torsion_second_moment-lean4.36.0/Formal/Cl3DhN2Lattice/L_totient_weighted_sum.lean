/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.L_totient_sum

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma sum_Icc_mul_by_parts (b f : ℕ → ℝ) :
    ∀ N : ℕ,
      Finset.sum (Finset.Icc 1 N) (fun s => b s * f s) =
        Finset.sum (Finset.Icc 1 N) b * f N -
          Finset.sum (Finset.Icc 1 (N - 1))
            (fun s => Finset.sum (Finset.Icc 1 s) b * (f (s + 1) - f s))
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := sum_Icc_mul_by_parts b f (m + 1)
    rw [show m + 1 - 1 = m by omega] at ih
    rw [show m + 2 - 1 = m + 1 by omega]
    have hs1 : Finset.sum (Finset.Icc 1 (m + 2)) (fun s => b s * f s) =
        Finset.sum (Finset.Icc 1 (m + 1)) (fun s => b s * f s) + b (m + 2) * f (m + 2) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2) (fun s => b s * f s)
    have hs2 : Finset.sum (Finset.Icc 1 (m + 2)) b =
        Finset.sum (Finset.Icc 1 (m + 1)) b + b (m + 2) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2) b
    have hs3 : Finset.sum (Finset.Icc 1 (m + 1))
          (fun s => Finset.sum (Finset.Icc 1 s) b * (f (s + 1) - f s)) =
        Finset.sum (Finset.Icc 1 m)
          (fun s => Finset.sum (Finset.Icc 1 s) b * (f (s + 1) - f s)) +
          Finset.sum (Finset.Icc 1 (m + 1)) b * (f (m + 2) - f (m + 1)) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        (fun s => Finset.sum (Finset.Icc 1 s) b * (f (s + 1) - f s))
    rw [hs1, hs2, hs3, ih]
    ring

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.Icc 1 n) (fun s => f (s + 1) - f s) = f (n + 1) - f 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    ring

private lemma sum_Icc_sub_pred (f : ℕ → ℝ) (n : ℕ) :
    Finset.sum (Finset.Icc 1 n) (fun s => f s - f (s - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.add_sub_cancel]
    ring

theorem sum_totient_weighted_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      |Finset.sum (Finset.Icc 1 (Nat.floor (U - 1))) (fun s =>
          ((Nat.totient s : ℝ) / (s : ℝ)) * (Real.sqrt (1 - ((s : ℝ) / U) ^ 2))⁻¹) -
        (3 / Real.pi) * U| ≤ C * Real.sqrt U * Real.log U := by
  obtain ⟨⟨C₁, hC₁_pos, hC₁⟩, _⟩ := sum_totient_div_asymp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 6 / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  refine ⟨4 * C₁ + c * (1 + Real.pi) * (Real.log 2)⁻¹, by positivity, ?_⟩
  intro U hU
  have hU_pos : 0 < U := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU
  have hlogU_pos : 0 < Real.log U := lt_of_lt_of_le hlog2_pos hlog2_le
  let N : ℕ := Nat.floor (U - 1)
  have hN_pos : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_le : (N : ℝ) ≤ U - 1 := Nat.floor_le (by linarith)
  have hU_lt_N : U - 1 < (N : ℝ) + 1 := Nat.lt_floor_add_one (U - 1)
  let f : ℝ → ℝ := fun t => (Real.sqrt (1 - (t / U) ^ 2))⁻¹
  have hrad_lb : ∀ t : ℝ, 0 ≤ t → t ≤ U - 1 → 1 / U ≤ 1 - (t / U) ^ 2 := by
    intro t ht0 ht1
    have hsq : t ^ 2 ≤ (U - 1) ^ 2 := by nlinarith
    have hnum : U ≤ U ^ 2 - t ^ 2 := by nlinarith
    have hsub : 1 - (t / U) ^ 2 = (U ^ 2 - t ^ 2) / U ^ 2 := by field_simp
    calc 1 / U = U / U ^ 2 := by field_simp
      _ ≤ (U ^ 2 - t ^ 2) / U ^ 2 := by gcongr
      _ = 1 - (t / U) ^ 2 := hsub.symm
  have hf_pos : ∀ t : ℝ, 0 ≤ t → t ≤ U - 1 → 0 < f t := by
    intro t ht0 ht1
    have hrad : 0 < 1 - (t / U) ^ 2 := lt_of_lt_of_le (by positivity) (hrad_lb t ht0 ht1)
    exact inv_pos.mpr (Real.sqrt_pos.mpr hrad)
  have hf_le : ∀ t : ℝ, 0 ≤ t → t ≤ U - 1 → f t ≤ Real.sqrt U := by
    intro t ht0 ht1
    have hsqrt_lb : (Real.sqrt U)⁻¹ ≤ Real.sqrt (1 - (t / U) ^ 2) := by
      rw [← Real.sqrt_inv, ← one_div]
      exact Real.sqrt_le_sqrt (hrad_lb t ht0 ht1)
    simpa only [f, inv_inv] using
      inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr hU_pos)) hsqrt_lb
  have hf_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ U - 1 → f x ≤ f y := by
    intro x y hx hxy hy
    have hrad_y : 0 < 1 - (y / U) ^ 2 :=
      lt_of_lt_of_le (by positivity) (hrad_lb y (by linarith) hy)
    have hdiv_le : x / U ≤ y / U := div_le_div_of_nonneg_right hxy hU_pos.le
    have hsq_le : (x / U) ^ 2 ≤ (y / U) ^ 2 := by
      have : 0 ≤ x / U := div_nonneg hx hU_pos.le
      nlinarith
    exact inv_anti₀ (Real.sqrt_pos.mpr hrad_y) (Real.sqrt_le_sqrt (by linarith))
  -- Step 1: Discrete summation by parts on b(s) = φ(s)/s - c.
  let b : ℕ → ℝ := fun s => (Nat.totient s : ℝ) / (s : ℝ) - c
  let B : ℕ → ℝ := fun k => Finset.sum (Finset.Icc 1 k) b
  have hB_bound : ∀ k : ℕ, k ≤ N → |B k| ≤ 2 * C₁ * Real.log U := by
    intro k hk
    have hB_eq :
        B k = Finset.sum (Finset.Icc 1 k) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) -
          c * (k : ℝ) := by
      simp only [B, b, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have hk_bound := hC₁ (k : ℝ) (Nat.cast_nonneg k)
    rw [Nat.floor_natCast] at hk_bound
    have hk_le_U : (k : ℝ) ≤ U := by
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hlog_le : Real.log (2 + (k : ℝ)) ≤ 2 * Real.log U := by
      calc Real.log (2 + (k : ℝ))
          ≤ Real.log (2 * U) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log U := Real.log_mul (by norm_num) hU_pos.ne'
        _ ≤ 2 * Real.log U := by linarith
    rw [hB_eq]
    calc |Finset.sum (Finset.Icc 1 k) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) - c * (k : ℝ)|
        ≤ C₁ * Real.log (2 + (k : ℝ)) := hk_bound
      _ ≤ C₁ * (2 * Real.log U) := mul_le_mul_of_nonneg_left hlog_le hC₁_pos.le
      _ = 2 * C₁ * Real.log U := by ring
  let Sw : ℝ :=
    Finset.sum (Finset.Icc 1 N) (fun s => ((Nat.totient s : ℝ) / (s : ℝ)) * f (s : ℝ))
  let Sf : ℝ := Finset.sum (Finset.Icc 1 N) (fun s => f (s : ℝ))
  have hSw_sub : |Sw - c * Sf| ≤ 4 * C₁ * Real.sqrt U * Real.log U := by
    have heq : Sw - c * Sf = Finset.sum (Finset.Icc 1 N) (fun s => b s * f (s : ℝ)) := by
      simp only [Sw, Sf, Finset.mul_sum, ← Finset.sum_sub_distrib, b]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [heq, sum_Icc_mul_by_parts b (fun s => f (s : ℝ)) N]
    have hterm1 : |B N * f (N : ℝ)| ≤ 2 * C₁ * Real.log U * Real.sqrt U := by
      have hfN_pos : 0 < f (N : ℝ) := hf_pos (N : ℝ) (Nat.cast_nonneg N) hN_le
      rw [abs_mul, abs_of_pos hfN_pos]
      exact mul_le_mul (hB_bound N le_rfl) (hf_le (N : ℝ) (Nat.cast_nonneg N) hN_le)
        hfN_pos.le (by positivity)
    have hterm2 :
        |Finset.sum (Finset.Icc 1 (N - 1))
          (fun s => B s * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ)))| ≤
          2 * C₁ * Real.log U * Real.sqrt U := by
      calc |Finset.sum (Finset.Icc 1 (N - 1))
            (fun s => B s * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ)))|
          ≤ Finset.sum (Finset.Icc 1 (N - 1))
              (fun s => |B s * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ))|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ Finset.sum (Finset.Icc 1 (N - 1))
              (fun s => (2 * C₁ * Real.log U) * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ))) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs_le : s ≤ N - 1 := (Finset.mem_Icc.mp hs).2
            have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ U - 1 :=
              le_trans (Nat.cast_le.mpr (by omega)) hN_le
            have hdiff_nn : 0 ≤ f ((s + 1 : ℕ) : ℝ) - f (s : ℝ) :=
              sub_nonneg.mpr (hf_mono (Nat.cast_nonneg s)
                (Nat.cast_le.mpr (Nat.le_succ s)) hs1_le)
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hB_bound s (by omega)) hdiff_nn
        _ = (2 * C₁ * Real.log U) *
              Finset.sum (Finset.Icc 1 (N - 1))
                (fun s => f ((s + 1 : ℕ) : ℝ) - f (s : ℝ)) := by
            rw [Finset.mul_sum]
        _ = (2 * C₁ * Real.log U) * (f (N : ℝ) - f ((1 : ℕ) : ℝ)) := by
            rw [sum_Icc_sub_succ (fun k => f (k : ℝ)) (N - 1), Nat.sub_add_cancel hN_pos]
        _ ≤ (2 * C₁ * Real.log U) * Real.sqrt U := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hf1_pos : 0 < f ((1 : ℕ) : ℝ) :=
              hf_pos ((1 : ℕ) : ℝ) (by positivity) (by push_cast; linarith)
            have hfN_le : f (N : ℝ) ≤ Real.sqrt U := hf_le (N : ℝ) (Nat.cast_nonneg N) hN_le
            linarith
    have habs :
        |B N * f (N : ℝ) -
          Finset.sum (Finset.Icc 1 (N - 1))
            (fun s => B s * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ)))| ≤
        |B N * f (N : ℝ)| +
          |Finset.sum (Finset.Icc 1 (N - 1))
            (fun s => B s * (f ((s + 1 : ℕ) : ℝ) - f (s : ℝ)))| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  -- Step 2: Compare ∑_{s=1}^N f(s) with g(N) = U * arcsin(N / U) via MVT.
  let g : ℝ → ℝ := fun t => U * Real.arcsin (t / U)
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → t ≤ U - 1 → HasDerivAt g (f t) t := by
    intro t ht0 ht1
    have hx1 : t / U ≠ -1 := by
      have : 0 ≤ t / U := div_nonneg ht0 hU_pos.le
      linarith
    have hx2 : t / U ≠ 1 := by
      have : t / U < 1 := (div_lt_one hU_pos).mpr (by linarith)
      linarith
    have hrad_ne : Real.sqrt (1 - (t / U) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (hrad_lb t ht0 ht1))).ne'
    have h1 : HasDerivAt (fun x => x / U) (1 / U) t := (hasDerivAt_id t).div_const U
    have h2 := ((Real.hasDerivAt_arcsin hx1 hx2).comp t h1).const_mul U
    refine h2.congr_deriv ?_
    dsimp only [f]
    field_simp [hU_pos.ne', hrad_ne]
  have hmvt : ∀ s ∈ Finset.Icc 1 N,
      0 ≤ f (s : ℝ) - (g (s : ℝ) - g ((s - 1 : ℕ) : ℝ)) ∧
      f (s : ℝ) - (g (s : ℝ) - g ((s - 1 : ℕ) : ℝ)) ≤ f (s : ℝ) - f ((s - 1 : ℕ) : ℝ) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsN : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2
    have ha_eq : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs1, Nat.cast_one]
    have ha_lt : ((s - 1 : ℕ) : ℝ) < (s : ℝ) := by linarith
    have hcont : ContinuousOn g (Set.Icc ((s - 1 : ℕ) : ℝ) (s : ℝ)) :=
      (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const U))).continuousOn
    have hdiff : ∀ x ∈ Set.Ioo ((s - 1 : ℕ) : ℝ) (s : ℝ), HasDerivAt g (f x) x := by
      intro x hx
      exact hg_deriv x (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (s - 1)]) (by linarith [hx.2])
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g f ha_lt hcont hdiff
    rw [show (s : ℝ) - ((s - 1 : ℕ) : ℝ) = 1 by linarith, div_one] at hslope
    have hlo : f ((s - 1 : ℕ) : ℝ) ≤ f ξ :=
      hf_mono (Nat.cast_nonneg (s - 1)) hξ.1.le (by linarith [hξ.2])
    have hhi : f ξ ≤ f (s : ℝ) :=
      hf_mono (by linarith [hξ.1, Nat.cast_nonneg (α := ℝ) (s - 1)]) hξ.2.le (by linarith)
    constructor <;> linarith
  have hSf_sub : |Sf - g (N : ℝ)| ≤ Real.sqrt U := by
    have hsum_eq :
        Finset.sum (Finset.Icc 1 N)
          (fun s => f (s : ℝ) - (g (s : ℝ) - g ((s - 1 : ℕ) : ℝ))) = Sf - g (N : ℝ) := by
      rw [Finset.sum_sub_distrib, sum_Icc_sub_pred (fun k => g (k : ℝ)) N]
      simp [Sf, g]
    have hge : 0 ≤ Sf - g (N : ℝ) := by
      rw [← hsum_eq]
      exact Finset.sum_nonneg fun s hs => (hmvt s hs).1
    have hle : Sf - g (N : ℝ) ≤ Real.sqrt U := by
      rw [← hsum_eq]
      calc Finset.sum (Finset.Icc 1 N)
            (fun s => f (s : ℝ) - (g (s : ℝ) - g ((s - 1 : ℕ) : ℝ)))
          ≤ Finset.sum (Finset.Icc 1 N) (fun s => f (s : ℝ) - f ((s - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun s hs => (hmvt s hs).2
        _ = f (N : ℝ) - f ((0 : ℕ) : ℝ) := sum_Icc_sub_pred (fun k => f (k : ℝ)) N
        _ ≤ Real.sqrt U := by
            have hf0 : f ((0 : ℕ) : ℝ) = 1 := by simp [f]
            have hfN : f (N : ℝ) ≤ Real.sqrt U := hf_le (N : ℝ) (Nat.cast_nonneg N) hN_le
            linarith
    rwa [abs_of_nonneg hge]
  -- Step 3: Bound |g(N) - (π / 2) * U| = U * (π / 2 - arcsin(N / U)) ≤ π * √U.
  have hg_sub : |g (N : ℝ) - (Real.pi / 2) * U| ≤ Real.pi * Real.sqrt U := by
    let θ : ℝ := Real.pi / 2 - Real.arcsin ((N : ℝ) / U)
    have hNU_nn : 0 ≤ (N : ℝ) / U := div_nonneg (Nat.cast_nonneg N) hU_pos.le
    have hNU_le : (N : ℝ) / U ≤ 1 := (div_le_one hU_pos).mpr (by linarith)
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Real.arcsin_le_pi_div_two _)
    have hθ_le : θ ≤ Real.pi / 2 := by
      have : 0 ≤ Real.arcsin ((N : ℝ) / U) := Real.arcsin_nonneg.mpr hNU_nn
      dsimp only [θ]
      linarith
    have hjordan : θ / Real.pi ≤ Real.sin (θ / 2) := by
      have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
      have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp
      linarith
    have hsin_sq : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have hnn : 0 ≤ θ / Real.pi := div_nonneg hθ_nn hpi_pos.le
      nlinarith
    have hdouble : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hcos2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hcos2
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hcos_eq : Real.cos θ = (N : ℝ) / U := by
      dsimp only [θ]
      rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) hNU_le]
    have h1sub : 1 - (N : ℝ) / U ≤ 2 * (1 / U) := by
      have heq : 1 - (N : ℝ) / U = (U - (N : ℝ)) / U := by field_simp
      have heq2 : (2 : ℝ) * (1 / U) = 2 / U := by ring
      rw [heq, heq2]
      exact div_le_div_of_nonneg_right (by linarith) hU_pos.le
    have hθ_sq : (θ / Real.pi) ^ 2 ≤ 1 / U := by linarith
    have hUθ_sq : (U * θ) ^ 2 ≤ (Real.pi * Real.sqrt U) ^ 2 := by
      have hmul :
          (θ / Real.pi) ^ 2 * (Real.pi ^ 2 * U ^ 2) ≤ (1 / U) * (Real.pi ^ 2 * U ^ 2) :=
        mul_le_mul_of_nonneg_right hθ_sq (by positivity)
      have hlhs : (θ / Real.pi) ^ 2 * (Real.pi ^ 2 * U ^ 2) = (U * θ) ^ 2 := by
        field_simp
      have hrhs : (1 / U) * (Real.pi ^ 2 * U ^ 2) = (Real.pi * Real.sqrt U) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hU_pos.le]
        field_simp
      linarith
    have hUθ_le : U * θ ≤ Real.pi * Real.sqrt U := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hU_pos.le hθ_nn, mul_nonneg hpi_pos.le (Real.sqrt_nonneg U)]
    have hdiff_eq : g (N : ℝ) - (Real.pi / 2) * U = -(U * θ) := by
      simp only [g, θ]
      ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg hU_pos.le hθ_nn)]
    exact hUθ_le
  -- Step 4: Combine all error bounds.
  have hmain : c * ((Real.pi / 2) * U) = (3 / Real.pi) * U := by
    simp only [c]
    field_simp
    ring
  have hsqrt_le : Real.sqrt U ≤ (Real.log 2)⁻¹ * Real.sqrt U * Real.log U := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log U := by
      rw [← inv_mul_cancel₀ hlog2_pos.ne']
      exact mul_le_mul_of_nonneg_left hlog2_le (inv_nonneg.mpr hlog2_pos.le)
    calc Real.sqrt U = Real.sqrt U * 1 := (mul_one _).symm
      _ ≤ Real.sqrt U * ((Real.log 2)⁻¹ * Real.log U) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg U)
      _ = (Real.log 2)⁻¹ * Real.sqrt U * Real.log U := by ring
  have hdecomp : Sw - (3 / Real.pi) * U =
      (Sw - c * Sf) + c * ((Sf - g (N : ℝ)) + (g (N : ℝ) - (Real.pi / 2) * U)) := by
    rw [← hmain]
    ring
  change |Sw - (3 / Real.pi) * U| ≤ _
  rw [hdecomp]
  calc |(Sw - c * Sf) + c * ((Sf - g (N : ℝ)) + (g (N : ℝ) - (Real.pi / 2) * U))|
      ≤ |Sw - c * Sf| + |c * ((Sf - g (N : ℝ)) + (g (N : ℝ) - (Real.pi / 2) * U))| :=
        abs_add_le _ _
    _ = |Sw - c * Sf| + c * |(Sf - g (N : ℝ)) + (g (N : ℝ) - (Real.pi / 2) * U)| := by
        rw [abs_mul, abs_of_pos hc_pos]
    _ ≤ |Sw - c * Sf| + c * (|Sf - g (N : ℝ)| + |g (N : ℝ) - (Real.pi / 2) * U|) := by
        gcongr
        exact abs_add_le _ _
    _ ≤ 4 * C₁ * Real.sqrt U * Real.log U + c * (Real.sqrt U + Real.pi * Real.sqrt U) := by
        gcongr
    _ = 4 * C₁ * Real.sqrt U * Real.log U + c * (1 + Real.pi) * Real.sqrt U := by ring
    _ ≤ 4 * C₁ * Real.sqrt U * Real.log U +
          c * (1 + Real.pi) * ((Real.log 2)⁻¹ * Real.sqrt U * Real.log U) := by
        gcongr
    _ = (4 * C₁ + c * (1 + Real.pi) * (Real.log 2)⁻¹) * Real.sqrt U * Real.log U := by ring

end Cl3DhN2Lattice
end
