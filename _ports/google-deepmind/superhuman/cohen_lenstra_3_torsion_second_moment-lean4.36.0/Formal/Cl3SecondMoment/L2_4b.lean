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
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma norm_exp_I_sub_one (θ : ℝ) (h0 : 0 ≤ θ) (h2pi : θ ≤ 2 * Real.pi) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hcos : Real.cos (2 * (θ / 2)) = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        rw [Real.cos_two_mul]
        have := Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      rwa [show 2 * (θ / 2) = θ by ring] at hcos
    nlinarith
  have hnn : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  nlinarith

private lemma norm_stdAddChar {q₀ : ℕ} [NeZero q₀] (x : ZMod q₀) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  have hx : x = ((x.val : ℤ) : ZMod q₀) := by simp
  rw [hx, ZMod.stdAddChar_coe]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(x.val : ℤ) / ↑q₀ : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_stdAddChar {q₀ : ℕ} [NeZero q₀] (x : ZMod q₀) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod q₀) := by simp
  have hnx : -x = ((-(x.val : ℤ) : ℤ) : ZMod q₀) := by
    rw [Int.cast_neg, ← hx]
  calc star (ZMod.stdAddChar x)
      = star (ZMod.stdAddChar ((x.val : ℤ) : ZMod q₀)) := by rw [← hx]
    _ = star (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x.val : ℤ) / ↑q₀)) := by
        rw [ZMod.stdAddChar_coe]
    _ = Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-(x.val : ℤ)) / ↑q₀) := by
        change starRingEnd ℂ _ = _
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_intCast, map_natCast, Int.cast_neg]
        ring
    _ = ZMod.stdAddChar ((-(x.val : ℤ) : ℤ) : ZMod q₀) := (ZMod.stdAddChar_coe _).symm
    _ = ZMod.stdAddChar (-x) := by rw [← hnx]

private lemma stdAddChar_ne_one {q₀ : ℕ} [NeZero q₀] {x : ZMod q₀} (hx : x ≠ 0) :
    ZMod.stdAddChar x ≠ 1 := by
  have hval_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by
    rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))
  have hval_lt : x.val < q₀ := ZMod.val_lt x
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₀)
  have hx' : x = ((x.val : ℤ) : ZMod q₀) := by simp
  rw [hx', ZMod.stdAddChar_coe]
  set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (q₀ : ℝ)
  have harg : (2 * ↑Real.pi * Complex.I * ↑(x.val : ℤ) / ↑q₀ : ℂ) =
      (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [harg]
  have hθ0 : 0 < θ := by
    dsimp only [θ]; positivity
  have hθ2pi : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hq_pos]
    have hlt : (x.val : ℝ) < (q₀ : ℝ) := Nat.cast_lt.mpr hval_lt
    have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    exact mul_lt_mul_of_pos_left hlt h2pi
  intro h1
  have hnorm := norm_exp_I_sub_one θ hθ0.le hθ2pi.le
  rw [h1, sub_self, norm_zero] at hnorm
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

private lemma sum_stdAddChar_mul {q₀ : ℕ} [NeZero q₀] (x : ZMod q₀) :
    ∑ a : ZMod q₀, ZMod.stdAddChar (a * x) = if x = 0 then (q₀ : ℂ) else 0 := by
  let e : AddChar (ZMod q₀) ℂ := ZMod.stdAddChar
  change ∑ a : ZMod q₀, e (a * x) = _
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · rw [if_neg hx]
    have hex_ne : e x ≠ 1 := stdAddChar_ne_one hx
    have hshift : e x * ∑ a : ZMod q₀, e (a * x) = ∑ a : ZMod q₀, e (a * x) := by
      rw [Finset.mul_sum]
      trans ∑ a : ZMod q₀, e ((1 + a) * x)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← AddChar.map_add_eq_mul, add_mul, one_mul]
      · exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod q₀)) (fun a => e (a * x))
    have hmul0 : (e x - 1) * ∑ a : ZMod q₀, e (a * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hex_ne)

private lemma norm_gaussSum_stdAddChar {q₀ : ℕ} [NeZero q₀]
    (χ : DirichletCharacter ℂ q₀) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (q₀ : ℝ) := by
  let e : AddChar (ZMod q₀) ℂ := ZMod.stdAddChar
  let S : ℝ := ∑ c : ZMod q₀, ‖χ c‖ ^ 2
  have hS_pos : 0 < S := by
    have h1 : (1 : ℝ) ≤ S := by
      calc (1 : ℝ) = ‖χ (1 : ZMod q₀)‖ ^ 2 := by simp
        _ ≤ ∑ c : ZMod q₀, ‖χ c‖ ^ 2 :=
          Finset.single_le_sum (fun (c : ZMod q₀) _ => sq_nonneg ‖χ c‖)
            (Finset.mem_univ (1 : ZMod q₀))
    linarith
  have hway1 : ∑ a : ZMod q₀, ‖gaussSum χ (e.mulShift a)‖ ^ 2 =
      S * ‖gaussSum χ e‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gaussSum_mulShift_of_isPrimitive e hχ a, norm_mul, mul_pow,
      ← MulChar.star_apply' χ a, norm_star]
  have hway2 : ((∑ a : ZMod q₀, ‖gaussSum χ (e.mulShift a)‖ ^ 2 : ℝ) : ℂ) =
      ((S * (q₀ : ℝ) : ℝ) : ℂ) := by
    have hmul_star : ∀ z : ℂ, z * star z = ((‖z‖ : ℂ) ^ 2) := fun z => by
      change z * starRingEnd ℂ z = _
      rw [Complex.mul_conj, ← Complex.sq_norm]
      push_cast
      rfl
    calc ((∑ a : ZMod q₀, ‖gaussSum χ (e.mulShift a)‖ ^ 2 : ℝ) : ℂ)
        = ∑ a : ZMod q₀, gaussSum χ (e.mulShift a) * star (gaussSum χ (e.mulShift a)) := by
          push_cast
          refine Finset.sum_congr rfl fun a _ => (hmul_star _).symm
      _ = ∑ a : ZMod q₀, ∑ c : ZMod q₀, ∑ d : ZMod q₀,
            χ c * star (χ d) * e (a * (c - d)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [gaussSum, AddChar.mulShift_apply, star_sum, star_mul']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hstar : star (e (a * d)) = e (-(a * d)) := star_stdAddChar (a * d)
          have he : e (a * c) * e (-(a * d)) = e (a * (c - d)) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1; ring
          rw [hstar]
          calc χ c * e (a * c) * (star (χ d) * e (-(a * d)))
              = χ c * star (χ d) * (e (a * c) * e (-(a * d))) := by ring
            _ = χ c * star (χ d) * e (a * (c - d)) := by rw [he]
      _ = ∑ c : ZMod q₀, ∑ d : ZMod q₀,
            χ c * star (χ d) * ∑ a : ZMod q₀, e (a * (c - d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ c : ZMod q₀, χ c * star (χ c) * (q₀ : ℂ) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hinner : ∑ d : ZMod q₀, χ c * star (χ d) * ∑ a : ZMod q₀, e (a * (c - d)) =
              ∑ d : ZMod q₀, if d = c then χ c * star (χ d) * (q₀ : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [sum_stdAddChar_mul (c - d)]
            by_cases hcd : d = c
            · subst hcd; simp
            · have hsub : c - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
              simp [hcd, hsub]
          rw [hinner, Finset.sum_ite_eq' Finset.univ c]
          simp
      _ = ((S * (q₀ : ℝ) : ℝ) : ℂ) := by
          dsimp only [S]
          rw [← Finset.sum_mul]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun c _ => hmul_star (χ c)
  have hreal : S * ‖gaussSum χ e‖ ^ 2 = S * (q₀ : ℝ) := by
    rw [← hway1]
    exact Complex.ofReal_injective hway2
  have hsq : ‖gaussSum χ e‖ ^ 2 = (q₀ : ℝ) := mul_left_cancel₀ hS_pos.ne' hreal
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_geom_sum_stdAddChar {q₀ : ℕ} [NeZero q₀] (M : ℤ) (N : ℕ)
    {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < q₀) :
    ‖∑ k ∈ Finset.range N,
      ZMod.stdAddChar (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖ ≤
      1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
  let e : AddChar (ZMod q₀) ℂ := ZMod.stdAddChar
  let z : ℂ := e (c : ZMod q₀)
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₀)
  set θ : ℝ := 2 * Real.pi * (c : ℝ) / (q₀ : ℝ)
  have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hc_cast : (c : ZMod q₀) = ((c : ℤ) : ZMod q₀) := by simp
    dsimp only [z, e]
    rw [hc_cast, ZMod.stdAddChar_coe]
    congr 1
    dsimp only [θ]
    push_cast; ring
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    have : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ2pi : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hq_pos]
    have hlt : (c : ℝ) < (q₀ : ℝ) := Nat.cast_lt.mpr hcq
    nlinarith [Real.pi_pos]
  have hsin_eq : θ / 2 = Real.pi * (c : ℝ) / (q₀ : ℝ) := by
    dsimp only [θ]; ring
  have hsin_pos : 0 < Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
    rw [← hsin_eq]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hfactor : ∑ k ∈ Finset.range N,
      e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀)) =
      e (((M + 1 : ℤ) : ZMod q₀) * (c : ZMod q₀)) * ∑ k ∈ Finset.range N, z ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsplit : ((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀) =
        ((M + 1 : ℤ) : ZMod q₀) * (c : ZMod q₀) + k • (c : ZMod q₀) := by
      simp only [Int.cast_add, Int.cast_natCast, nsmul_eq_mul]
      ring
    rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hfactor, norm_mul, norm_stdAddChar, one_mul]
  have hgeom : (∑ k ∈ Finset.range N, z ^ k) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm_sub : ‖z - 1‖ = 2 * Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
    rw [hz_eq, norm_exp_I_sub_one θ hθ0.le hθ2pi.le, hsin_eq]
  have hnorm_z : ‖z‖ = 1 := norm_stdAddChar (c : ZMod q₀)
  have hmul_le : ‖∑ k ∈ Finset.range N, z ^ k‖ *
      (2 * Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ))) ≤ 2 := by
    rw [← hnorm_sub, ← norm_mul, hgeom]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hnorm_z, one_pow]; norm_num
  rw [le_div_iff₀ hsin_pos]
  linarith

theorem polya_vinogradov_explicit {q₀ : ℕ} (hq₀ : 7 ≤ q₀) (hodd : Odd q₀) (hsq : Squarefree q₀)
    {ψ₀ : DirichletCharacter ℂ q₀} (hprim : DirichletCharacter.IsPrimitive ψ₀) (hne : ψ₀ ≠ 1)
    (M : ℤ) (N : ℕ) :
    ‖∑ r ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ψ₀ (r : ZMod q₀)‖ ≤
      2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ) := by
  have _ : Squarefree q₀ ∧ ψ₀ ≠ 1 := ⟨hsq, hne⟩
  have : NeZero q₀ := ⟨by omega⟩
  have : Nontrivial (ZMod q₀) := ZMod.nontrivial_iff.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (q₀ : ℝ) := Real.sqrt_pos.mpr hq_pos
  -- Step 1: Gauss sum inversion for ψ₀ via χ = ψ₀⁻¹
  let χ : DirichletCharacter ℂ q₀ := ψ₀⁻¹
  let e : AddChar (ZMod q₀) ℂ := ZMod.stdAddChar
  have hχ_prim : χ.IsPrimitive := by
    change χ.conductor = q₀
    rw [DirichletCharacter.conductor_inv]
    exact hprim
  have hnorm_G : ‖gaussSum χ e‖ = Real.sqrt (q₀ : ℝ) :=
    norm_gaussSum_stdAddChar χ hχ_prim
  have hG_ne : gaussSum χ e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_G
    linarith
  have hψ_eq : ∀ a : ZMod q₀, ψ₀ a = (gaussSum χ e)⁻¹ * gaussSum χ (e.mulShift a) := by
    intro a
    have hms := gaussSum_mulShift_of_isPrimitive e hχ_prim a
    have hinv : χ⁻¹ a = ψ₀ a := by simp [χ]
    rw [hinv] at hms
    rw [hms]
    field_simp [hG_ne]
  -- Reindex Finset.Icc (M + 1) (M + N) to Finset.range N
  have hsum_Icc : ∑ r ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ψ₀ (r : ZMod q₀) =
      ∑ k ∈ Finset.range N, ψ₀ ((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) := by
    refine Finset.sum_bij (fun r _ => (r - (M + 1)).toNat) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨M + 1 + (k : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      have hr' : r = M + 1 + ((r - (M + 1)).toNat : ℤ) := by omega
      rw [← hr']
  -- Reindex sum over ZMod q₀ to Finset.Ico 1 q₀ when f 0 = 0
  have hsum_zmod : ∀ f : ZMod q₀ → ℂ, f 0 = 0 →
      ∑ c : ZMod q₀, f c = ∑ c ∈ Finset.Ico 1 q₀, f (c : ZMod q₀) := by
    intro f hf0
    have h1 : ∑ c : ZMod q₀, f c = ∑ c ∈ Finset.range q₀, f (c : ZMod q₀) := by
      refine Finset.sum_bij (fun c _ => c.val) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_range.mpr (ZMod.val_lt c)
      · intro c₁ _ c₂ _ h; exact ZMod.val_injective q₀ h
      · intro k hk
        refine ⟨(k : ZMod q₀), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro c _; simp
    rw [h1]
    have hrange : Finset.range q₀ = insert 0 (Finset.Ico 1 q₀) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, hf0, zero_add]
  -- Step 2: Interchange sums and bound via triangle inequality + geometric sum bound
  have hinterchange : ∑ r ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ψ₀ (r : ZMod q₀) =
      (gaussSum χ e)⁻¹ * ∑ c ∈ Finset.Ico 1 q₀, χ (c : ZMod q₀) *
        ∑ k ∈ Finset.range N,
          e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀)) := by
    rw [hsum_Icc]
    calc ∑ k ∈ Finset.range N, ψ₀ ((M + 1 + (k : ℤ) : ℤ) : ZMod q₀)
        = ∑ k ∈ Finset.range N,
            (gaussSum χ e)⁻¹ * ∑ c ∈ Finset.Ico 1 q₀,
              χ (c : ZMod q₀) *
                e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hψ_eq]
          congr 1
          simp only [gaussSum, AddChar.mulShift_apply]
          rw [hsum_zmod _ (by simp [MulChar.map_zero])]
      _ = (gaussSum χ e)⁻¹ * ∑ k ∈ Finset.range N, ∑ c ∈ Finset.Ico 1 q₀,
            χ (c : ZMod q₀) *
              e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀)) := by
          rw [← Finset.mul_sum]
      _ = (gaussSum χ e)⁻¹ * ∑ c ∈ Finset.Ico 1 q₀, χ (c : ZMod q₀) *
            ∑ k ∈ Finset.range N,
              e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.mul_sum]
  have hstep2 : ‖∑ r ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ψ₀ (r : ZMod q₀)‖ ≤
      (Real.sqrt (q₀ : ℝ))⁻¹ *
        ∑ c ∈ Finset.Ico 1 q₀, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
    rw [hinterchange, norm_mul, norm_inv, hnorm_G]
    gcongr
    calc ‖∑ c ∈ Finset.Ico 1 q₀, χ (c : ZMod q₀) *
            ∑ k ∈ Finset.range N,
              e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖
        ≤ ∑ c ∈ Finset.Ico 1 q₀, ‖χ (c : ZMod q₀) *
            ∑ k ∈ Finset.range N,
              e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ c ∈ Finset.Ico 1 q₀, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          simp only [Finset.mem_Ico] at hc
          rw [norm_mul]
          have hχ1 : ‖χ (c : ZMod q₀)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have hgeom := norm_geom_sum_stdAddChar M N hc.1 hc.2
          calc ‖χ (c : ZMod q₀)‖ *
                ‖∑ k ∈ Finset.range N,
                  e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖
              ≤ 1 * ‖∑ k ∈ Finset.range N,
                  e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖ := by
                gcongr
            _ = ‖∑ k ∈ Finset.range N,
                  e (((M + 1 + (k : ℤ) : ℤ) : ZMod q₀) * (c : ZMod q₀))‖ := one_mul _
            _ ≤ 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := hgeom
  -- Step 3: Symmetry c ↔ q₀ - c and concavity sin(π c / q₀) ≥ 2 c / q₀
  obtain ⟨m, hm⟩ := hodd
  have hm3 : 3 ≤ m := by omega
  have hsplit_ico : Finset.Ico 1 q₀ = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext c
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_Icc] at hc1 hc2
    omega
  have hsymm : ∑ c ∈ Finset.Icc (m + 1) (2 * m),
        1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) =
      ∑ c ∈ Finset.Icc 1 m, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
    refine Finset.sum_bij (fun c _ => q₀ - c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_Icc] at hc ⊢
      omega
    · intro c₁ hc₁ c₂ hc₂ h
      simp only [Finset.mem_Icc] at hc₁ hc₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨q₀ - k, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · omega
    · intro c hc
      simp only [Finset.mem_Icc] at hc
      have hcast : ((q₀ - c : ℕ) : ℝ) = (q₀ : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
      have harg : Real.pi * ((q₀ - c : ℕ) : ℝ) / (q₀ : ℝ) =
          Real.pi - Real.pi * (c : ℝ) / (q₀ : ℝ) := by
        rw [hcast]
        field_simp [hq_pos.ne']
      rw [harg, Real.sin_pi_sub]
  have hsin_sum : ∑ c ∈ Finset.Ico 1 q₀, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) =
      2 * ∑ c ∈ Finset.Icc 1 m, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
    rw [hsplit_ico, Finset.sum_union hdisj, hsymm, two_mul]
  have hconcave : ∑ c ∈ Finset.Icc 1 m, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) ≤
      ((q₀ : ℝ) / 2) * ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    simp only [Finset.mem_Icc] at hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx0 : 0 ≤ Real.pi * (c : ℝ) / (q₀ : ℝ) := by positivity
    have hx_le : Real.pi * (c : ℝ) / (q₀ : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
      have h2c : 2 * (c : ℝ) ≤ (q₀ : ℝ) := by
        exact_mod_cast (show 2 * c ≤ q₀ by omega)
      nlinarith [Real.pi_pos]
    have hsin_ge : 2 * (c : ℝ) / (q₀ : ℝ) ≤ Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := by
      have hml := Real.mul_le_sin hx0 hx_le
      have hsimp : 2 / Real.pi * (Real.pi * (c : ℝ) / (q₀ : ℝ)) = 2 * (c : ℝ) / (q₀ : ℝ) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hpos_lhs : 0 < 2 * (c : ℝ) / (q₀ : ℝ) := by positivity
    have hinv_le : 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) ≤
        1 / (2 * (c : ℝ) / (q₀ : ℝ)) :=
      one_div_le_one_div_of_le hpos_lhs hsin_ge
    have hrhs : 1 / (2 * (c : ℝ) / (q₀ : ℝ)) = (q₀ : ℝ) / 2 * ((1 : ℝ) / (c : ℝ)) := by
      field_simp [hq_pos.ne', hc_pos.ne']
    linarith
  -- Step 4: Harmonic sum bound and final log bound
  have hharm : ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hbound := (harmonic_and_power_sum_bounds.1 (m : ℝ) h1m).2
    rwa [Nat.floor_natCast] at hbound
  have hlog_m : Real.log (m : ℝ) ≤ Real.log (q₀ : ℝ) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
    exact_mod_cast (show m ≤ q₀ by omega)
  have hone_le_log : (1 : ℝ) ≤ Real.log (q₀ : ℝ) := by
    rw [Real.le_log_iff_exp_le hq_pos]
    have h7 : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    linarith [Real.exp_one_lt_d9]
  -- Combine all bounds
  have hsqrt_id : (Real.sqrt (q₀ : ℝ))⁻¹ * (2 * ((q₀ : ℝ) / 2)) = Real.sqrt (q₀ : ℝ) := by
    have hsq_eq : Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ) = (q₀ : ℝ) :=
      Real.mul_self_sqrt hq_pos.le
    field_simp [hsqrt_pos.ne']
    linarith
  calc ‖∑ r ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ψ₀ (r : ZMod q₀)‖
      ≤ (Real.sqrt (q₀ : ℝ))⁻¹ *
          ∑ c ∈ Finset.Ico 1 q₀, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ)) := hstep2
    _ = (Real.sqrt (q₀ : ℝ))⁻¹ *
          (2 * ∑ c ∈ Finset.Icc 1 m, 1 / Real.sin (Real.pi * (c : ℝ) / (q₀ : ℝ))) := by
        rw [hsin_sum]
    _ ≤ (Real.sqrt (q₀ : ℝ))⁻¹ *
          (2 * (((q₀ : ℝ) / 2) * ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ))) := by
        gcongr
    _ = ((Real.sqrt (q₀ : ℝ))⁻¹ * (2 * ((q₀ : ℝ) / 2))) *
          ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ) := by ring
    _ = Real.sqrt (q₀ : ℝ) * ∑ c ∈ Finset.Icc 1 m, (1 : ℝ) / (c : ℝ) := by
        rw [hsqrt_id]
    _ ≤ Real.sqrt (q₀ : ℝ) * (1 + Real.log (m : ℝ)) := by gcongr
    _ ≤ Real.sqrt (q₀ : ℝ) * (2 * Real.log (q₀ : ℝ)) := by
        gcongr; linarith
    _ = 2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ) := by ring

end Cl3SecondMoment
end
