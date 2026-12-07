/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/Broad/DescendantProfile.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/Broad/DescendantProfile.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/DescendantProfile.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/DescendantProfile.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad.DescendantBudget

/-! # Scale form of the original descendant count -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad

open MeasureTheory Set
open scoped ENNReal

/-- The three powers of the time ratio in the descendant count are exact;
the remaining power is the original profile increment. -/
theorem isotropic_packet_floor_ratio {N κ h₀ h₁ : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) (hh₀ : 0 < h₀) (hh₁ : 0 < h₁)
    (f₀ f₁ n₀ n₁ e : ℝ) :
    ((κ * N ^ (-f₀) / h₀) * (N ^ (-(n₀ - e)) / h₀ ^ 2)) /
      ((N ^ (-f₁) / (h₁ * κ)) * (N ^ (-(n₁ + e)) / h₁ ^ 2)) =
        κ ^ 2 * N ^ ((f₁ - f₀) + (n₁ - n₀) + 2 * e) * (h₁ / h₀) ^ 3 := by
  have hpow (t : ℝ) : N ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN t)
  rw [show (f₁ - f₀) + (n₁ - n₀) + 2 * e =
    (f₁ - f₀) + (n₁ - n₀) + e + e by ring]
  simp only [Real.rpow_neg hN.le, Real.rpow_sub hN, Real.rpow_add hN]
  field_simp [hpow, hκ.ne', hh₀.ne', hh₁.ne']

section Path

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → Measure Line} {E : Fin W → Set Event} {B : Fin W → ℝ}
    {f : ℝ → ℝ} {κ₁ : ℝ} {m : ℕ} {s : ℕ → ℝ} {δ₀ : ℝ}
    {Mp Dp : ℕ} {σ : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {κ : ℝ} {C : ℕ} {lev : Fin C → ℕ} {par : Fin C → Fin C}
    {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {c u : Fin C → EuclideanSpace ℝ (Fin 2)}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → MvPolynomial (Fin 4) ℝ}
    {A : Fin C → Set Line} {F : Fin C → Set Event}
    {lst : ℕ → Fin W → BaseObservation → Finset (Fin C)}
    (hp : path Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ
      C lev par γ j c u Q R A F lst)

include hp

/-- Exact scale form of the actual descendant count, with the supplied
profile and determinant-width increments retained. -/
theorem path_descendant_count_le (hNk : 0 < Nk) (a : Fin C) (n : ℕ) :
    ((Finset.univ.filter (fun b => lev b = lev a + n ∧ par^[n] b = a)).card : ℝ) ≤
      κ ^ 2 * Nk ^ ((f (r (lev a + n)) - f (r (lev a))) +
        (nw (lev a + n) - nw (lev a)) + 2 * (δ₀ * L)) *
          ((2 : ℝ) ^ T (lev a + n) / (2 : ℝ) ^ T (lev a)) ^ 3 := by
  classical
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hp.1
  have hfour (i : ℕ) : (4 : ℝ) ^ T i = ((2 : ℝ) ^ T i) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ T i := by norm_num
      _ = _ := pow_right_comm _ _ _
  have hcount := path_descendant_count_budget hp hNk a n
  have hfloor : 0 < (Nk ^ (-f (r (lev a + n))) / ((2 : ℝ) ^ T (lev a + n) * κ)) *
      (Nk ^ (-(nw (lev a + n) + δ₀ * L)) / (4 : ℝ) ^ T (lev a + n)) := by positivity
  have hdiv := (le_div_iff₀ hfloor).mpr hcount
  simp only [hfour] at hdiv
  rw [isotropic_packet_floor_ratio hNk hκ (by positivity) (by positivity)] at hdiv
  exact hdiv

/-- The near-affine source profile and the frozen zero-width path lose
only six tolerance errors in the descendant count. -/
theorem path_descendant_count_from_profile (hNk : 1 ≤ Nk) (a : Fin C) (n : ℕ)
    (hn : lev a + n < m) {d₁ f₀ : ℝ}
    (hold : |f (r (lev a)) - f₀ - d₁ * r (lev a)| ≤ δ₀ * L)
    (hfine : |f (r (lev a + n)) - f₀ - d₁ * r (lev a + n)| ≤ δ₀ * L) :
    ((Finset.univ.filter (fun b => lev b = lev a + n ∧ par^[n] b = a)).card : ℝ) ≤
      κ ^ 2 * Nk ^ (d₁ * (r (lev a + n) - r (lev a)) + 6 * (δ₀ * L)) *
        ((2 : ℝ) ^ T (lev a + n) / (2 : ℝ) ^ T (lev a)) ^ 3 := by
  classical
  have hpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hNk
  have ha : lev a < m := by omega
  obtain ⟨_, _, _, _, hwa, _⟩ := hp.2.2.2.2.1 (lev a) ha
  obtain ⟨_, _, _, _, hwn, _⟩ := hp.2.2.2.2.1 (lev a + n) hn
  simp only [zero_mul, sub_zero] at hwa hwn
  have hexp : (f (r (lev a + n)) - f (r (lev a))) +
      (nw (lev a + n) - nw (lev a)) + 2 * (δ₀ * L) ≤
        d₁ * (r (lev a + n) - r (lev a)) + 6 * (δ₀ * L) := by
    rcases abs_le.mp hold with ⟨h₀, h₁⟩
    rcases abs_le.mp hfine with ⟨h₂, h₃⟩
    rcases abs_le.mp hwa with ⟨h₄, h₅⟩
    rcases abs_le.mp hwn with ⟨h₆, h₇⟩
    nlinarith
  refine (path_descendant_count_le hp hpos a n).trans ?_
  gcongr

/-- In grid coordinates the actual descendant count has exponent
`3 * κ₁ + d₁`, with only fourteen of the supplied tolerance errors. -/
theorem path_descendant_grid_count (hNk : 1 ≤ Nk) (a : Fin C) (n : ℕ)
    (hn : lev a + n < m) {d₁ f₀ : ℝ} (hd₁ : 0 ≤ d₁) (hd₁' : d₁ ≤ 1)
    (hold : |f (r (lev a)) - f₀ - d₁ * r (lev a)| ≤ δ₀ * L)
    (hfine : |f (r (lev a + n)) - f₀ - d₁ * r (lev a + n)| ≤ δ₀ * L) :
    ((Finset.univ.filter (fun b => lev b = lev a + n ∧ par^[n] b = a)).card : ℝ) ≤
      κ ^ 2 * Nk ^ (((d₁ + 3 * κ₁) * (s (lev a + n) - s (lev a)) + 14 * δ₀) * L) := by
  classical
  have hpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hNk
  have ha : lev a < m := by omega
  obtain ⟨hra, _, hta, _, _, _⟩ := hp.2.2.2.2.1 (lev a) ha
  obtain ⟨hrn, _, _, htn, _, _⟩ := hp.2.2.2.2.1 (lev a + n) hn
  have he : 0 ≤ δ₀ * L := (abs_nonneg _).trans hra
  have hr : r (lev a + n) - r (lev a) ≤
      (s (lev a + n) - s (lev a)) * L + 2 * (δ₀ * L) := by
    rcases abs_le.mp hra with ⟨h₀, h₁⟩
    rcases abs_le.mp hrn with ⟨h₂, h₃⟩
    linarith
  have hf : d₁ * (r (lev a + n) - r (lev a)) + 6 * (δ₀ * L) ≤
      d₁ * (s (lev a + n) - s (lev a)) * L + 8 * (δ₀ * L) := by
    have hmul := mul_le_mul_of_nonneg_left hr hd₁
    have herror := mul_nonneg (sub_nonneg.mpr hd₁') he
    nlinarith
  have ht : (2 : ℝ) ^ T (lev a + n) / (2 : ℝ) ^ T (lev a) ≤
      Nk ^ ((κ₁ * (s (lev a + n) - s (lev a)) + 2 * δ₀) * L) := by
    calc
      _ ≤ Nk ^ ((κ₁ * s (lev a + n) + δ₀) * L) /
          Nk ^ ((κ₁ * s (lev a) - δ₀) * L) := by gcongr
      _ = _ := by
        rw [← Real.rpow_sub hpos]
        congr 1
        ring
  have hcube : (Nk ^ ((κ₁ * (s (lev a + n) - s (lev a)) + 2 * δ₀) * L)) ^ 3 =
      Nk ^ (3 * ((κ₁ * (s (lev a + n) - s (lev a)) + 2 * δ₀) * L)) := by
    rw [pow_succ, pow_two, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring
  calc
    _ ≤ κ ^ 2 * Nk ^ (d₁ * (r (lev a + n) - r (lev a)) + 6 * (δ₀ * L)) *
        ((2 : ℝ) ^ T (lev a + n) / (2 : ℝ) ^ T (lev a)) ^ 3 :=
      path_descendant_count_from_profile hp hNk a n hn hold hfine
    _ ≤ κ ^ 2 * Nk ^ (d₁ * (s (lev a + n) - s (lev a)) * L + 8 * (δ₀ * L)) *
        (Nk ^ ((κ₁ * (s (lev a + n) - s (lev a)) + 2 * δ₀) * L)) ^ 3 := by gcongr
    _ = _ := by
      rw [hcube, mul_assoc, ← Real.rpow_add hpos]
      congr 2
      ring

end Path

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Broad
