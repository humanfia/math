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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma contDiffOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) U := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn hle
  have happ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderivWithin ℝ f U x (1 : ℝ)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd
  refine happ.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hU hx]
  rfl

private lemma contDiffOn_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiffOn_deriv_of_isOpen hU (contDiffOn_iteratedDeriv hU hf k)

private lemma differentiableAt_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    DifferentiableAt ℝ (iteratedDeriv k f) t :=
  ((contDiffOn_iteratedDeriv hU hf k).differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds ht)

private lemma eventuallyEq_iteratedDeriv {f g : ℝ → ℝ} :
    ∀ (n : ℕ) {t : ℝ}, f =ᶠ[nhds t] g → iteratedDeriv n f t = iteratedDeriv n g t
  | 0, _, h => by simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | n + 1, t, h => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n f =ᶠ[nhds t] iteratedDeriv n g :=
      h.eventuallyEq_nhds.mono fun _ hy => eventuallyEq_iteratedDeriv n hy
    exact heq.deriv_eq

private lemma iteratedDeriv_const_mul_on {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℝ) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ U → iteratedDeriv n (fun y => c * f y) t = c * iteratedDeriv n f t
  | 0, _, _ => by simp
  | n + 1, t, ht => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y => c * f y) =ᶠ[nhds t]
        fun y => c * iteratedDeriv n f y :=
      Filter.eventually_of_mem (hU.mem_nhds ht)
        (fun _ hy => iteratedDeriv_const_mul_on hU hf c n hy)
    rw [heq.deriv_eq, deriv_const_mul c (differentiableAt_iteratedDeriv hU hf n ht)]

private lemma leibniz_sum_step (n : ℕ) (a b : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (a (k + 1) * b (n - k) + a k * b (n - k + 1)) =
    ∑ k ∈ Finset.range (n + 2),
      (Nat.choose (n + 1) k : ℝ) * a k * b (n + 1 - k) := by
  have hlhs :
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (a (k + 1) * b (n - k) + a k * b (n - k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a (k + 1) * b (n - k)) +
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a k * b (n - k + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs :
      ∑ k ∈ Finset.range (n + 2), (Nat.choose (n + 1) k : ℝ) * a k * b (n + 1 - k) =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a (k + 1) * b (n - k)) +
      ((∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℝ) * a (k + 1) * b (n - k)) +
        a 0 * b (n + 1)) := by
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * a (k + 1) * b (n + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a (k + 1) * b (n - k)) +
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℝ) * a (k + 1) * b (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsplit]
    simp [add_assoc]
  have htail :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a k * b (n - k + 1) =
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℝ) * a (k + 1) * b (n - k)) +
        a 0 * b (n + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [show n - (k + 1) + 1 = n - k by omega]
  rw [hlhs, hrhs, htail]

private lemma iteratedDeriv_mul_on {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ U →
      iteratedDeriv n (f * g) t =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t
  | 0, _, _ => by simp
  | n + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (f * g) =ᶠ[nhds t]
        fun y => ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f y * iteratedDeriv (n - k) g y :=
      Filter.eventually_of_mem (hU.mem_nhds ht)
        (fun _ hy => iteratedDeriv_mul_on hU hf hg n hy)
    rw [heq.deriv_eq]
    have hdiff : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y => (Nat.choose n k : ℝ) * iteratedDeriv k f y * iteratedDeriv (n - k) g y)
          ((Nat.choose n k : ℝ) *
            (iteratedDeriv (k + 1) f t * iteratedDeriv (n - k) g t +
              iteratedDeriv k f t * iteratedDeriv (n - k + 1) g t)) t := by
      intro k _
      have hdf : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv hU hf k ht).hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv (n - k) g) (iteratedDeriv (n - k + 1) g t) t := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv hU hg (n - k) ht).hasDerivAt
      exact ((hdf.mul hdg).const_mul (Nat.choose n k : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp only [Pi.mul_apply, mul_assoc])
    rw [(HasDerivAt.fun_sum hdiff).deriv]
    exact leibniz_sum_step n (fun k => iteratedDeriv k f t) (fun k => iteratedDeriv k g t)

private lemma leibniz_bound (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (M : ℝ) (hM : 0 < M)
    (Cf Cg : ℕ → ℝ) (hCf : ∀ k : ℕ, 0 ≤ Cf k) (_hCg : ∀ k : ℕ, 0 ≤ Cg k)
    (f g : ℝ → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hfb : ∀ t ∈ U, ∀ k ≤ n, |iteratedDeriv k f t| ≤ Cf k * M ^ k)
    (hgb : ∀ t ∈ U, ∀ k ≤ n, |iteratedDeriv k g t| ≤ Cg k * M ^ k)
    (t : ℝ) (ht : t ∈ U) :
    |iteratedDeriv n (f * g) t| ≤
      (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * Cf k * Cg (n - k)) * M ^ n := by
  rw [iteratedDeriv_mul_on hU hf hg n ht, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : |iteratedDeriv k f t| ≤ Cf k * M ^ k := hfb t ht k hkn
  have h2 : |iteratedDeriv (n - k) g t| ≤ Cg (n - k) * M ^ (n - k) :=
    hgb t ht (n - k) (Nat.sub_le n k)
  have hpow : M ^ k * M ^ (n - k) = M ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hchoose : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have hCfM : 0 ≤ Cf k * M ^ k := mul_nonneg (hCf k) (pow_nonneg hM.le k)
  calc
    |(Nat.choose n k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t|
        = (Nat.choose n k : ℝ) * |iteratedDeriv k f t| * |iteratedDeriv (n - k) g t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hchoose]
    _ ≤ (Nat.choose n k : ℝ) * (Cf k * M ^ k) * (Cg (n - k) * M ^ (n - k)) := by gcongr
    _ = (Nat.choose n k : ℝ) * Cf k * Cg (n - k) * (M ^ k * M ^ (n - k)) := by ring
    _ = (Nat.choose n k : ℝ) * Cf k * Cg (n - k) * M ^ n := by rw [hpow]

private def chainConst (Cg : ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, C =>
    ∑ r : Fin (n + 1),
      (Nat.choose n r.1 : ℝ) *
        (if r.1 = 0 then C 1 else chainConst Cg r.1 (fun j => C (j + 1))) *
        Cg (n - r.1 + 1)
termination_by n _ => n
decreasing_by exact r.2

private lemma chainConst_nonneg (Cg : ℕ → ℝ) (hCg : ∀ k : ℕ, 0 ≤ Cg k) :
    ∀ (n : ℕ) (C : ℕ → ℝ), (∀ k : ℕ, 0 ≤ C k) → 0 ≤ chainConst Cg n C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hC
    cases n with
    | zero => simp [chainConst]
    | succ m =>
      rw [chainConst]
      refine Finset.sum_nonneg fun r _ => ?_
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (hCg _)
      split_ifs
      · exact hC 1
      · exact ih r.1 r.2 (fun j => C (j + 1)) (fun j => hC (j + 1))

private lemma chain_bound (Cg : ℕ → ℝ) (hCg : ∀ k : ℕ, 0 ≤ Cg k) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (Cf : ℕ → ℝ), (∀ k : ℕ, 0 ≤ Cf k) →
      ∀ (U V : Set ℝ), IsOpen U → IsOpen V →
      ∀ (f g : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f V → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      Set.MapsTo g U V →
      ∀ (A M : ℝ), 1 ≤ A → 0 < M →
      (∀ y ∈ V, ∀ j : ℕ, 1 ≤ j → j ≤ n → |iteratedDeriv j f y| ≤ Cf j * A ^ j) →
      (∀ t ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ n → |iteratedDeriv k g t| ≤ Cg k * M ^ k) →
      ∀ t ∈ U, |iteratedDeriv n (f ∘ g) t| ≤ chainConst Cg n Cf * (A * M) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn Cf hCf U V hU hV f g hf hg hmaps A M hA hM hfb hgb t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hApos : 0 < A := by linarith
    have hAMpos : 0 < A * M := mul_pos hApos hM
    let f₁ : ℝ → ℝ := fun y => A⁻¹ * deriv f y
    let g₁ : ℝ → ℝ := fun s => M⁻¹ * deriv g s
    have hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ V :=
      contDiffOn_const.mul (contDiffOn_deriv_of_isOpen hV hf)
    have hg₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ U :=
      contDiffOn_const.mul (contDiffOn_deriv_of_isOpen hU hg)
    have hf₁g : ContDiffOn ℝ (⊤ : ℕ∞) (f₁ ∘ g) U := hf₁.comp hg hmaps
    have hderiv_eq : ∀ s ∈ U, deriv (f ∘ g) s = (A * M) * ((f₁ ∘ g) * g₁) s := by
      intro s hs
      have hdg : DifferentiableAt ℝ g s :=
        (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hs)
      have hdf : DifferentiableAt ℝ f (g s) :=
        (hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hmaps hs))
      have hcomp : HasDerivAt (f ∘ g) (deriv f (g s) * deriv g s) s :=
        hdf.hasDerivAt.comp s hdg.hasDerivAt
      rw [hcomp.deriv]
      simp only [Pi.mul_apply, Function.comp_apply, f₁, g₁]
      calc
        deriv f (g s) * deriv g s
            = (A * A⁻¹) * deriv f (g s) * ((M * M⁻¹) * deriv g s) := by
              rw [mul_inv_cancel₀ hApos.ne', mul_inv_cancel₀ hM.ne', one_mul, one_mul]
        _ = A * M * (A⁻¹ * deriv f (g s) * (M⁻¹ * deriv g s)) := by ring
    have hstep : iteratedDeriv (m + 1) (f ∘ g) t =
        (A * M) * iteratedDeriv m ((f₁ ∘ g) * g₁) t := by
      rw [iteratedDeriv_succ']
      have heq : deriv (f ∘ g) =ᶠ[nhds t] fun s => (A * M) * ((f₁ ∘ g) * g₁) s :=
        Filter.eventually_of_mem (hU.mem_nhds ht) hderiv_eq
      rw [eventuallyEq_iteratedDeriv m heq]
      exact iteratedDeriv_const_mul_on hU (hf₁g.mul hg₁) (A * M) m ht
    let D : ℕ → ℝ := fun r => if r = 0 then Cf 1 else chainConst Cg r (fun j => Cf (j + 1))
    have hD_nonneg : ∀ r : ℕ, 0 ≤ D r := by
      intro r
      simp only [D]
      split_ifs
      · exact hCf 1
      · exact chainConst_nonneg Cg hCg r (fun j => Cf (j + 1)) (fun j => hCf (j + 1))
    have hD_bound : ∀ s ∈ U, ∀ r ≤ m, |iteratedDeriv r (f₁ ∘ g) s| ≤ D r * (A * M) ^ r := by
      intro s hs r hrm
      by_cases hr : r = 0
      · subst hr
        simp only [D, ↓reduceIte, pow_zero, mul_one, iteratedDeriv_zero, Function.comp_apply, f₁]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hApos)]
        have h1 : |deriv f (g s)| ≤ Cf 1 * A ^ 1 := by
          simpa [iteratedDeriv_one] using hfb (g s) (hmaps hs) 1 le_rfl (by omega)
        calc
          A⁻¹ * |deriv f (g s)| ≤ A⁻¹ * (Cf 1 * A ^ 1) := by gcongr
          _ = Cf 1 * (A * A⁻¹) := by ring
          _ = Cf 1 := by rw [mul_inv_cancel₀ hApos.ne', mul_one]
      · simp only [D, hr, ↓reduceIte]
        refine ih r (by omega) (by omega) (fun j => Cf (j + 1)) (fun j => hCf (j + 1))
          U V hU hV f₁ g hf₁ hg hmaps A M hA hM ?_ ?_ s hs
        · intro y hy j hj1 hjr
          have hfeq : iteratedDeriv j f₁ y = A⁻¹ * iteratedDeriv (j + 1) f y := by
            rw [iteratedDeriv_succ']
            exact iteratedDeriv_const_mul_on hV (contDiffOn_deriv_of_isOpen hV hf) A⁻¹ j hy
          rw [hfeq, abs_mul, abs_of_pos (inv_pos.mpr hApos)]
          have hjb := hfb y hy (j + 1) (by omega) (by omega)
          calc
            A⁻¹ * |iteratedDeriv (j + 1) f y| ≤ A⁻¹ * (Cf (j + 1) * A ^ (j + 1)) := by gcongr
            _ = Cf (j + 1) * A ^ j * (A * A⁻¹) := by rw [pow_succ]; ring
            _ = Cf (j + 1) * A ^ j := by rw [mul_inv_cancel₀ hApos.ne', mul_one]
        · intro u hu k hk1 hkr
          exact hgb u hu k hk1 (by omega)
    let Cg₁ : ℕ → ℝ := fun r => Cg (r + 1)
    have hCg₁_nonneg : ∀ r : ℕ, 0 ≤ Cg₁ r := fun r => hCg (r + 1)
    have hCg₁_bound : ∀ s ∈ U, ∀ r ≤ m, |iteratedDeriv r g₁ s| ≤ Cg₁ r * (A * M) ^ r := by
      intro s hs r hrm
      have hgeq : iteratedDeriv r g₁ s = M⁻¹ * iteratedDeriv (r + 1) g s := by
        rw [iteratedDeriv_succ']
        exact iteratedDeriv_const_mul_on hU (contDiffOn_deriv_of_isOpen hU hg) M⁻¹ r hs
      rw [hgeq, abs_mul, abs_of_pos (inv_pos.mpr hM)]
      have hrb := hgb s hs (r + 1) (by omega) (by omega)
      have hpow : M ^ r ≤ (A * M) ^ r :=
        pow_le_pow_left₀ hM.le (le_mul_of_one_le_left hM.le hA) r
      calc
        M⁻¹ * |iteratedDeriv (r + 1) g s| ≤ M⁻¹ * (Cg (r + 1) * M ^ (r + 1)) := by gcongr
        _ = Cg (r + 1) * M ^ r * (M * M⁻¹) := by rw [pow_succ]; ring
        _ = Cg (r + 1) * M ^ r := by rw [mul_inv_cancel₀ hM.ne', mul_one]
        _ ≤ Cg (r + 1) * (A * M) ^ r := mul_le_mul_of_nonneg_left hpow (hCg (r + 1))
    have hleib := leibniz_bound U hU m (A * M) hAMpos D Cg₁ hD_nonneg hCg₁_nonneg
      (f₁ ∘ g) g₁ hf₁g hg₁ hD_bound hCg₁_bound t ht
    have hsum_eq :
        ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * D r * Cg₁ (m - r) =
          chainConst Cg (m + 1) Cf := by
      rw [chainConst]
      exact (Fin.sum_univ_eq_sum_range
        (fun r => (Nat.choose m r : ℝ) * D r * Cg₁ (m - r)) (m + 1)).symm
    rw [hsum_eq] at hleib
    rw [hstep, abs_mul, abs_of_pos hAMpos]
    calc
      A * M * |iteratedDeriv m ((f₁ ∘ g) * g₁) t|
          ≤ A * M * (chainConst Cg (m + 1) Cf * (A * M) ^ m) := by gcongr
      _ = chainConst Cg (m + 1) Cf * (A * M) ^ (m + 1) := by rw [pow_succ]; ring

private def rpowCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (p - (j : ℝ)) * rpowCoeff p j

private lemma iteratedDeriv_rpow_on_Ioi (p : ℝ) :
    ∀ (j : ℕ) {u : ℝ}, 0 < u →
      iteratedDeriv j (fun y : ℝ => y ^ p) u = rpowCoeff p j * u ^ (p - (j : ℝ))
  | 0, _, _ => by simp [rpowCoeff]
  | j + 1, u, hu => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => y ^ p) =ᶠ[nhds u]
        fun y : ℝ => rpowCoeff p j * y ^ (p - (j : ℝ)) :=
      Filter.eventually_of_mem
        ((show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi).mem_nhds (Set.mem_Ioi.mpr hu))
        (fun _ hy => iteratedDeriv_rpow_on_Ioi p j (Set.mem_Ioi.mp hy))
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => rpowCoeff p j * y ^ (p - (j : ℝ)))
        (rpowCoeff p j * ((p - (j : ℝ)) * u ^ ((p - (j : ℝ)) - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (rpowCoeff p j)
    rw [hd.deriv]
    have hexp : (p - (j : ℝ)) - 1 = p - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, rpowCoeff]
    ring

theorem iteratedDeriv_comp_bound :
    (∀ (U : Set ℝ), IsOpen U →
      ∀ (n : ℕ) (M : ℝ), 0 < M →
      ∀ (Cf Cg : ℕ → ℝ), (∀ k : ℕ, 0 ≤ Cf k) → (∀ k : ℕ, 0 ≤ Cg k) →
      ∀ (f g : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      (∀ t ∈ U, ∀ k ≤ n, |iteratedDeriv k f t| ≤ Cf k * M ^ k) →
      (∀ t ∈ U, ∀ k ≤ n, |iteratedDeriv k g t| ≤ Cg k * M ^ k) →
      ∀ t ∈ U, |iteratedDeriv n (f * g) t| ≤
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * Cf k * Cg (n - k)) * M ^ n) ∧
    (∀ (Cf Cg : ℕ → ℝ), (∀ k : ℕ, 0 ≤ Cf k) → (∀ k : ℕ, 0 ≤ Cg k) →
      ∃ Cfg : ℕ → ℝ, (∀ k : ℕ, 0 ≤ Cfg k) ∧
        ∀ (U V : Set ℝ), IsOpen U → IsOpen V →
        ∀ (f g : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f V → ContDiffOn ℝ (⊤ : ℕ∞) g U →
        Set.MapsTo g U V →
        ∀ (A M : ℝ), 1 ≤ A → 0 < M →
        ∀ (n : ℕ), 1 ≤ n →
        (∀ y ∈ V, ∀ j : ℕ, 1 ≤ j → j ≤ n → |iteratedDeriv j f y| ≤ Cf j * A ^ j) →
        (∀ t ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ n → |iteratedDeriv k g t| ≤ Cg k * M ^ k) →
        ∀ t ∈ U, |iteratedDeriv n (f ∘ g) t| ≤ Cfg n * (A * M) ^ n) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) Real.sqrt (Set.Ioo (1 / 8 : ℝ) 4) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u⁻¹) (Set.Ioi (1 / 16 : ℝ)) ∧
      ∃ K₁ K₂ : ℕ → ℝ,
        (∀ j : ℕ, 0 ≤ K₁ j) ∧
        (∀ j : ℕ, 0 ≤ K₂ j) ∧
        (∀ j : ℕ, ∀ u ∈ Set.Ioo (1 / 8 : ℝ) 4, |iteratedDeriv j Real.sqrt u| ≤ K₁ j) ∧
        (∀ j : ℕ, ∀ u ∈ Set.Ioi (1 / 16 : ℝ), |iteratedDeriv j (fun u : ℝ => u⁻¹) u| ≤ K₂ j)) := by
  refine ⟨leibniz_bound, ?_, ?_, ?_, ?_⟩
  · intro Cf Cg hCf hCg
    refine ⟨fun n => chainConst Cg n Cf, fun n => chainConst_nonneg Cg hCg n Cf hCf, ?_⟩
    intro U V hU hV f g hf hg hmaps A M hA hM n hn hfb hgb t ht
    exact chain_bound Cg hCg n hn Cf hCf U V hU hV f g hf hg hmaps A M hA hM hfb hgb t ht
  · exact contDiffOn_id.sqrt fun u hu => (show (0 : ℝ) < u by linarith [hu.1]).ne'
  · exact contDiffOn_id.inv fun u hu => (show (0 : ℝ) < u by linarith [Set.mem_Ioi.mp hu]).ne'
  · refine ⟨fun j => 2 * |rpowCoeff (1 / 2) j| * 8 ^ j,
      fun j => |rpowCoeff (-1) j| * 16 ^ (j + 1),
      fun _ => by positivity, fun _ => by positivity, ?_, ?_⟩
    · intro j u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hfun : Real.sqrt = fun y : ℝ => y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [hfun, iteratedDeriv_rpow_on_Ioi (1 / 2 : ℝ) j hu0]
      have hsplit : u ^ ((1 / 2 : ℝ) - (j : ℝ)) = Real.sqrt u * (u⁻¹) ^ j := by
        rw [sub_eq_add_neg, Real.rpow_add hu0, ← Real.sqrt_eq_rpow,
          Real.rpow_neg hu0.le, Real.rpow_natCast, inv_pow]
      have hsq : Real.sqrt u ≤ 2 := by
        calc
          Real.sqrt u ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hu.2.le
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hinv : u⁻¹ ≤ 8 := by
        rw [inv_le_comm₀ hu0 (by norm_num : (0 : ℝ) < 8)]
        linarith [hu.1]
      have hinv_pow : (u⁻¹) ^ j ≤ 8 ^ j := pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) hinv j
      rw [hsplit, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg u) (pow_nonneg (inv_nonneg.mpr hu0.le) j))]
      calc
        |rpowCoeff (1 / 2) j| * (Real.sqrt u * (u⁻¹) ^ j)
            ≤ |rpowCoeff (1 / 2) j| * (2 * 8 ^ j) := by gcongr
        _ = 2 * |rpowCoeff (1 / 2) j| * 8 ^ j := by ring
    · intro j u hu
      have hu1 : (1 / 16 : ℝ) < u := Set.mem_Ioi.mp hu
      have hu0 : 0 < u := by linarith
      have hfun : (fun y : ℝ => y⁻¹) = fun y : ℝ => y ^ (-1 : ℝ) :=
        funext fun y => (Real.rpow_neg_one y).symm
      rw [hfun, iteratedDeriv_rpow_on_Ioi (-1 : ℝ) j hu0]
      have hsplit : u ^ ((-1 : ℝ) - (j : ℝ)) = (u⁻¹) ^ (j + 1) := by
        rw [show (-1 : ℝ) - (j : ℝ) = -((j + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hu0.le, Real.rpow_natCast, inv_pow]
      have hinv : u⁻¹ ≤ 16 := by
        rw [inv_le_comm₀ hu0 (by norm_num : (0 : ℝ) < 16)]
        linarith
      have hinv_pow : (u⁻¹) ^ (j + 1) ≤ 16 ^ (j + 1) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) hinv (j + 1)
      rw [hsplit, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hu0.le) (j + 1))]
      exact mul_le_mul_of_nonneg_left hinv_pow (abs_nonneg _)

end Cl3DhN2Lattice
end
