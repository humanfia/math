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

private def padicMvPolyRem {p : ℕ} [Fact p.Prime] {d : ℕ}
    (f : MvPolynomial (Fin d) (PadicInt p)) (x₀ h : Fin d → PadicInt p) : PadicInt p :=
  MvPolynomial.eval (x₀ + h) f - MvPolynomial.eval x₀ f -
    ∑ j : Fin d, MvPolynomial.eval x₀ (MvPolynomial.pderiv j f) * h j

private lemma padic_mvPolynomial_eval_lipschitz (p : ℕ) [Fact p.Prime] (d : ℕ)
    (f : MvPolynomial (Fin d) (PadicInt p)) (a b : Fin d → PadicInt p) :
    ‖MvPolynomial.eval a f - MvPolynomial.eval b f‖ ≤ ‖a - b‖ := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp
  | add f g hf hg =>
    have hsplit : MvPolynomial.eval a (f + g) - MvPolynomial.eval b (f + g) =
        (MvPolynomial.eval a f - MvPolynomial.eval b f) +
          (MvPolynomial.eval a g - MvPolynomial.eval b g) := by
      simp only [map_add]
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
  | mul_X f k hf =>
    have hsplit : MvPolynomial.eval a (f * MvPolynomial.X k) -
        MvPolynomial.eval b (f * MvPolynomial.X k) =
        (MvPolynomial.eval a f - MvPolynomial.eval b f) * a k +
          MvPolynomial.eval b f * (a k - b k) := by
      simp only [map_mul, MvPolynomial.eval_X]
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(MvPolynomial.eval a f - MvPolynomial.eval b f) * a k‖
          ≤ ‖MvPolynomial.eval a f - MvPolynomial.eval b f‖ * ‖a k‖ := norm_mul_le _ _
        _ ≤ ‖a - b‖ * 1 :=
            mul_le_mul hf (PadicInt.norm_le_one (a k)) (norm_nonneg _) (norm_nonneg _)
        _ = ‖a - b‖ := mul_one _
    · calc ‖MvPolynomial.eval b f * (a k - b k)‖
          ≤ ‖MvPolynomial.eval b f‖ * ‖a k - b k‖ := norm_mul_le _ _
        _ ≤ 1 * ‖a - b‖ :=
            mul_le_mul (PadicInt.norm_le_one _)
              (by simpa only [Pi.sub_apply] using norm_le_pi_norm (a - b) k)
              (norm_nonneg _) zero_le_one
        _ = ‖a - b‖ := one_mul _

private lemma padic_mvPolynomial_rem_lipschitz (p : ℕ) [Fact p.Prime] (d : ℕ)
    (f : MvPolynomial (Fin d) (PadicInt p)) (x₀ h₁ h₂ : Fin d → PadicInt p) :
    ‖padicMvPolyRem f x₀ h₁ - padicMvPolyRem f x₀ h₂‖ ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ := by
  have hM_nonneg : 0 ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ :=
    mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _)
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h0 : ∀ h, padicMvPolyRem (MvPolynomial.C c) x₀ h = 0 := by
      intro h
      simp [padicMvPolyRem]
    rw [h0 h₁, h0 h₂, sub_self, norm_zero]
    exact hM_nonneg
  | add f g hf hg =>
    have hadd : ∀ h, padicMvPolyRem (f + g) x₀ h =
        padicMvPolyRem f x₀ h + padicMvPolyRem g x₀ h := by
      intro h
      simp only [padicMvPolyRem, map_add, add_mul, Finset.sum_add_distrib]
      ring
    have hsplit : padicMvPolyRem (f + g) x₀ h₁ - padicMvPolyRem (f + g) x₀ h₂ =
        (padicMvPolyRem f x₀ h₁ - padicMvPolyRem f x₀ h₂) +
          (padicMvPolyRem g x₀ h₁ - padicMvPolyRem g x₀ h₂) := by
      rw [hadd h₁, hadd h₂]
      ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
  | mul_X f k hf =>
    have hmul : ∀ h, padicMvPolyRem (f * MvPolynomial.X k) x₀ h =
        padicMvPolyRem f x₀ h * x₀ k +
          (MvPolynomial.eval (x₀ + h) f - MvPolynomial.eval x₀ f) * h k := by
      intro h
      have hsumX : ∑ j : Fin d,
          MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.X k)) * h j = h k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [MvPolynomial.pderiv_X_of_ne hjk.symm]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      have hlin : ∑ j : Fin d,
          MvPolynomial.eval x₀ (MvPolynomial.pderiv j (f * MvPolynomial.X k)) * h j =
          (∑ j : Fin d, MvPolynomial.eval x₀ (MvPolynomial.pderiv j f) * h j) * x₀ k +
            MvPolynomial.eval x₀ f * h k := by
        have hterm : ∀ j : Fin d,
            MvPolynomial.eval x₀ (MvPolynomial.pderiv j (f * MvPolynomial.X k)) * h j =
            (MvPolynomial.eval x₀ (MvPolynomial.pderiv j f) * h j) * x₀ k +
              MvPolynomial.eval x₀ f *
                (MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.X k)) * h j) := by
          intro j
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
            MvPolynomial.eval_X]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsumX]
      simp only [padicMvPolyRem, map_mul, MvPolynomial.eval_X, Pi.add_apply, hlin]
      ring
    have hsplit : padicMvPolyRem (f * MvPolynomial.X k) x₀ h₁ -
        padicMvPolyRem (f * MvPolynomial.X k) x₀ h₂ =
        (padicMvPolyRem f x₀ h₁ - padicMvPolyRem f x₀ h₂) * x₀ k +
          ((MvPolynomial.eval (x₀ + h₁) f - MvPolynomial.eval (x₀ + h₂) f) * h₁ k +
            (MvPolynomial.eval (x₀ + h₂) f - MvPolynomial.eval x₀ f) * (h₁ k - h₂ k)) := by
      rw [hmul h₁, hmul h₂]
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(padicMvPolyRem f x₀ h₁ - padicMvPolyRem f x₀ h₂) * x₀ k‖
          ≤ ‖padicMvPolyRem f x₀ h₁ - padicMvPolyRem f x₀ h₂‖ * ‖x₀ k‖ := norm_mul_le _ _
        _ ≤ (max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖) * 1 :=
            mul_le_mul hf (PadicInt.norm_le_one (x₀ k)) (norm_nonneg _) hM_nonneg
        _ = max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ := mul_one _
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · calc ‖(MvPolynomial.eval (x₀ + h₁) f - MvPolynomial.eval (x₀ + h₂) f) * h₁ k‖
            ≤ ‖MvPolynomial.eval (x₀ + h₁) f - MvPolynomial.eval (x₀ + h₂) f‖ * ‖h₁ k‖ :=
              norm_mul_le _ _
          _ ≤ ‖(x₀ + h₁) - (x₀ + h₂)‖ * ‖h₁‖ :=
              mul_le_mul (padic_mvPolynomial_eval_lipschitz p d f (x₀ + h₁) (x₀ + h₂))
                (norm_le_pi_norm h₁ k) (norm_nonneg _) (norm_nonneg _)
          _ = ‖h₁‖ * ‖h₁ - h₂‖ := by
              rw [add_sub_add_left_eq_sub, mul_comm]
          _ ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · calc ‖(MvPolynomial.eval (x₀ + h₂) f - MvPolynomial.eval x₀ f) * (h₁ k - h₂ k)‖
            ≤ ‖MvPolynomial.eval (x₀ + h₂) f - MvPolynomial.eval x₀ f‖ * ‖h₁ k - h₂ k‖ :=
              norm_mul_le _ _
          _ ≤ ‖(x₀ + h₂) - x₀‖ * ‖h₁ - h₂‖ :=
              mul_le_mul (padic_mvPolynomial_eval_lipschitz p d f (x₀ + h₂) x₀)
                (by simpa only [Pi.sub_apply] using norm_le_pi_norm (h₁ - h₂) k)
                (norm_nonneg _) (norm_nonneg _)
          _ = ‖h₂‖ * ‖h₁ - h₂‖ := by
              rw [add_sub_cancel_left]
          _ ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem padic_mvPolynomial_taylor (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 1 ≤ d)
    (P : Fin d → MvPolynomial (Fin d) (PadicInt p))
    (x₀ : Fin d → PadicInt p) :
    (∃ R : (Fin d → PadicInt p) → (Fin d → PadicInt p),
      (∀ h : Fin d → PadicInt p,
        (fun (i : Fin d) => MvPolynomial.eval (x₀ + h) (P i)) =
          (fun (i : Fin d) => MvPolynomial.eval x₀ (P i)) +
            Matrix.mulVec
              (Matrix.of (fun (i j : Fin d) =>
                MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i))))
              h +
            R h) ∧
      R 0 = 0 ∧
      (∀ h₁ h₂ : Fin d → PadicInt p,
        ‖R h₁ - R h₂‖ ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖)) ∧
    (∀ (r : ℕ) (x : Fin d → PadicInt p),
      (∀ i : Fin d, (p : PadicInt p) ^ r ∣ x i - x₀ i) →
      (p : PadicInt p) ^ r ∣
        Matrix.det
          (Matrix.of (fun (i j : Fin d) =>
            MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))) -
        Matrix.det
          (Matrix.of (fun (i j : Fin d) =>
            MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i))))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun h i => padicMvPolyRem (P i) x₀ h, ?_, ?_, ?_⟩
    · intro h
      ext i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, padicMvPolyRem]
      ring
    · ext i
      simp [padicMvPolyRem]
    · intro h₁ h₂
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))]
      intro i
      exact padic_mvPolynomial_rem_lipschitz p d (P i) x₀ h₁ h₂
  · intro r x hx
    let I : Ideal (PadicInt p) := Ideal.span {(p : PadicInt p) ^ r}
    let q : PadicInt p →+* PadicInt p ⧸ I := Ideal.Quotient.mk I
    have heval : ∀ f : MvPolynomial (Fin d) (PadicInt p),
        q (MvPolynomial.eval x f) = q (MvPolynomial.eval x₀ f) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f k hf =>
        simp only [map_mul, MvPolynomial.eval_X, hf]
        congr 1
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hx k))
    rw [← Ideal.mem_span_singleton]
    change _ - _ ∈ I
    rw [← Ideal.Quotient.eq]
    change q _ = q _
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact heval (MvPolynomial.pderiv j (P i))

end Cl3DhN2Lattice
end
