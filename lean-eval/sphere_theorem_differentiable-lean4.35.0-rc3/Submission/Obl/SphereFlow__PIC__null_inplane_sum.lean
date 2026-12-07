import Submission.Obl.SphereFlow__PIC__null_inplane_sum.Restriction
import Submission.Obl.SphereFlow__PIC__null_inplane_sum.Variation
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC.null_inplane_sum`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC__null_inplane_sum`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC__null_inplane_sum/`
belong to this obligation.
-/

open Submission.Obl.SphereFlow__PIC__null_inplane_sum
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

theorem Submission.SphereFlow.PIC.null_inplane_sum : ∀ (n : ℕ) (hn : 4 ≤ n) (R : Fin n → Fin n → Fin n → Fin n → ℝ), ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) → (∀ e : Fin 4 → Fin n → ℝ, (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → 0 ≤ ((∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) → (R (Fin.castLE hn 0) (Fin.castLE hn 2) (Fin.castLE hn 0) (Fin.castLE hn 2) + R (Fin.castLE hn 0) (Fin.castLE hn 3) (Fin.castLE hn 0) (Fin.castLE hn 3) + R (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 1) (Fin.castLE hn 2) + R (Fin.castLE hn 1) (Fin.castLE hn 3) (Fin.castLE hn 1) (Fin.castLE hn 3) - 2 * R (Fin.castLE hn 0) (Fin.castLE hn 1) (Fin.castLE hn 2) (Fin.castLE hn 3)) = 0 → (∑ p ∈ (Finset.univ.filter (fun p : Fin n => p.val < 4)), ∑ q ∈ (Finset.univ.filter (fun p : Fin n => p.val < 4)), ((R (Fin.castLE hn 0) p (Fin.castLE hn 0) q + R (Fin.castLE hn 1) p (Fin.castLE hn 1) q) * (R (Fin.castLE hn 2) p (Fin.castLE hn 2) q + R (Fin.castLE hn 3) p (Fin.castLE hn 3) q) - R (Fin.castLE hn 0) (Fin.castLE hn 1) p q * R (Fin.castLE hn 2) (Fin.castLE hn 3) p q - (R (Fin.castLE hn 0) p (Fin.castLE hn 2) q + R (Fin.castLE hn 1) p (Fin.castLE hn 3) q) * (R (Fin.castLE hn 2) p (Fin.castLE hn 0) q + R (Fin.castLE hn 3) p (Fin.castLE hn 1) q) - (R (Fin.castLE hn 0) p (Fin.castLE hn 3) q - R (Fin.castLE hn 1) p (Fin.castLE hn 2) q) * (R (Fin.castLE hn 3) p (Fin.castLE hn 0) q - R (Fin.castLE hn 2) p (Fin.castLE hn 1) q))) = 0 := by
  intro n hn R hR hpic hzero
  let S := restrict hn R
  have hS : Algebraic S := restrict_algebraic hn R hR
  have hSP : PIC S := restrict_pic hn R hpic
  have hSZ : standard S = 0 := hzero
  have hsum : (∑ p, ∑ q, residual S p q) = 0 := by
    rw [residual_identity hS, hSZ, first_eq_zero hS hSP hSZ, second_eq_zero hS hSP hSZ]
    ring
  simp_rw [sum_head hn]
  exact hsum
