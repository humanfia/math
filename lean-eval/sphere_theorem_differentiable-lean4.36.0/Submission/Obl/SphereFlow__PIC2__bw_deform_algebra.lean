import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.bw_deform_algebra`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__bw_deform_algebra`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__bw_deform_algebra/`
belong to this obligation.
-/

namespace Submission.Obl.SphereFlow__PIC2__bw_deform_algebra

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

lemma deformation_continuous (a b : ℝ) :
    Continuous (deformation (n := n) a b) := by
  have hkn := continuous_kn (n := n)
  have hs := continuous_scal (n := n)
  unfold deformation
  fun_prop

lemma deformation_add (a b : ℝ) (R S : Tensor n) :
    deformation a b (R + S) = deformation a b R + deformation a b S := by
  ext i j k l
  simp only [deformation, kn_add, scal_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma deformation_smul (a b c : ℝ) (R : Tensor n) :
    deformation a b (c • R) = c • deformation a b R := by
  ext i j k l
  simp only [deformation, kn_smul, scal_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma ric_deformation (a b : ℝ) (R : Tensor n) (i j : Fin n) :
    ric (deformation a b R) i j =
      (1 + ((n : ℝ) - 2) * b) * ric R i j +
      (b + 2 * ((n : ℝ) - 1) * (a - b) / (n : ℝ)) * scal R *
        (if i = j then 1 else 0) := by
  simp only [deformation, ric_add, ric_smul, ric_kn, ric_round]
  ring

lemma scal_deformation (hn : (n : ℝ) ≠ 0) (a b : ℝ) (R : Tensor n) :
    scal (deformation a b R) = (1 + 2 * ((n : ℝ) - 1) * a) * scal R := by
  simp only [deformation, scal_add, scal_smul, scal_kn, scal_round]
  field_simp
  ring

lemma deformation_comp (hn : (n : ℝ) ≠ 0) (a b a' b' : ℝ) (R : Tensor n) :
    deformation a' b' (deformation a b R) =
      deformation (a + a' + 2 * ((n : ℝ) - 1) * a * a')
        (b + b' + ((n : ℝ) - 2) * b * b') R := by
  ext i j k l
  simp only [deformation, kn_add, kn_smul, kn_kn, kn_round,
    scal_add, scal_smul, scal_kn, scal_round,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma deformation_round (hn : (n : ℝ) ≠ 0) (a b : ℝ) :
    deformation a b (round n) = (1 + 2 * ((n : ℝ) - 1) * a) • round n := by
  ext i j k l
  simp only [deformation, kn_round, scal_round, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma deformation_zero (R : Tensor n) : deformation 0 0 R = R := by
  simp [deformation]

end Submission.Obl.SphereFlow__PIC2__bw_deform_algebra

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__bw_deform_algebra

theorem Submission.SphereFlow.PIC2.bw_deform_algebra : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (deform : ℝ → ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ)) => (∀ α β : ℝ, Continuous (deform α β)) ∧ (∀ α β : ℝ, ∀ R S : (Fin n → Fin n → Fin n → Fin n → ℝ), deform α β (R + S) = deform α β R + deform α β S) ∧ (∀ α β c : ℝ, ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), deform α β (c • R) = c • deform α β R) ∧ (∀ α β : ℝ, ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), ∀ i j : Fin n, ric (deform α β R) i j = (1 + ((n : ℝ) - 2) * β) * ric R i j + (β + 2 * ((n : ℝ) - 1) * (α - β) / (n : ℝ)) * scal R * (if i = j then 1 else 0)) ∧ (∀ α β : ℝ, ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), scal (deform α β R) = (1 + 2 * ((n : ℝ) - 1) * α) * scal R) ∧ (∀ α β α' β' : ℝ, ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), deform α' β' (deform α β R) = deform (α + α' + 2 * ((n : ℝ) - 1) * α * α') (β + β' + ((n : ℝ) - 2) * β * β') R) ∧ (∀ α β : ℝ, deform α β round = (1 + 2 * ((n : ℝ) - 1) * α) • round) ∧ (∀ α β : ℝ, ∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), alg R → alg (deform α β R)) ∧ (∀ R : (Fin n → Fin n → Fin n → Fin n → ℝ), deform 0 0 R = R)) (fun α β R i j k l => R i j k l + β * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (α - β) * scal R / (n : ℝ)) * round i j k l)) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  change (∀ a b : ℝ, Continuous (deformation (n := n) a b)) ∧
    (∀ a b : ℝ, ∀ R S : Tensor n,
      deformation a b (R + S) = deformation a b R + deformation a b S) ∧
    (∀ a b c : ℝ, ∀ R : Tensor n,
      deformation a b (c • R) = c • deformation a b R) ∧
    (∀ a b : ℝ, ∀ R : Tensor n, ∀ i j : Fin n,
      ric (deformation a b R) i j =
        (1 + ((n : ℝ) - 2) * b) * ric R i j +
        (b + 2 * ((n : ℝ) - 1) * (a - b) / (n : ℝ)) * scal R *
          (if i = j then 1 else 0)) ∧
    (∀ a b : ℝ, ∀ R : Tensor n,
      scal (deformation a b R) = (1 + 2 * ((n : ℝ) - 1) * a) * scal R) ∧
    (∀ a b a' b' : ℝ, ∀ R : Tensor n,
      deformation a' b' (deformation a b R) =
        deformation (a + a' + 2 * ((n : ℝ) - 1) * a * a')
          (b + b' + ((n : ℝ) - 2) * b * b') R) ∧
    (∀ a b : ℝ, deformation a b (round n) =
      (1 + 2 * ((n : ℝ) - 1) * a) • round n) ∧
    (∀ a b : ℝ, ∀ R : Tensor n, Alg R → Alg (deformation a b R)) ∧
    (∀ R : Tensor n, deformation 0 0 R = R)
  exact ⟨deformation_continuous, deformation_add, deformation_smul,
    ric_deformation, scal_deformation hn0, deformation_comp hn0,
    deformation_round hn0, fun a b _ hR => alg_deformation a b hR,
    deformation_zero⟩
