import Submission.Obl.br3_isotropic_uniform_rate_gap.ReplicaEntropy
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport

/-- Every replica has the original one-slope joint law with the common point. -/
theorem replicaLaw_coordinate_expectation {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x)
    (x : P) (j : Fin (r + 1)) (L : V → ℝ) :
    (∑ v : Fin (r + 1) → V, replicaLaw q μ (r + 1) x v * L (v j)) =
      ∑ v, q x v * L v := by
  classical
  by_cases hx : μ x = 0
  · have hz (v : V) : q x v = 0 := by
      apply le_antisymm _ (hq x v)
      calc
        q x v ≤ ∑ w, q x w := single_le_sum (fun w _ => hq x w) (mem_univ v)
        _ = 0 := (hrow x).trans hx
    simp [replicaLaw, hx, hz]
  have hs : (∑ v, q x v / μ x) = 1 := by rw [← sum_div, hrow, div_self hx]
  have hprod : (∑ v : Fin r → V, ∏ k, q x (v k) / μ x) = 1 := by
    rw [← Fintype.prod_sum (fun _k : Fin r => fun v : V => q x v / μ x)]
    simp only [hs, prod_const_one]
  let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) => V) j
  have he := e.sum_comp (fun v => replicaLaw q μ (r + 1) x v * L (v j))
  rw [Fintype.sum_prod_type] at he
  have hterm (a : V) (v : Fin r → V) :
      replicaLaw q μ (r + 1) x (e (a, v)) * L (e (a, v) j) =
        (q x a * L a) * ∏ k, q x (v k) / μ x := by
    change replicaLaw q μ (r + 1) x (j.insertNth a v) *
      L ((j.insertNth a v : Fin (r + 1) → V) j) = _
    rw [replicaLaw, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    field_simp
  simp_rw [hterm] at he
  rw [← he]
  simp_rw [← mul_sum, hprod, mul_one]

/-- Replacing the single slope by any one replica preserves the law of every
finite observation of the point and that slope. -/
theorem replicaLaw_fiberMass_coordinate {P V A : Type*} [Fintype P] [Fintype V]
    [DecidableEq A] (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x)
    (f : P → V → A) (j : Fin (r + 1)) (a : A) :
    fiberMass (Function.uncurry (replicaLaw q μ (r + 1)))
      (fun xv => f xv.1 (xv.2 j)) a =
        fiberMass (Function.uncurry q) (Function.uncurry f) a := by
  unfold fiberMass
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
  apply sum_congr rfl
  intro x hx
  have he := replicaLaw_coordinate_expectation q μ r hq hrow x j
    (fun v => if f x v = a then (1 : ℝ) else 0)
  calc
    _ = ∑ v : Fin (r + 1) → V, replicaLaw q μ (r + 1) x v *
        (if f x (v j) = a then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro v hv
      by_cases h : f x (v j) = a <;> simp [h]
    _ = ∑ v, q x v * (if f x v = a then (1 : ℝ) else 0) := he
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      by_cases h : f x v = a <;> simp [h]

/-- An observation of one point--slope pair has the same entropy when that
slope is taken from the conditional replica sampling. -/
theorem replicaLaw_obs_entropy_coordinate {P V A : Type*} [Fintype P] [Fintype V]
    [DecidableEq A] (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x)
    (f : P → V → A) (j : Fin (r + 1)) :
    Obs.ent (Function.uncurry (replicaLaw q μ (r + 1))) (fun xv => f xv.1 (xv.2 j)) =
      Obs.ent (Function.uncurry q) (Function.uncurry f) := by
  unfold Obs.ent
  simp_rw [replicaLaw_fiberMass_coordinate q μ r hq hrow f j]
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
  apply sum_congr rfl
  intro x hx
  exact replicaLaw_coordinate_expectation q μ r hq hrow x j
    (fun v => -Real.log (fiberMass (Function.uncurry q) (Function.uncurry f) (f x v)))

end Submission.Obl.br3_isotropic_uniform_rate_gap
