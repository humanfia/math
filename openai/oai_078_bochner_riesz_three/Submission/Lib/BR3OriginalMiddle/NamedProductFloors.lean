/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/NamedProductFloors.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω P Θ Q : Type*} [Fintype Ω] [DecidableEq P] [DecidableEq Θ] [DecidableEq Q]

/-- Source domination also controls every retained observation fiber. -/
theorem finiteCore_fiber_domination (p q : Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) {L : ℝ} (hdom : ∀ ω, q ω ≤ L * p ω)
    (A : Finset Ω) (F : Ω → Q) (x : Q) :
    fiberIn q A F x ≤ L * fiberIn p univ F x := by
  apply le_trans (fiberIn_mono hq (subset_univ A) F x)
  unfold fiberIn
  rw [mul_sum]
  exact sum_le_sum (fun ω _ => hdom ω)

/-- A pair comparison against named weights becomes a comparison with
the actual retained marginals. The named weights need not be the
marginals of the freshly selected source. -/
theorem pair_product_of_named_floors (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω)
    (A : Finset Ω) (particle : Ω → P) (label : Ω → Θ)
    (wP : P → ℝ) (wΘ : Θ → ℝ) (hwP : ∀ x, 0 ≤ wP x) (hwΘ : ∀ t, 0 ≤ wΘ t)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hcomp : ∀ x t, fiberIn q univ (fun ω => (particle ω, label ω)) (x, t) ≤
      K * wP x * wΘ t)
    (hfloorP : ∀ x, fiberIn q A particle x = 0 ∨ δ * wP x ≤ fiberIn q A particle x)
    (hfloorΘ : ∀ t, fiberIn q A label t = 0 ∨ δ * wΘ t ≤ fiberIn q A label t)
    (x : P) (t : Θ) :
    fiberIn q A (fun ω => (particle ω, label ω)) (x, t) ≤
      K / δ ^ 2 * fiberIn q A particle x * fiberIn q A label t := by
  by_cases hpos : 0 < fiberIn q A (fun ω => (particle ω, label ω)) (x, t)
  · have hx := hpos.trans_le
      (fiberIn_le_fiberIn_comp hq A (fun ω => (particle ω, label ω)) Prod.fst (x, t))
    have ht := hpos.trans_le
      (fiberIn_le_fiberIn_comp hq A (fun ω => (particle ω, label ω)) Prod.snd (x, t))
    have fx := (hfloorP x).resolve_left hx.ne'
    have ft := (hfloorΘ t).resolve_left ht.ne'
    have hprod : δ ^ 2 * (wP x * wΘ t) ≤ fiberIn q A particle x * fiberIn q A label t := by
      have h := mul_le_mul fx ft (mul_nonneg hδ.le (hwΘ t)) hx.le
      nlinarith only [h]
    calc
      _ ≤ K * wP x * wΘ t := (fiberIn_mono hq (subset_univ A) _ _).trans (hcomp x t)
      _ = K / δ ^ 2 * (δ ^ 2 * (wP x * wΘ t)) := by field_simp
      _ ≤ K / δ ^ 2 * (fiberIn q A particle x * fiberIn q A label t) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  · exact (le_of_not_gt hpos).trans
      (mul_nonneg (mul_nonneg (by positivity) (fiberIn_nonneg hq A particle x))
        (fiberIn_nonneg hq A label t))

/-- A fresh source dominated by an earlier law can be restored to a
group product using floors against the earlier NAMED labelled groups.
The label is counted once, rather than as an independent coordinate. -/
theorem dominated_coord_product_of_named_floors {k : ℕ} (hk : 0 < k)
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (A : Finset Ω) (label : Ω → Θ) (C : Fin k → Ω → Q)
    {L K δ : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hdom : ∀ ω, q ω ≤ L * p ω)
    (hcomp : ∀ t a, fiberIn p univ (fun ω => (label ω, fun j => C j ω)) (t, a) *
        fiberIn p univ label t ^ (k - 1) ≤
      K * ∏ j, fiberIn p univ (fun ω => (label ω, C j ω)) (t, a j))
    (hfloor : ∀ j t a, fiberIn q A (fun ω => (label ω, C j ω)) (t, a) = 0 ∨
      δ * fiberIn p univ (fun ω => (label ω, C j ω)) (t, a) ≤
        fiberIn q A (fun ω => (label ω, C j ω)) (t, a))
    (t : Θ) (a : Fin k → Q) :
    fiberIn q A (fun ω => (label ω, fun j => C j ω)) (t, a) *
        fiberIn q A label t ^ (k - 1) ≤
      (L ^ k * K / δ ^ k) * ∏ j, fiberIn q A (fun ω => (label ω, C j ω)) (t, a j) := by
  by_cases hpos : 0 < fiberIn q A (fun ω => (label ω, fun j => C j ω)) (t, a)
  · have hf (j : Fin k) : δ * fiberIn p univ (fun ω => (label ω, C j ω)) (t, a j) ≤
        fiberIn q A (fun ω => (label ω, C j ω)) (t, a j) := by
      have hle := fiberIn_le_fiberIn_comp hq A (fun ω => (label ω, fun j => C j ω))
        (fun u => (u.1, u.2 j)) (t, a)
      exact (hfloor j t (a j)).resolve_left (hpos.trans_le hle).ne'
    have hprod : δ ^ k * (∏ j, fiberIn p univ (fun ω => (label ω, C j ω)) (t, a j)) ≤
        ∏ j, fiberIn q A (fun ω => (label ω, C j ω)) (t, a j) := by
      rw [← Fin.prod_const k δ, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun j _ => mul_nonneg hδ.le (fiberIn_nonneg hp _ _ _)) (fun j _ => hf j)
    have htuple := finiteCore_fiber_domination p q hq hdom A
      (fun ω => (label ω, fun j => C j ω)) (t, a)
    have hlabel := finiteCore_fiber_domination p q hq hdom A label t
    have hpow := pow_le_pow_left₀ (fiberIn_nonneg hq A label t) hlabel (k - 1)
    have hscale : L * L ^ (k - 1) = L ^ k := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
    calc
      _ ≤ (L * fiberIn p univ (fun ω => (label ω, fun j => C j ω)) (t, a)) *
          (L * fiberIn p univ label t) ^ (k - 1) :=
        mul_le_mul htuple hpow (pow_nonneg (fiberIn_nonneg hq _ _ _) _)
          (mul_nonneg hL (fiberIn_nonneg hp _ _ _))
      _ = L ^ k * (fiberIn p univ (fun ω => (label ω, fun j => C j ω)) (t, a) *
          fiberIn p univ label t ^ (k - 1)) := by rw [mul_pow]; rw [← hscale]; ring
      _ ≤ L ^ k * (K * ∏ j, fiberIn p univ (fun ω => (label ω, C j ω)) (t, a j)) :=
        mul_le_mul_of_nonneg_left (hcomp t a) (pow_nonneg hL _)
      _ = (L ^ k * K / δ ^ k) *
          (δ ^ k * ∏ j, fiberIn p univ (fun ω => (label ω, C j ω)) (t, a j)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos)
      (pow_nonneg (fiberIn_nonneg hq A label t) _)).trans
        (mul_nonneg (by positivity) (prod_nonneg (fun j _ => fiberIn_nonneg hq _ _ _)))

end Submission.Lib.BR3OriginalMiddle
