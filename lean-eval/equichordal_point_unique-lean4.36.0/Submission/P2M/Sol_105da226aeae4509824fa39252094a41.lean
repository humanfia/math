import Submission.P2M.Context_a47e913fb4aa4ddca5733812003e0abb
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_meromorphic_factorization_of_meromorphic_at_infinity
import Submission.Theorems.Thm_Geometry_Equichordal_finite_nonanalytic_set_of_meromorphic_at_infinity
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_eq_fraction
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eq_iff_eventually_eval_eq
                                         
                                               
                                     
                     
                                                                                             
                                                                                          
                                                                 
                                                                          

open Filter Topology Set Polynomial
open Geometry.Equichordal

theorem _root_.P2M_Sol_105da226aeae4509824fa39252094a41.solution (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    ∃! r : RatFunc ℂ, f =ᶠ[cofinite] (fun z => RatFunc.eval (RingHom.id ℂ) z r) := by
  have hex : ∃ r : RatFunc ℂ,
      f =ᶠ[cofinite] (fun z => RatFunc.eval (RingHom.id ℂ) z r) := by
    by_cases hne : ∃ a : ℂ, meromorphicOrderAt f a ≠ ⊤
    · obtain ⟨S, d, c, hc, hd, hS, heq⟩ :=
        meromorphic_factorization_of_meromorphic_at_infinity f hf hinf hne
      let p : ℂ[X] := C c * ∏ a ∈ S, (X - C a) ^ (d a).toNat
      let q : ℂ[X] := ∏ a ∈ S, (X - C a) ^ (-d a).toNat
      refine ⟨algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q, ?_⟩
      have havoid : ∀ᶠ z in cofinite, z ∉ S := by
        rw [eventually_cofinite]
        simp only [not_not]
        change (S : Set ℂ).Finite
        exact S.finite_toSet
      filter_upwards [heq, havoid] with z hz hzS
      have hzneq (a : ℂ) (ha : a ∈ S) : z - a ≠ 0 :=
        sub_ne_zero.mpr (fun h => hzS (h.symm ▸ ha))
      have hqz : q.eval z ≠ 0 := by
        simp only [q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr (fun a ha => pow_ne_zero _ (hzneq a ha))
      rw [ratfunc_eval_eq_fraction p q z hqz, hz]
      symm
      simp only [p, q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
      rw [mul_div_assoc, ← Finset.prod_div_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro a ha
      cases h : d a <;> simp [zpow_negSucc]
    · have htop (a : ℂ) : meromorphicOrderAt f a = ⊤ := by
        by_contra h
        exact hne ⟨a, h⟩
      have hfinite := finite_nonanalytic_set_of_meromorphic_at_infinity f hf hinf
      have han : ∀ᶠ a in cofinite, AnalyticAt ℂ f a := by
        rw [eventually_cofinite]
        exact hfinite
      refine ⟨0, ?_⟩
      filter_upwards [han] with a ha
      simp only [RatFunc.eval_zero]
      have hz : f =ᶠ[𝓝[≠] a] 0 := meromorphicOrderAt_eq_top_iff.mp (htop a)
      exact (ha.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp hz |>.eq_of_nhds
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun s hs => ?_⟩
  exact (ratfunc_eq_iff_eventually_eval_eq s r).mpr (hs.symm.trans hr)

