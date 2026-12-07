import Submission.P2M.Context_7fb7a0f4ddd441e096fee65367fc19b6
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic
                                                            
                                         
                                           
                                         
                     

open Filter Topology Set Polynomial
open Geometry.Equichordal

private theorem polynomial_meromorphic_order (p : ℂ[X]) (hp : p ≠ 0) (a : ℂ) :
    meromorphicOrderAt p.eval a = (p.rootMultiplicity a : ℤ) := by
  have hpa : AnalyticAt ℂ p.eval a := AnalyticOnNhd.eval_polynomial p a trivial
  apply (meromorphicOrderAt_eq_int_iff hpa.meromorphicAt).mpr
  let q := p /ₘ (X - C a) ^ p.rootMultiplicity a
  refine ⟨q.eval, AnalyticOnNhd.eval_polynomial q a trivial,
    eval_divByMonic_pow_rootMultiplicity_ne_zero a hp, ?_⟩
  filter_upwards [] with z
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zpow_natCast, smul_eq_mul, q] using
    congrArg (Polynomial.eval z) (pow_mul_divByMonic_rootMultiplicity_eq p a).symm

private theorem polynomial_inverse_meromorphic_order (p : ℂ[X]) (hp : p ≠ 0) :
    MeromorphicAt (fun z => p.eval z⁻¹) 0 ∧
    meromorphicOrderAt (fun z => p.eval z⁻¹) 0 = -(p.natDegree : ℤ) := by
  have heq : (fun z => p.eval z⁻¹) =ᶠ[𝓝[≠] 0]
      (fun z => z ^ (-(p.natDegree : ℤ)) * p.reverse.eval z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
    have h := p.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹
    simpa only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv, zpow_neg, zpow_natCast,
      inv_pow, mul_comm] using h.symm
  have hpra : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 trivial
  have hm : MeromorphicAt (fun z => p.eval z⁻¹) 0 := by
    apply (((MeromorphicAt.id 0).zpow (-(p.natDegree : ℤ))).mul
      hpra.meromorphicAt).congr heq.symm
  refine ⟨hm, (meromorphicOrderAt_eq_int_iff hm).mpr ?_⟩
  refine ⟨p.reverse.eval, hpra, ?_, ?_⟩
  · change p.reverse.eval 0 ≠ 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · filter_upwards [heq] with z hz
    simpa only [sub_zero, smul_eq_mul] using hz

theorem _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution (r : RatFunc ℂ) (hr : r ≠ 0) :
    Meromorphic (fun z => RatFunc.eval (RingHom.id ℂ) z r) ∧
    (∀ a : ℂ, meromorphicOrderAt (fun z => RatFunc.eval (RingHom.id ℂ) z r) a =
      (ratFiniteOrder a r : WithTop ℤ)) ∧
    MeromorphicAt (fun z => RatFunc.eval (RingHom.id ℂ) z⁻¹ r) 0 ∧
    meromorphicOrderAt (fun z => RatFunc.eval (RingHom.id ℂ) z⁻¹ r) 0 =
      (ratOrderAtInfinity r : WithTop ℤ) := by
  have hpn (a : ℂ) : AnalyticAt ℂ r.num.eval a :=
    AnalyticOnNhd.eval_polynomial r.num a trivial
  have hpd (a : ℂ) : AnalyticAt ℂ r.denom.eval a :=
    AnalyticOnNhd.eval_polynomial r.denom a trivial
  have hn := polynomial_inverse_meromorphic_order r.num (RatFunc.num_ne_zero hr)
  have hd := polynomial_inverse_meromorphic_order r.denom r.denom_ne_zero
  refine ⟨fun a => (hpn a).meromorphicAt.div (hpd a).meromorphicAt, fun a => ?_,
    hn.1.div hd.1, ?_⟩
  · change meromorphicOrderAt (r.num.eval / r.denom.eval) a = _
    rw [meromorphicOrderAt_div (hpn a).meromorphicAt (hpd a).meromorphicAt,
      polynomial_meromorphic_order _ (RatFunc.num_ne_zero hr),
      polynomial_meromorphic_order _ r.denom_ne_zero]
    simp only [ratFiniteOrder, WithTop.LinearOrderedAddCommGroup.coe_sub]
  · change meromorphicOrderAt ((fun z => r.num.eval z⁻¹) / (fun z => r.denom.eval z⁻¹)) 0 = _
    rw [meromorphicOrderAt_div hn.1 hd.1, hn.2, hd.2]
    simp only [ratOrderAtInfinity, RatFunc.intDegree,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    congr 1
    ring

