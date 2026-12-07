import Submission.P2M.Context_7b1339838396479bafd9719f62ce4dae
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Filter
import Mathlib.Tactic
                                               
                                       
                                     
                              
                     

open Polynomial Filter Set Topology

theorem _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution (r s : RatFunc ℂ) (a : ℂ) :
    r = s ↔ ∃ᶠ z in 𝓝[≠] a,
      RatFunc.eval (RingHom.id ℂ) z r = RatFunc.eval (RingHom.id ℂ) z s := by
  constructor
  · rintro rfl
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall (fun _ => rfl))
  · intro h
    have havoid (p : ℂ[X]) (hp : p ≠ 0) : ∀ᶠ z in 𝓝[≠] a, p.eval z ≠ 0 := by
      apply Filter.Eventually.filter_mono (nhdsNE_le_cofinite a)
      rw [eventually_cofinite]
      simpa only [not_not, Polynomial.IsRoot.def] using p.finite_setOfPred_isRoot hp
    have hp : ∃ᶠ z in 𝓝[≠] a,
        (r.num * s.denom).eval z = (s.num * r.denom).eval z := by
      apply (h.and_eventually
        ((havoid r.denom r.denom_ne_zero).and (havoid s.denom s.denom_ne_zero))).mono
      intro z hz
      have hz' : r.num.eval z / r.denom.eval z = s.num.eval z / s.denom.eval z := hz.1
      simpa only [Polynomial.eval_mul] using (div_eq_div_iff hz.2.1 hz.2.2).mp hz'
    have heq : r.num * s.denom = s.num * r.denom := by
      by_contra hn
      have hh := havoid (r.num * s.denom - s.num * r.denom) (sub_ne_zero.mpr hn)
      obtain ⟨z, hz, hhz⟩ := (hp.and_eventually hh).exists
      exact hhz (by simpa only [Polynomial.eval_sub, hz, sub_self])
    exact (RatFunc.num_mul_eq_mul_denom_iff s.denom_ne_zero).mp heq |>.trans
      (RatFunc.num_div_denom s)

