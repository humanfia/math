-- Adapted from: here:root
import Submission.Lib.PrimeModularPolynomial
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane Polynomial Filter
open Lib.PrimeModularPolynomial
open scoped Manifold Topology
noncomputable section
/-- Holomorphic functions on the upper half plane agree everywhere if they
agree wherever a continuous factor that is nonzero somewhere can be cancelled. -/
theorem holomorphic_cancel {a h k : ℍ → ℂ} (ha : Continuous a) (hn : ∃ τ, a τ ≠ 0)
    (hh : MDiff h) (hk : MDiff k) (he : ∀ τ, a τ*h τ = a τ*k τ) : h = k := by
  obtain ⟨τ,hτ⟩ := hn
  have hn' := (ha.continuousAt (x := τ)).eventually_ne hτ
  have hl : h =ᶠ[𝓝 τ] k := hn'.mono fun w hw => mul_left_cancel₀ hw (he w)
  have hc : h ∘ ofComplex =ᶠ[𝓝 (τ:ℂ)] k ∘ ofComplex := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
    simpa only [Function.comp_def,ofComplex_apply] using hl
  have h₁ := (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticOnNhd isOpen_upperHalfPlaneSet
  have h₂ := (UpperHalfPlane.mdifferentiable_iff.mp hk).analyticOnNhd isOpen_upperHalfPlaneSet
  have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have H := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hpre τ.im_pos hc
  funext z
  simpa only [Function.comp_apply,ofComplex_apply] using H (show (z:ℂ) ∈ upperHalfPlaneSet from z.im_pos)
private def evJ (τ : ℍ) : ℚ[X] →+* ℂ := (aeval (R := ℚ) (j τ)).toRingHom
private lemma evJ_hol (P : ℚ[X]) : MDiff (fun τ => evJ τ P) := by
  have e : (fun τ => evJ τ P) = fun τ => (P.map (Rat.castHom ℂ)).eval (j τ) := by
    funext τ
    simp only [evJ,eval_map]
    rfl
  rw [e]
  have hd : MDiff (fun z : ℂ => (P.map (Rat.castHom ℂ)).eval z) :=
    (P.map (Rat.castHom ℂ)).differentiable.mdifferentiable
  exact hd.comp mdifferentiable_j
private lemma evJ_nonzero {P : ℚ[X]} (hn : P ≠ 0) : ∃ τ, evJ τ P ≠ 0 := by
  by_contra! h
  apply hn
  apply Polynomial.map_injective (Rat.castHom ℂ) Rat.cast_injective
  apply Polynomial.funext
  intro z
  obtain ⟨τ,rfl⟩ := j_surjective z
  rw [Polynomial.map_zero,eval_zero,eval_map]
  exact h τ
/-- A quotient of rational polynomials in j which extends holomorphically over
the upper half plane is a polynomial in j over the same rational field. -/
theorem rational_polynomial_of_holomorphic {a b : ℚ[X]} (hb : b ≠ 0)
    (h : ℍ → ℂ) (hh : MDiff h) (he : ∀ τ, (aeval (j τ) b)*h τ = aeval (j τ) a) :
    ∃ c : ℚ[X], ∀ τ, h τ = aeval (j τ) c := by
  let r : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b
  have hr : r.num * b = a * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hb).mpr rfl
  have hl := holomorphic_cancel (evJ_hol b).continuous (evJ_nonzero hb)
    ((evJ_hol r.denom).mul hh) (evJ_hol r.num) (fun τ => by
      change evJ τ b * (evJ τ r.denom * h τ) = evJ τ b * evJ τ r.num
      have hτ : evJ τ b * h τ = evJ τ a := he τ
      have hR := congrArg (evJ τ) hr
      simp only [map_mul] at hR
      linear_combination evJ τ r.denom*hτ - hR)
  have hdeg : r.denom.natDegree = 0 := by
    by_contra hd
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ r.denom (fun h => hd (natDegree_eq_of_degree_eq_some h))
    obtain ⟨τ,rfl⟩ := j_surjective z
    change evJ τ r.denom = 0 at hz
    have h := congrFun hl τ
    change evJ τ r.denom * _ = evJ τ r.num at h
    have hn : evJ τ r.num = 0 := by rw [← h,hz,zero_mul]
    obtain ⟨s,t,hs⟩ := r.isCoprime_num_denom
    have heval := congrArg (evJ τ) hs
    simp only [map_add,map_mul,map_one,hn,hz,mul_zero,zero_add] at heval
    exact zero_ne_one heval
  have h1 : r.denom = 1 := calc
    r.denom = C (r.denom.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
    _ = 1 := by rw [← hdeg,coeff_natDegree,r.monic_denom,C_1]
  refine ⟨r.num,fun τ => ?_⟩
  have h := congrFun hl τ
  change evJ τ r.denom * _ = evJ τ r.num at h
  rwa [h1,map_one,one_mul] at h
end
end Submission.Lib.PrimeLevelModularUnit
