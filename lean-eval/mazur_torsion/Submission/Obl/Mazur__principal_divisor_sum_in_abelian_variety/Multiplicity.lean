import Mathlib
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open Ideal Module UniqueFactorizationMonoid
noncomputable section
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {R S k : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [IsDedekindDomain R] [IsDedekindDomain S] [Module.IsTorsionFree R S] [Module.Finite R S]
/-- An element of the integral algebra that cuts out one local factor in the
fiber. Its trace on the fiber is the dimension of that factor. -/
private theorem exists_indicator (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : (factors (p.map (algebraMap R S))).toFinset) :
    ∃ x : S, (∀ Q : (factors (p.map (algebraMap R S))).toFinset,
      Ideal.Quotient.mk (Q.1 ^ p.ramificationIdx' Q.1) x = if Q = P then 1 else 0) ∧
      Ideal.Quotient.mk p (Algebra.intTrace R S x) =
        ((p.ramificationIdx' P.1 * p.inertiaDeg' P.1 : ℕ) : R ⧸ p) := by
  classical
  let := Ideal.Quotient.field p
  let J := p.map (algebraMap R S)
  let I := (factors J).toFinset
  let V (Q : I) := S ⧸ Q.1 ^ p.ramificationIdx' Q.1
  let E := Ideal.Factors.piQuotientLinearEquiv S p (Ideal.map_ne_bot_of_ne_bot hp)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (E.symm (Pi.single P (1 : V P)))
  have hx' : E (Ideal.Quotient.mk J x) = Pi.single P 1 := by rw [hx, E.apply_symm_apply]
  have ind (Q : I) : Ideal.Quotient.mk _ x = if Q = P then (1 : V Q) else 0 := by
    have eq := congrFun hx' Q
    change Ideal.Quotient.mk _ x = Pi.single P (1 : V P) Q at eq
    rw [eq]
    rcases eq_or_ne Q P with rfl | h
    · simp
    · simp [h]
  refine ⟨x, ind, ?_⟩
  let proj : (S ⧸ J) →ₗ[R ⧸ p] V P := LinearMap.proj P ∘ₗ E.toLinearMap
  let incl : V P →ₗ[R ⧸ p] (S ⧸ J) := E.symm.toLinearMap ∘ₗ LinearMap.single _ V P
  have h₁ : proj ∘ₗ incl = LinearMap.id := by
    ext a
    change E (E.symm (Pi.single (M := V) P a)) P = a
    simp
  have h₂ : Algebra.lmul (R ⧸ p) (S ⧸ J) (Ideal.Quotient.mk J x) = incl ∘ₗ proj := by
    apply LinearMap.ext
    intro a
    apply E.injective
    change (Ideal.Factors.piQuotientEquiv p _) (_ * a) = E (E.symm _)
    rw [map_mul, E.apply_symm_apply]
    funext Q
    change (Ideal.Quotient.mk _ x) * E a Q = Pi.single (M := V) P (E a P) Q
    rw [ind]
    split_ifs with h
    · subst Q; simp
    · simp [Pi.single_eq_of_ne h]
  rw [← Algebra.trace_quotient_eq_of_isDedekindDomain S p x, Algebra.trace_apply, h₂,
    LinearMap.trace_comp_comm', h₁, LinearMap.trace_id, Ideal.Factors.finrank_pow_ramificationIdx]
variable [Field k] [CharZero k]
/-- If the specialized field embeddings give the integral trace, exactly the
ramification index of them induce each given rational point of the fiber. -/
theorem fiber_card_of_trace {ι : Type*} [Fintype ι]
    (φ : R →+* k) (hφ : Function.Surjective φ) (hp : RingHom.ker φ ≠ ⊥)
    (σ : ι → S →+* k) (hσ : ∀ i, (σ i).comp (algebraMap R S) = φ)
    (htr : ∀ x : S, φ (Algebra.intTrace R S x) = ∑ i, σ i x)
    (z : S →+* k) (hz : z.comp (algebraMap R S) = φ) :
    Nat.card {i // σ i = z} = (RingHom.ker z).ramificationIdx R := by
  classical
  let p := RingHom.ker φ
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ
  let I := (factors (p.map (algebraMap R S))).toFinset
  have lies (f : S →+* k) (h : f.comp (algebraMap R S) = φ) : (RingHom.ker f).LiesOver p :=
    ⟨by dsimp [p]; rw [← h]; rfl⟩
  let point (f : S →+* k) (h : f.comp (algebraMap R S) = φ) : I :=
    ⟨RingHom.ker f, (IsDedekindDomain.mem_primesOverFinset_iff hp S).mpr
      ⟨RingHom.ker_isPrime _, lies f h⟩⟩
  let P := point z hz
  obtain ⟨x, hx, ht⟩ := exists_indicator p hp P
  have hker (f : S →+* k) (h : f.comp (algebraMap R S) = φ) (he : point f h = P) : f = z := by
    have hk : RingHom.ker f = RingHom.ker z := congrArg Subtype.val he
    ext y
    obtain ⟨r, hr⟩ := hφ (z y)
    have hy : y - algebraMap R S r ∈ RingHom.ker z := by
      rw [RingHom.mem_ker, map_sub, ← RingHom.comp_apply, hz, hr, sub_self]
    rw [← hk, RingHom.mem_ker, map_sub, sub_eq_zero, ← RingHom.comp_apply, h, hr] at hy
    exact hy
  have val (i : ι) : σ i x = if σ i = z then 1 else 0 := by
    let Q := point (σ i) (hσ i)
    have hl : Q.1 ^ p.ramificationIdx' Q.1 ≤ RingHom.ker (σ i) :=
      Ideal.pow_le_self (Nat.pos_of_ne_zero (Factors.ramificationIdx_ne_zero p Q)).ne'
    let e := Ideal.Quotient.lift _ (σ i) hl
    have he := congrArg e (hx Q)
    change σ i x = e _ at he
    by_cases h : σ i = z
    · have eq : Q = P := Subtype.ext (congrArg RingHom.ker h)
      simpa only [if_pos eq, if_pos h, map_one] using he
    · have ne : Q ≠ P := fun H => h (hker _ (hσ i) H)
      simpa only [if_neg ne, if_neg h, map_zero] using he
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have := lies z hz
  have degree : p.inertiaDeg' (RingHom.ker z) = 1 := by
    rw [inertiaDeg'_algebraMap]
    apply Module.finrank_of_bijective_algebraMap
    let := Ideal.Quotient.field p
    refine ⟨(algebraMap (R ⧸ p) (S ⧸ RingHom.ker z)).injective, ?_⟩
    intro v
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨r, hr⟩ := hφ (z y)
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    apply Ideal.Quotient.eq.mpr
    change z (algebraMap R S r - y) = 0
    rw [map_sub, ← RingHom.comp_apply, hz, hr, sub_self]
  change Ideal.Quotient.mk p _ = ↑(p.ramificationIdx' (RingHom.ker z) * p.inertiaDeg' (RingHom.ker z)) at ht
  rw [degree, mul_one, Ideal.ramificationIdx'_eq_ramificationIdx p _ hp] at ht
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have H := congrArg e ht
  change φ (Algebra.intTrace R S x) = _ at H
  rw [htr] at H
  simpa [val, e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole] using H
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
