import Submission.Lib.ModularCuspChart
namespace Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
open Submission.Lib.ModularCuspChart
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
/-- A rational point of the normalized chart extends over the local base when
its coordinate on the reciprocal-j line is integral. -/
theorem integral_chart_point {p : ℕ} (x : chartAlgebra p →ₐ[BaseRing] ℚ)
    (ht : x (parameter p) ∈ (Rat.padicValuation 5).valuationSubring) :
    ∃ s : chartAlgebra p →ₐ[BaseRing] BaseRing, ∀ a, (s a : ℚ) = x a := by
  let R := (Rat.padicValuation 5).valuationSubring
  let i : reciprocalLine →ₐ[BaseRing] chartAlgebra p :=
    Subalgebra.inclusion (fun a ha => line_mem p ⟨a, ha⟩)
  have hline (a : reciprocalLine) : x (i a) ∈ R := by
    obtain ⟨g, hg⟩ := Algebra.adjoin_eq_exists_aeval BaseRing invJ a
    have hi : Polynomial.aeval (parameter p) g = i a := by
      apply Subtype.ext
      exact (Polynomial.aeval_algHom_apply (chartAlgebra p).val (parameter p) g).symm.trans hg
    rw [← hi, ← Polynomial.aeval_algHom_apply]
    let t : BaseRing := ⟨_, ht⟩
    have he := Polynomial.aeval_algebraMap_apply ℚ t g
    exact he ▸ (Polynomial.aeval t g).property
  let φ : reciprocalLine →+* R := (x.comp i).toRingHom.codRestrict R hline
  let := i.toRingHom.toAlgebra
  have hvalues (a : chartAlgebra p) : x a ∈ R := by
    have ha : IsIntegral reciprocalLine a := by
      apply RingHom.IsIntegralElem.of_map (g := (chartAlgebra p).val.toRingHom) Subtype.val_injective
      exact a.property.1
    have hint : IsIntegral BaseRing (x a) := ha.map_of_comp_eq φ x.toRingHom rfl
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hb ▸ b.property
  refine ⟨{ x.toRingHom.codRestrict R hvalues with commutes' := ?_ }, fun _ => rfl⟩
  intro r
  exact Subtype.ext (x.commutes r)
end Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
