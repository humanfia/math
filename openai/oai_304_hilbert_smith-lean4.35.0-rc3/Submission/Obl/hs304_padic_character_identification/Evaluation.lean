import Mathlib
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
# Evaluating a p-adic character at the generator

For a continuous character `χ` of the additive p-adic integers (written multiplicatively),
`χ (ofAdd 1)` lies in the `p`-primary part of the circle, and `χ` is determined by it:

* `exists_pow_forall_eq_one`: `χ` is trivial on some `p^k ℤ_p` (the circle has no small
  subgroups, `Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two`);
* `evalOne_mem_primaryComponent`: `χ (ofAdd 1)` has `p`-power order;
* `eq_one_of_evalOne_eq_one`, `evalOnePrimary_injective`: the evaluation is injective
  (the natural numbers are dense in `ℤ_p`).
-/

namespace Submission.Obl.hs304_padic_character_identification

open Topology Filter

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation of a character of `Multiplicative ℤ_[p]` at the additive generator `1`. -/
noncomputable def evalOne : PontryaginDual (Multiplicative ℤ_[p]) →* Circle where
  toFun χ := χ (Multiplicative.ofAdd 1)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem evalOne_apply (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    evalOne χ = χ (Multiplicative.ofAdd 1) := rfl

/-- A character read on the additive group `ℤ_[p]` is continuous. -/
theorem continuous_comp_ofAdd (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    Continuous fun a : ℤ_[p] => χ (Multiplicative.ofAdd a) :=
  (map_continuous χ).comp continuous_ofAdd

/-- A continuous character of `ℤ_[p]` is trivial on some `p^k ℤ_p`: its values near `0` lie in
an arc that contains no nontrivial subgroup of the circle. -/
theorem exists_pow_forall_eq_one (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    ∃ k : ℕ, ∀ a : ℤ_[p], χ (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k * a)) = 1 := by
  have h : ∀ᶠ a in 𝓝 (0 : ℤ_[p]),
      χ (Multiplicative.ofAdd a) ∈ Circle.centeredArc (Real.pi / 2) := by
    apply (continuous_comp_ofAdd χ).continuousAt.preimage_mem_nhds
    have h0 : χ (Multiplicative.ofAdd (0 : ℤ_[p])) = 1 := by
      rw [ofAdd_zero, map_one]
    rw [h0]
    refine (Circle.isOpen_centeredArc _).mem_nhds ?_
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨k, hk⟩ := Submission.Seed.HSPort.HilbertSmith.exists_pow_forall_of_eventually h
  refine ⟨k, fun a => ?_⟩
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← map_pow, ← ofAdd_nsmul]
  have := hk (n * a)
  convert this using 3
  rw [nsmul_eq_mul]
  ring

/-- The value at `1` of a continuous character of `ℤ_[p]` has `p`-power order. -/
theorem evalOne_mem_primaryComponent (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    evalOne χ ∈ CommGroup.primaryComponent Circle p := by
  obtain ⟨k, hk⟩ := exists_pow_forall_eq_one χ
  refine CommGroup.mem_primaryComponent.2 ⟨k, ?_⟩
  rw [evalOne_apply, ← map_pow, ← ofAdd_nsmul]
  simpa [nsmul_eq_mul] using hk 1

/-- A continuous character of `ℤ_[p]` with value `1` at `1` is trivial, since the natural
numbers are dense in `ℤ_[p]`. -/
theorem eq_one_of_evalOne_eq_one {χ : PontryaginDual (Multiplicative ℤ_[p])}
    (h : χ (Multiplicative.ofAdd 1) = 1) : χ = 1 := by
  have hfun : (fun a : ℤ_[p] => χ (Multiplicative.ofAdd a)) = fun _ => 1 := by
    refine PadicInt.denseRange_natCast.equalizer (continuous_comp_ofAdd χ) continuous_const ?_
    funext n
    simp only [Function.comp_apply]
    rw [← nsmul_one, ofAdd_nsmul, map_pow, h, one_pow]
  refine PontryaginDual.ext fun a => ?_
  have := congrFun hfun (Multiplicative.toAdd a)
  simpa using this

/-- Evaluation at `1`, as a homomorphism into the `p`-primary part of the circle. -/
noncomputable def evalOnePrimary :
    PontryaginDual (Multiplicative ℤ_[p]) →* CommGroup.primaryComponent Circle p :=
  (evalOne (p := p)).codRestrict _ evalOne_mem_primaryComponent

@[simp]
theorem coe_evalOnePrimary (χ : PontryaginDual (Multiplicative ℤ_[p])) :
    (evalOnePrimary χ : Circle) = χ (Multiplicative.ofAdd 1) := rfl

theorem evalOnePrimary_injective :
    Function.Injective (evalOnePrimary (p := p)) := by
  rw [injective_iff_map_eq_one]
  intro χ hχ
  apply eq_one_of_evalOne_eq_one
  have := congrArg Subtype.val hχ
  simpa using this

/-- The value at `1` of a continuous character of `ℤ_[p]` has `p`-power order. -/
theorem eval_one_mem_primaryComponent (χ : PontryaginDual (Multiplicative (PadicInt p))) :
    χ (Multiplicative.ofAdd 1) ∈ CommGroup.primaryComponent Circle p :=
  evalOne_mem_primaryComponent χ

/-- A continuous character of `ℤ_[p]` is determined by its value at `1`. -/
theorem eval_one_injective :
    Function.Injective
      (fun χ : PontryaginDual (Multiplicative (PadicInt p)) => χ (Multiplicative.ofAdd 1)) := by
  intro χ ψ h
  exact evalOnePrimary_injective (Subtype.ext h)

end Submission.Obl.hs304_padic_character_identification
