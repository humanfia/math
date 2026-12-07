import Submission.Obl.hs304_padic_finite_labels.Continuity

/-!
# Characters from roots of p-power order

Reduction modulo `p ^ n` turns any circle point killed by `p ^ n` into a
continuous character of the additive p-adic integers.
-/

namespace Submission.Obl.hs304_padic_character_identification

variable {p : ℕ} [Fact p.Prime]

/-- A root of unity of p-power order is the value at `1` of a continuous
character of the additive p-adic integers. -/
theorem exists_character_of_pow_eq_one (n : ℕ) (z : Circle) (hz : z ^ (p ^ n) = 1) :
    ∃ χ : PontryaginDual (Multiplicative (PadicInt p)),
      χ (Multiplicative.ofAdd 1) = z := by
  let f : ℤ →+ Additive Circle := zmultiplesHom (Additive Circle) (Additive.ofMul z)
  have hf : f (p ^ n) = 0 := by
    change z ^ ((p ^ n : ℕ) : ℤ) = 1
    simpa only [zpow_natCast] using hz
  let g : ZMod (p ^ n) →+ Additive Circle := ZMod.lift (p ^ n) ⟨f, hf⟩
  let h : AddChar (PadicInt p) Circle :=
    (AddChar.toAddMonoidHomEquiv.symm g).compAddMonoidHom
      (PadicInt.toZModPow n).toAddMonoidHom
  have hc : Continuous h := by
    exact (Submission.Obl.hs304_padic_finite_labels.locallyConstant_toZModPow n
      |>.comp (fun a => (g a).toMul)).continuous
  let χ : PontryaginDual (Multiplicative (PadicInt p)) :=
    { h.toMonoidHom with continuous_toFun := hc.comp continuous_toAdd }
  refine ⟨χ, ?_⟩
  change (g (PadicInt.toZModPow n 1)).toMul = z
  rw [map_one]
  have hg : g (1 : ZMod (p ^ n)) = Additive.ofMul z := by
    simpa only [Int.cast_one, f, zmultiplesHom_apply, one_zsmul] using
      (ZMod.lift_coe (p ^ n) ⟨f, hf⟩ (1 : ℤ))
  exact congrArg Additive.toMul hg

end Submission.Obl.hs304_padic_character_identification
