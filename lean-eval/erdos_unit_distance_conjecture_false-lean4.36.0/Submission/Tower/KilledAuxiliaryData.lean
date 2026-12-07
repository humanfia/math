import Submission.Tower.AuxiliaryPrimeFamily
import Submission.Tower.EmbeddedElementaryExtension
import Mathlib.Data.Fintype.EquivFin

/-!
Enumerate every prime of a cubic base field above each auxiliary rational
prime, and attach its splitting detector.  There are exactly `3 * t` such
detectors.  Because the rational primes split in the embedded elementary
extension, every detector lies in the kernel of its restriction quotient.
-/

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

theorem exists_killed_auxiliary_data
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (t k : ℕ)
    (E : EmbeddedElementaryExtension F 3 k) :
    ∃ (q : Fin t → ℕ)
      (g : Fin (3 * t) → MaxUnramifiedProPGaloisGroup F 3),
      Function.Injective q ∧
      (∀ b, (q b).Prime) ∧
      (∀ b, q b % 4 = 1) ∧
      (∀ b,
        (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
            𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
            Module.finrank ℚ F) ∧
      (∀ i, E.quotientMap (g i) = 1) ∧
      (∀ b (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
          ∃ i, g i = splittingDetectorAt F 3 𝔭 hp hne) := by
  classical
  letI : IsScalarTower ℚ F E.N :=
    IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  obtain ⟨q, hqinj, hqdata⟩ := exists_auxiliary_prime_family E.N t
  have hqprime : ∀ b, (q b).Prime := fun b => (hqdata b).1
  have hqmod : ∀ b, q b % 4 = 1 := fun b => (hqdata b).2.1
  have hsplitN : ∀ b,
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 E.N),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    fun b => (hqdata b).2.2.1
  have hsplitF : ∀ b,
      ∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
        𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 :=
    fun b => primewise_split_descends_of_tower F E.N
      (q b) (hqprime b) (hsplitN b)
  have hqsplitF : ∀ b,
      (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
          Module.finrank ℚ F := by
    intro b
    exact ⟨hsplitF b,
      splitCompletely_primesOver_ncard_eq_finrank_of_abs_split
        F (q b) (hqprime b) (hsplitF b)⟩
  let I := Σ b : Fin t,
    (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)
  have hfinite : ∀ b : Fin t,
      ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).Finite := by
    intro b
    apply Set.finite_of_ncard_ne_zero
    rw [(hqsplitF b).2, hcubic]
    decide
  letI : ∀ b : Fin t, Finite
      ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)) :=
    fun b => hfinite b
  letI : Finite I := inferInstance
  have hcardI : Nat.card I = 3 * t := by
    rw [Nat.card_sigma]
    calc
      (∑ b : Fin t, Nat.card
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F))) =
          ∑ _b : Fin t, 3 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Nat.card_coe_set_eq, (hqsplitF b).2, hcubic]
      _ = 3 * t := by simp [Nat.mul_comm]
  let e : Fin (3 * t) ≃ I := (Finite.equivFinOfCardEq hcardI).symm
  let g : Fin (3 * t) → MaxUnramifiedProPGaloisGroup F 3 := fun i =>
    splittingDetectorAt F 3 (e i).2.1 (e i).2.2.1
      (Ideal.ne_bot_of_mem_primesOver
        (by
          exact Ideal.span_singleton_eq_bot.not.mpr (by
            exact_mod_cast (hqprime (e i).1).ne_zero))
        (e i).2.2)
  have hgkill : ∀ i, E.quotientMap (g i) = 1 := by
    intro i
    let x : I := e i
    have hrel : ∀ 𝔓 ∈ x.2.1.primesOver (𝓞 E.N),
        𝔓.inertiaDeg (𝓞 F) = 1 :=
      relative_inertia_one_of_abs_split F E.N (q x.1)
        (hsplitF x.1) (hsplitN x.1) x.2.1 x.2.2
    exact E.quotientMap_detector_eq_one_of_split x.2.1 x.2.2.1
      (Ideal.ne_bot_of_mem_primesOver
        (by
          exact Ideal.span_singleton_eq_bot.not.mpr (by
            exact_mod_cast (hqprime x.1).ne_zero))
        x.2.2) hrel
  have hgcover : ∀ b (𝔭 : Ideal (𝓞 F))
      (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        ∃ i, g i = splittingDetectorAt F 3 𝔭 hp hne := by
    intro b 𝔭 hp hne hmem
    let x : I := ⟨b, ⟨𝔭, hmem⟩⟩
    refine ⟨e.symm x, ?_⟩
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    change splittingDetectorAt F 3 (e (e.symm x)).2.1 _ _ =
      splittingDetectorAt F 3 𝔭 hp hne
    rw [hx]
  exact ⟨q, g, hqinj, hqprime, hqmod, hqsplitF, hgkill, hgcover⟩

end Submission.Tower
