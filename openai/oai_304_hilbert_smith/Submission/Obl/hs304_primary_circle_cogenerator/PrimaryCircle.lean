import Mathlib

/-!
# Characters into the `p`-primary component of the circle

The `p`-primary component `CommGroup.primaryComponent Circle p` (the group of `p`-power roots
of unity in the circle) is divisible, hence injective as an abelian group (Baer's criterion).
Extending a nontrivial character of a cyclic subgroup, every nontrivial abelian group has a
nontrivial homomorphism into it for some prime `p`.

Main results:
* `primaryComponent_pow_surjective`: `n`-th powers are surjective on the `p`-primary circle.
* `primaryComponentDivisibleBy`: the additive form of it, a `DivisibleBy _ ℤ` structure.
* `primRoot`: a primitive `p`-th root of unity in the `p`-primary circle.
* `exists_primary_character`: the statement of o023.
-/

namespace Submission.Obl.hs304_primary_circle_cogenerator

/-- Every element of `Circle` has an `n`-th root, for `n ≠ 0`. -/
theorem circle_exists_pow_eq (z : Circle) {n : ℕ} (hn : n ≠ 0) : ∃ w : Circle, w ^ n = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / n), ?_⟩
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- In a commutative group, an element killed by `N` has an `r`-th root killed by `N`
whenever `r` is coprime to `N`. -/
theorem exists_pow_eq_of_coprime {G : Type*} [CommGroup G] {z : G} {N r : ℕ}
    (hz : z ^ N = 1) (hr : Nat.Coprime r N) : ∃ y : G, y ^ r = z ∧ y ^ N = 1 := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hr
  have hzN : z ^ (N : ℤ) = 1 := by rw [zpow_natCast]; exact hz
  refine ⟨z ^ u, ?_, ?_⟩
  · calc (z ^ u) ^ r = z ^ (u * r) := by rw [← zpow_natCast, ← zpow_mul]
      _ = z ^ (u * r) * (z ^ (N : ℤ)) ^ v := by rw [hzN, one_zpow, mul_one]
      _ = z ^ (u * r + v * N) := by rw [← zpow_mul, zpow_add, mul_comm (N : ℤ) v]
      _ = z := by rw [huv, zpow_one]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, hzN, one_zpow]

/-- Taking `n`-th powers is surjective on the `p`-primary component of the circle. -/
theorem primaryComponent_pow_surjective (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun w : CommGroup.primaryComponent Circle p => w ^ n) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, hz⟩ := CommGroup.mem_primaryComponent.mp hz
  obtain ⟨j, r, hpr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.one_lt.ne'
  have hcop : Nat.Coprime r (p ^ k) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpr))
  obtain ⟨y, hyr, hyk⟩ := exists_pow_eq_of_coprime hz hcop
  obtain ⟨w, hw⟩ := circle_exists_pow_eq y (pow_ne_zero j hp.out.ne_zero)
  refine ⟨⟨w, CommGroup.mem_primaryComponent.mpr ⟨j + k, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [pow_add, pow_mul, hw, hyk]
  · simp only [SubgroupClass.coe_pow]
    rw [pow_mul, hw, hyr]

/-- The `p`-primary component of the circle, written additively, is divisible. -/
@[instance_reducible]
noncomputable def primaryComponentDivisibleBy (p : ℕ) [Fact p.Prime] :
    DivisibleBy (Additive (CommGroup.primaryComponent Circle p)) ℤ :=
  letI : DivisibleBy (Additive (CommGroup.primaryComponent Circle p)) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
      obtain ⟨w, hw⟩ := primaryComponent_pow_surjective p hn x.toMul
      refine ⟨Additive.ofMul w, ?_⟩
      show n • Additive.ofMul w = x
      rw [← ofMul_pow]
      exact congrArg Additive.ofMul hw
  AddGroup.divisibleByIntOfDivisibleByNat _

/-- The `p`-primary component of the circle, written additively, satisfies Baer's criterion,
so it is an injective abelian group. -/
theorem primaryComponent_baer (p : ℕ) [Fact p.Prime] :
    Module.Baer ℤ (Additive (CommGroup.primaryComponent Circle p)) :=
  @Module.Baer.of_divisible _ _ (primaryComponentDivisibleBy p)

/-- A primitive `p`-th root of unity in the `p`-primary component of the circle. -/
noncomputable def primRoot (p : ℕ) [hp : Fact p.Prime] : CommGroup.primaryComponent Circle p :=
  ⟨Circle.exp (2 * Real.pi / p), CommGroup.mem_primaryComponent.mpr ⟨1, by
    rw [pow_one, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      Circle.exp_two_pi]⟩⟩

theorem primRoot_pow (p : ℕ) [hp : Fact p.Prime] : primRoot p ^ p = 1 := by
  apply Subtype.ext
  simp only [SubgroupClass.coe_pow, primRoot, OneMemClass.coe_one]
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    Circle.exp_two_pi]

theorem primRoot_ne_one (p : ℕ) [hp : Fact p.Prime] : primRoot p ≠ 1 := by
  intro h
  have h1 : Circle.exp (2 * Real.pi / p) = Circle.exp 0 := by
    rw [Circle.exp_zero]
    exact congrArg Subtype.val h
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have h2 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨by positivity, div_lt_self (by positivity) hp1⟩ ⟨le_rfl, by positivity⟩ h1
  have : 0 < 2 * Real.pi / p := by positivity
  linarith

/-- Every nontrivial abelian group has a nontrivial homomorphism into the `p`-primary
component of the circle, for some prime `p`: send an element `d ≠ 1` to a primitive `p`-th
root of unity, `p` a prime factor of its order (`p = 2` if the order is infinite), and extend
from the cyclic subgroup it generates by Baer's criterion. -/
theorem exists_primary_character (D : Type*) [CommGroup D] [Nontrivial D] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : D →* CommGroup.primaryComponent Circle p), f ≠ 1 := by
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  let a : Additive D := Additive.ofMul d
  have hm1 : addOrderOf a ≠ 1 := by
    rw [Ne, AddMonoid.addOrderOf_eq_one_iff]
    exact hd
  obtain ⟨p, hp, hpm⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ addOrderOf a :=
    ⟨_, Nat.minFac_prime hm1, Nat.minFac_dvd _⟩
  have : Fact p.Prime := ⟨hp⟩
  have hbm : LinearMap.toSpanSingleton ℤ _ (Additive.ofMul (primRoot p)) (addOrderOf a : ℤ) = 0 := by
    obtain ⟨k, hk⟩ := hpm
    rw [LinearMap.toSpanSingleton_apply, natCast_zsmul, ← ofMul_pow, hk, pow_mul, primRoot_pow,
      one_pow, ofMul_one]
  -- the character of the cyclic subgroup `ℤ ∙ a ≃ ℤ ⧸ (addOrderOf a)` sending `a` to the root
  let l : ℤ ⧸ Ideal.span {(addOrderOf a : ℤ)} →ₗ[ℤ] Additive (CommGroup.primaryComponent Circle p) :=
    Submodule.liftQSpanSingleton _ _ hbm
  let g : (ℤ ∙ a) →+ Additive (CommGroup.primaryComponent Circle p) :=
    (l ∘ₗ (CharacterModule.intSpanEquivQuotAddOrderOf a).toLinearMap).toAddMonoidHom
  obtain ⟨h, hh⟩ := (primaryComponent_baer p).extension_property_addMonoidHom
    (ℤ ∙ a).subtype.toAddMonoidHom Subtype.val_injective g
  have hga : g ⟨a, Submodule.mem_span_singleton_self a⟩ = Additive.ofMul (primRoot p) := by
    simp only [g, l, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CharacterModule.intSpanEquivQuotAddOrderOf_apply_self]
    rw [Submodule.liftQSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
  have hha : h a = Additive.ofMul (primRoot p) := by
    rw [← hga, ← hh]
    rfl
  refine ⟨p, ‹_›, MonoidHom.toAdditive.symm h, ?_⟩
  intro hf
  apply primRoot_ne_one p
  have h2 := DFunLike.congr_fun hf d
  rw [MonoidHom.one_apply] at h2
  rw [← h2]
  change primRoot p = (h a).toMul
  rw [hha]
  rfl

end Submission.Obl.hs304_primary_circle_cogenerator
