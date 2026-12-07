import Submission.Character

set_option backward.isDefEq.respectTransparency false

namespace Submission.ClassSum

open scoped Pointwise

/-- The conjugacy class of `t`, packaged as a finite type. -/
abbrev conjugateClass (G : Type*) [Group G] (t : G) :=
  {a : G // IsConj t a}

noncomputable instance conjugateClassFintype
    (G : Type*) [Group G] [Finite G] (t : G) :
    Fintype (conjugateClass G t) :=
  letI : Finite (conjugateClass G t) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  Fintype.ofFinite _

noncomputable instance centralizerCosetsFintype
    (G : Type*) [Group G] [Finite G] (t : G) :
    Fintype (G ⧸ Subgroup.centralizer {t}) :=
  Fintype.ofFinite _

theorem mul_self_eq_one_of_mem_conjugateClass
    {G : Type*} [Group G] {t : G} (ht2 : t * t = 1)
    (a : conjugateClass G t) :
    a.1 * a.1 = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp a.2
  rw [← hg]
  calc
    (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
    _ = 1 := by rw [ht2]; simp

/-- Isolation forces the product of `t` with each of its conjugates to have
odd order. -/
theorem odd_orderOf_conjugate_mul_isolated
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht2 : t * t = 1)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (g : G) :
    Odd (orderOf (g * t * g⁻¹ * t)) := by
  let a := g * t * g⁻¹
  let r := a * t
  have htInv : t⁻¹ = t := by
    rw [inv_eq_iff_mul_eq_one]
    exact ht2
  have ha2 : a * a = 1 := by
    change (g * t * g⁻¹) * (g * t * g⁻¹) = 1
    calc
      (g * t * g⁻¹) * (g * t * g⁻¹) =
          g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht2]; simp
  have haInv : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one]
    exact ha2
  have htrt : t * r * t⁻¹ = r⁻¹ := by
    simp [r, htInv, haInv, mul_assoc, ht2]
  change Odd (orderOf r)
  rw [← Nat.not_even_iff_odd]
  intro hEven
  have hTwoDvd : 2 ∣ orderOf r := even_iff_two_dvd.mp hEven
  let k := orderOf r / 2
  let z := r ^ k
  have hzOrder : orderOf z = 2 := by
    dsimp [z, k]
    exact orderOf_pow_orderOf_div (orderOf_pos r).ne' hTwoDvd
  have hz2 : z * z = 1 := by
    rw [← pow_two, ← hzOrder]
    exact pow_orderOf_eq_one z
  have hzInv : z⁻¹ = z := by
    rw [inv_eq_iff_mul_eq_one]
    exact hz2
  have hzNe : z ≠ 1 := by
    intro hz
    rw [hz, orderOf_one] at hzOrder
    omega
  have htz : t * z * t⁻¹ = z⁻¹ := by
    dsimp [z]
    rw [← conj_pow, htrt, inv_pow]
  have htzComm : t * z = z * t := by
    calc
      t * z = (t * z * t⁻¹) * t := by simp
      _ = z * t := by rw [htz, hzInv]
  let c := z * t
  have hcComm : c * t = t * c := by
    dsimp [c]
    calc
      z * t * t = z := by rw [mul_assoc, ht2, mul_one]
      _ = t * (z * t) := by
        rw [← mul_assoc, htzComm, mul_assoc, ht2, mul_one]
  have hcNe : c ≠ t := by
    intro hc
    have hzt : z * t = t := by
      simpa only [c] using hc
    apply hzNe
    calc
      z = (z * t) * t := by rw [mul_assoc, ht2, mul_one]
      _ = t * t := by rw [hzt]
      _ = 1 := ht2
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · have hpowInv : (r ^ j)⁻¹ = t * r ^ j * t := by
      calc
        (r ^ j)⁻¹ = t * r ^ j * t⁻¹ := by
          rw [← conj_pow, htrt, inv_pow]
        _ = t * r ^ j * t := by rw [htInv]
    have hconj : r ^ j * t * (r ^ j)⁻¹ = c := by
      dsimp [c, z]
      rw [hj, hpowInv]
      calc
        r ^ j * t * (t * r ^ j * t) =
            r ^ j * (t * t) * r ^ j * t := by group
        _ = r ^ j * r ^ j * t := by rw [ht2]; simp
        _ = r ^ (2 * j) * t := by group
    have hIso : r ^ j * t * (r ^ j)⁻¹ = t :=
      hisolated (r ^ j) (by rw [hconj]; exact hcComm)
    exact hcNe (hconj.symm.trans hIso)
  · have hpowInv : (r ^ j)⁻¹ = t * r ^ j * t := by
      calc
        (r ^ j)⁻¹ = t * r ^ j * t⁻¹ := by
          rw [← conj_pow, htrt, inv_pow]
        _ = t * r ^ j * t := by rw [htInv]
    have ha : a = r * t := by
      simp [r, mul_assoc, ht2]
    have hconjA : r ^ j * a * (r ^ j)⁻¹ = c := by
      dsimp [c, z]
      rw [hj, hpowInv]
      calc
        r ^ j * a * (t * r ^ j * t) =
            r ^ j * (r * t) * (t * r ^ j * t) := by rw [ha]
        _ = r ^ j * r * (t * t) * r ^ j * t := by group
        _ = r ^ j * r * r ^ j * t := by rw [ht2]; simp
        _ = r ^ (2 * j + 1) * t := by group
    have hconj : (r ^ j * g) * t * (r ^ j * g)⁻¹ = c := by
      calc
        (r ^ j * g) * t * (r ^ j * g)⁻¹ =
            r ^ j * a * (r ^ j)⁻¹ := by
          dsimp [a]
          group
        _ = c := hconjA
    have hIso : (r ^ j * g) * t * (r ^ j * g)⁻¹ = t :=
      hisolated (r ^ j * g) (by rw [hconj]; exact hcComm)
    exact hcNe (hconj.symm.trans hIso)

/-- Products of two conjugates of an isolated involution have odd order. -/
theorem odd_orderOf_mul_conjugateClass
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (a b : conjugateClass G t) :
    Odd (orderOf (a.1 * b.1)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp a.2
  obtain ⟨h, hh⟩ := isConj_iff.mp b.2
  rw [← hg, ← hh]
  let x := (g * t * g⁻¹) * (h * t * h⁻¹)
  let y := (h⁻¹ * g) * t * (h⁻¹ * g)⁻¹ * t
  have hxy : SemiconjBy h⁻¹ x y := by
    dsimp [SemiconjBy, x, y]
    group
  rw [SemiconjBy.orderOf_eq h⁻¹ hxy]
  have ht2 : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  exact odd_orderOf_conjugate_mul_isolated t ht2 hisolated (h⁻¹ * g)

/-- Two involutions whose product has odd order are conjugate inside the
dihedral subgroup they generate. -/
theorem exists_conjugator_of_odd_orderOf_mul
    {G : Type*} [Group G] [Finite G]
    (a b : G) (ha : a * a = 1) (hb : b * b = 1)
    (hodd : Odd (orderOf (a * b))) :
    ∃ g : G, g ∈ Subgroup.zpowers (a * b) ∧ g * a * g⁻¹ = b := by
  obtain ⟨k, hk⟩ := hodd
  let r := a * b
  have haInv : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one]
    exact ha
  have hbInv : b⁻¹ = b := by
    rw [inv_eq_iff_mul_eq_one]
    exact hb
  have har : a * r * a⁻¹ = r⁻¹ := by
    calc
      a * r * a⁻¹ = a * (a * b) * a := by rw [haInv]
      _ = b * a := by rw [← mul_assoc, ha, one_mul]
      _ = r⁻¹ := by
        change b * a = (a * b)⁻¹
        rw [mul_inv_rev, haInv, hbInv]
  have hpowInv : (r ^ k)⁻¹ = a * r ^ k * a := by
    calc
      (r ^ k)⁻¹ = a * r ^ k * a⁻¹ := by
        rw [← conj_pow, har, inv_pow]
      _ = a * r ^ k * a := by rw [haInv]
  have hrpow : r ^ (2 * k + 1) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one r
  have h2k : r ^ (2 * k) = r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc
      r * r ^ (2 * k) = r ^ (2 * k + 1) := by group
      _ = 1 := hrpow
  refine ⟨r ^ k, ?_, ?_⟩
  · exact (Subgroup.zpowers r).pow_mem (Subgroup.mem_zpowers r) k
  · rw [hpowInv]
    calc
      r ^ k * a * (a * r ^ k * a) =
          r ^ k * (a * a) * r ^ k * a := by group
      _ = r ^ k * r ^ k * a := by rw [ha]; simp
      _ = r ^ (2 * k) * a := by group
      _ = r⁻¹ * a := by rw [h2k]
      _ = b := by
        change (a * b)⁻¹ * a = b
        rw [mul_inv_rev, hbInv, haInv, mul_assoc, ha, mul_one]

/-- Conjugating a fixed conjugate involution by another conjugate
involution. -/
def midpointMap
    {G : Type*} [Group G] (t : G) (a : conjugateClass G t) :
    conjugateClass G t → conjugateClass G t :=
  fun b ↦
    ⟨b.1 * a.1 * b.1⁻¹,
      a.2.trans (isConj_iff.mpr ⟨b.1, rfl⟩)⟩

/-- The midpoint map is a permutation of the conjugacy class. -/
theorem midpointMap_bijective
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (a : conjugateClass G t) :
    Function.Bijective (midpointMap t a) := by
  letI : Finite (conjugateClass G t) :=
    Finite.of_injective
      (fun b : conjugateClass G t ↦ b.1) Subtype.val_injective
  have ht2 : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have ha2 : a.1 * a.1 = 1 :=
    mul_self_eq_one_of_mem_conjugateClass ht2 a
  have hSurjective : Function.Surjective (midpointMap t a) := by
    intro c
    have hc2 : c.1 * c.1 = 1 :=
      mul_self_eq_one_of_mem_conjugateClass ht2 c
    have hOdd : Odd (orderOf (a.1 * c.1)) :=
      odd_orderOf_mul_conjugateClass t ht hisolated a c
    obtain ⟨k, hk, hkac⟩ :=
      exists_conjugator_of_odd_orderOf_mul a.1 c.1 ha2 hc2 hOdd
    have haInv : a.1⁻¹ = a.1 := by
      rw [inv_eq_iff_mul_eq_one]
      exact ha2
    have hcInv : c.1⁻¹ = c.1 := by
      rw [inv_eq_iff_mul_eq_one]
      exact hc2
    have harInv :
        a.1 * (a.1 * c.1) * a.1⁻¹ = (a.1 * c.1)⁻¹ := by
      rw [haInv, mul_inv_rev, haInv, hcInv]
      calc
        a.1 * (a.1 * c.1) * a.1 =
            (a.1 * a.1) * c.1 * a.1 := by group
        _ = c.1 * a.1 := by rw [ha2]; simp
    have hakInv : a.1 * k * a.1⁻¹ = k⁻¹ := by
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
      rw [← conj_zpow, harInv, inv_zpow]
    have hb2 : (k * a.1) * (k * a.1) = 1 := by
      calc
        (k * a.1) * (k * a.1) =
            k * (a.1 * k * a.1⁻¹) * (a.1 * a.1) := by group
        _ = 1 := by rw [hakInv, ha2]; simp
    have hkOdd : Odd (orderOf k) :=
      hOdd.of_dvd_nat (orderOf_dvd_of_mem_zpowers hk)
    have hkaOdd : Odd (orderOf ((k * a.1) * a.1)) := by
      simpa only [mul_assoc, ha2, mul_one] using hkOdd
    obtain ⟨u, -, huba⟩ :=
      exists_conjugator_of_odd_orderOf_mul
        (k * a.1) a.1 hb2 ha2 hkaOdd
    have hba : IsConj (k * a.1) a.1 :=
      isConj_iff.mpr ⟨u, huba⟩
    let b : conjugateClass G t :=
      ⟨k * a.1, a.2.trans hba.symm⟩
    refine ⟨b, ?_⟩
    apply Subtype.ext
    change (k * a.1) * a.1 * (k * a.1)⁻¹ = c.1
    calc
      (k * a.1) * a.1 * (k * a.1)⁻¹ =
          k * (a.1 * a.1) * (a.1 * k⁻¹) := by
        rw [mul_inv_rev, haInv]
        group
      _ = k * a.1 * k⁻¹ := by rw [ha2]; group
      _ = c.1 := hkac
  exact ⟨Finite.injective_iff_surjective.mpr hSurjective, hSurjective⟩

/-- The orbit subtype and the packaged conjugacy class differ only in the
orientation of `IsConj`. -/
def orbitEquivConjugateClass
    {G : Type*} [Group G] (t : G) :
    MulAction.orbit (ConjAct G) t ≃ conjugateClass G t where
  toFun a := ⟨a.1, (ConjAct.mem_orbit_conjAct.mp a.2).symm⟩
  invFun a := ⟨a.1, ConjAct.mem_orbit_conjAct.mpr a.2.symm⟩
  left_inv _a := Subtype.ext rfl
  right_inv _a := Subtype.ext rfl

/-- Centralizer cosets parametrize the conjugates of `t`. -/
noncomputable def centralizerCosetsEquivConjugateClass
    {G : Type*} [Group G] (t : G) :
    (G ⧸ Subgroup.centralizer {t}) ≃ conjugateClass G t :=
  (((MulAction.orbitEquivQuotientStabilizer (ConjAct G) t).trans
      (Subgroup.quotientEquivOfEq
        (ConjAct.stabilizer_eq_centralizer t))).symm).trans
    (orbitEquivConjugateClass t)

@[simp]
theorem centralizerCosetsEquivConjugateClass_mk
    {G : Type*} [Group G] (t g : G) :
    (centralizerCosetsEquivConjugateClass t
      (g : G ⧸ Subgroup.centralizer {t})).1 =
        g * t * g⁻¹ := by
  rfl

theorem centralizerCosetsEquivConjugateClass_smul
    {G : Type*} [Group G] (t g : G)
    (q : G ⧸ Subgroup.centralizer {t}) :
    centralizerCosetsEquivConjugateClass t (g • q) =
      ⟨g * (centralizerCosetsEquivConjugateClass t q).1 * g⁻¹,
        (centralizerCosetsEquivConjugateClass t q).2.trans
          (isConj_iff.mpr ⟨g, rfl⟩)⟩ := by
  refine QuotientGroup.induction_on q ?_
  intro x
  apply Subtype.ext
  change (g * x) * t * (g * x)⁻¹ =
    g * (x * t * x⁻¹) * g⁻¹
  group

/-- For every centralizer coset `q`, conjugate involutions act on `q`
through a permutation of the full coset space. -/
theorem conjugateAction_bijective
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (q : G ⧸ Subgroup.centralizer {t}) :
    Function.Bijective
      (fun b : conjugateClass G t ↦ b.1 • q) := by
  let E := centralizerCosetsEquivConjugateClass t
  let a := E q
  have hmid := midpointMap_bijective t ht hisolated a
  have hcomm :
      E ∘ (fun b : conjugateClass G t ↦ b.1 • q) =
        midpointMap t a := by
    funext b
    rw [Function.comp_apply,
      centralizerCosetsEquivConjugateClass_smul]
    rfl
  have hcomp :
      Function.Bijective
        (E ∘ (fun b : conjugateClass G t ↦ b.1 • q)) := by
    rw [hcomm]
    exact hmid
  constructor
  · intro b c hbc
    apply hcomp.1
    exact congrArg E hbc
  · intro y
    obtain ⟨b, hb⟩ := hcomp.2 (E y)
    refine ⟨b, E.injective ?_⟩
    exact hb

/-- Pointwise, the conjugate-involution class sum on the coset permutation
module is the sum of all coordinates. -/
theorem sum_conjugateAction_apply
    {k G : Type*} [CommSemiring k] [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (f : (G ⧸ Subgroup.centralizer {t}) →₀ k)
    (y : G ⧸ Subgroup.centralizer {t}) :
    (∑ b : conjugateClass G t,
        Representation.ofMulAction k G
          (G ⧸ Subgroup.centralizer {t}) b.1 f) y =
      ∑ x : G ⧸ Subgroup.centralizer {t}, f x := by
  classical
  rw [Finset.sum_apply']
  simp_rw [Representation.ofMulAction_apply]
  have hbij :
      Function.Bijective
        (fun b : conjugateClass G t ↦ b.1⁻¹ • y) := by
    have hinv (b : conjugateClass G t) : b.1⁻¹ = b.1 := by
      apply inv_eq_self_of_orderOf_eq_two
      have ht2 : t * t = 1 := by
        simpa only [pow_two] using
          (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
      have hb2 := mul_self_eq_one_of_mem_conjugateClass ht2 b
      apply orderOf_eq_prime
      · simpa only [pow_two] using hb2
      · intro hb
        have hbOrder : orderOf b.1 = 1 := orderOf_eq_one_iff.mpr hb
        obtain ⟨c, hc⟩ := b.2
        have htOrder : orderOf t = 1 := hc.orderOf_eq.trans hbOrder
        omega
    simpa only [hinv] using conjugateAction_bijective t ht hisolated y
  exact hbij.sum_comp f

/-- Over any commutative coefficient semiring, the sum of all
conjugate-involution actions is the constant-vector operator.  It therefore
annihilates the centralizer-coset augmentation module. -/
theorem sum_conjugateAction_eq_zero_on_augmentation_of_isolated
    {k G : Type*} [CommSemiring k] [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (f : Helpers.permutationAugmentationSubrepresentation
      k G (G ⧸ Subgroup.centralizer {t})) :
    (∑ b : conjugateClass G t,
        Representation.ofMulAction k G
          (G ⧸ Subgroup.centralizer {t}) b.1) f.1 = 0 := by
  classical
  let X := G ⧸ Subgroup.centralizer {t}
  have hfSum : ∑ x : X, f.1 x = 0 := by
    have hf := f.2
    change Helpers.permutationAugmentation k G X f.1 = 0 at hf
    rw [Helpers.permutationAugmentation_apply,
      Finsupp.linearCombination_apply,
      Finsupp.sum_fintype f.1 (fun _ r => r • (1 : k)) (by simp)] at hf
    simpa only [smul_eq_mul, mul_one] using hf
  ext y
  rw [LinearMap.sum_apply]
  rw [sum_conjugateAction_apply t ht hisolated f.1 y, hfSum]
  rfl

/-- The class-sum annihilation theorem specialized to the unique involution
of a Sylow `2`-subgroup. -/
theorem sum_conjugateAction_eq_zero_on_augmentation
    {k G : Type*} [CommSemiring k] [Group G] [Finite G]
    (P : Sylow 2 G)
    (t : G) (htP : t ∈ (P : Subgroup G)) (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (f : Helpers.permutationAugmentationSubrepresentation
      k G (G ⧸ Subgroup.centralizer {t})) :
    (∑ b : conjugateClass G t,
        Representation.ofMulAction k G
          (G ⧸ Subgroup.centralizer {t}) b.1) f.1 = 0 :=
  sum_conjugateAction_eq_zero_on_augmentation_of_isolated t ht
    (Helpers.unique_involution_sylow_isolated P t htP ht hunique) f

end Submission.ClassSum
