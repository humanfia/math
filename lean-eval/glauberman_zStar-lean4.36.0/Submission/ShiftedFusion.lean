import Submission.InvolutionProduct

namespace Submission

open scoped Pointwise

noncomputable def shiftedInvolution
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) : G :=
  t * halfOrderPower t P X ht1 ht2 g

private theorem involution_commutes_halfOrderPower
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    t * halfOrderPower t P X ht1 ht2 g =
      halfOrderPower t P X ht1 ht2 g * t := by
  have htC := left_involution_mem_halfOrderCentralizer t P X ht1 ht2 g
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff] at htC
  exact (htC _ (Subgroup.mem_zpowers _)).symm

theorem shiftedInvolution_isInvolution
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    shiftedInvolution t P X ht1 ht2 g ≠ 1 ∧
      shiftedInvolution t P X ht1 ht2 g *
        shiftedInvolution t P X ht1 ht2 g = 1 := by
  have hcomm := involution_commutes_halfOrderPower t P X ht1 ht2 g
  have hsq : shiftedInvolution t P X ht1 ht2 g *
      shiftedInvolution t P X ht1 ht2 g = 1 := by
    rw [shiftedInvolution]
    calc
      (t * halfOrderPower t P X ht1 ht2 g) *
          (t * halfOrderPower t P X ht1 ht2 g) =
        t * (halfOrderPower t P X ht1 ht2 g * t) *
          halfOrderPower t P X ht1 ht2 g := by group
      _ = t * (t * halfOrderPower t P X ht1 ht2 g) *
          halfOrderPower t P X ht1 ht2 g := by rw [← hcomm]
      _ = (t * t) *
          (halfOrderPower t P X ht1 ht2 g *
            halfOrderPower t P X ht1 ht2 g) := by group
      _ = 1 := by rw [ht2, halfOrderPower_sq]; simp
  refine ⟨?_, hsq⟩
  intro hshift
  have hu_eq_t : halfOrderPower t P X ht1 ht2 g = t := by
    calc
      halfOrderPower t P X ht1 ht2 g =
          1 * halfOrderPower t P X ht1 ht2 g := by simp
      _ = (t * t) * halfOrderPower t P X ht1 ht2 g := by rw [ht2]
      _ = t * shiftedInvolution t P X ht1 ht2 g := by
        rw [shiftedInvolution]
        group
      _ = t := by rw [hshift]; simp
  let b := g * X.1 * g⁻¹
  have hb1 : b ≠ 1 := by
    intro hb
    apply X.2.2.1
    calc
      (X.1 : G) = g⁻¹ * b * g := by dsimp only [b]; group
      _ = 1 := by rw [hb]; simp
  have hb2 : b * b = 1 := by
    dsimp only [b]
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  have htb : t * b = b * t := by
    have hright := right_involution_mem_halfOrderCentralizer
      t P X ht1 ht2 g
    rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff] at hright
    have hub := hright _ (Subgroup.mem_zpowers
      (halfOrderPower t P X ht1 ht2 g))
    simpa only [b, hu_eq_t] using hub
  have hr1 : involutionProduct t P X g ≠ 1 := by
    intro hr
    have hbt : b = t := by
      calc
        b = 1 * b := by simp
        _ = (t * t) * b := by rw [ht2]
        _ = t * involutionProduct t P X g := by
          dsimp only [involutionProduct, b]
          group
        _ = t := by rw [hr]; simp
    apply X.2.2.2.2
    exact (isConj_iff.mpr ⟨g, by simpa only [b] using hbt⟩).symm
  have hr2 : involutionProduct t P X g * involutionProduct t P X g = 1 := by
    dsimp only [involutionProduct, b]
    calc
      (t * b) * (t * b) = t * (b * t) * b := by group
      _ = t * (t * b) * b := by rw [← htb]
      _ = (t * t) * (b * b) := by group
      _ = 1 := by rw [ht2, hb2]; simp
  have horder : orderOf (involutionProduct t P X g) = 2 :=
    orderOf_eq_two_of_involution _ hr1 hr2
  have hhalf : halfOrderExponent t P X ht1 ht2 g = 1 := by
    have := orderOf_involutionProduct_eq_two_mul_halfOrderExponent
      t P X ht1 ht2 g
    rw [horder] at this
    omega
  have hu_eq_product : halfOrderPower t P X ht1 ht2 g =
      involutionProduct t P X g := by
    rw [halfOrderPower, hhalf, pow_one]
  have ht_eq_product : t = involutionProduct t P X g :=
    hu_eq_t.symm.trans hu_eq_product
  apply hb1
  exact (mul_left_cancel (show t * 1 = t * b by
    simpa only [mul_one, involutionProduct, b] using ht_eq_product)).symm

private theorem shifted_product_eq_pow_succ
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    shiftedInvolution t P X ht1 ht2 g * (g * X.1 * g⁻¹) =
      involutionProduct t P X g ^
        (halfOrderExponent t P X ht1 ht2 g + 1) := by
  rw [shiftedInvolution, involution_commutes_halfOrderPower, mul_assoc]
  change halfOrderPower t P X ht1 ht2 g * involutionProduct t P X g = _
  rw [halfOrderPower, pow_succ]

noncomputable def shiftedProductInHalfOrderCentralizer
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (_hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (_R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (_hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) _R) :
    halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g :=
  ⟨shiftedInvolution t P X hcounter.1 hcounter.2.1 g * (g * X.1 * g⁻¹), by
    rw [shifted_product_eq_pow_succ]
    rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
    intro z hz
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ((Commute.pow_pow_self (involutionProduct t P X g)
      (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1)
      (halfOrderExponent t P X hcounter.1 hcounter.2.1 g)).zpow_right i).symm.eq⟩

theorem shifted_involution_product_mem_oddCore
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    shiftedProductInHalfOrderCentralizer
        hsmaller t P hcounter hcore X g R hRweak ∈
      oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) := by
  have hmem := involutionProduct_pow_half_succ_mem_oddCore
    hsmaller t P hcounter hcore X g R hRweak
  convert hmem using 1
  apply Subtype.ext
  exact shifted_product_eq_pow_succ
    t P X hcounter.1 hcounter.2.1 g

theorem zpowers_shifted_involution_product_le_oddCore
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    Subgroup.zpowers (shiftedProductInHalfOrderCentralizer
      hsmaller t P hcounter hcore X g R hRweak) ≤
        oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) := by
  apply Subgroup.zpowers_le.mpr
  exact shifted_involution_product_mem_oddCore
    hsmaller t P hcounter hcore X g R hRweak

theorem odd_orderOf_shifted_involution_product
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    Odd (orderOf
      (shiftedInvolution t P X hcounter.1 hcounter.2.1 g *
        (g * X.1 * g⁻¹))) := by
  let H := halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g
  let v : H := shiftedProductInHalfOrderCentralizer
    hsmaller t P hcounter hcore X g R hRweak
  have hvodd : Odd (orderOf v) := Odd.of_dvd_nat
    (odd_card_oddCore
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (Subgroup.orderOf_dvd_natCard
      (oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
      (shifted_involution_product_mem_oddCore
        hsmaller t P hcounter hcore X g R hRweak))
  have hvcoe : (v : G) =
      shiftedInvolution t P X hcounter.1 hcounter.2.1 g *
        (g * X.1 * g⁻¹) := rfl
  rw [← hvcoe, Subgroup.orderOf_coe]
  exact hvodd

theorem isConj_shifted_second
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    IsConj (shiftedInvolution t P X hcounter.1 hcounter.2.1 g)
      (g * X.1 * g⁻¹) := by
  have hshift := shiftedInvolution_isInvolution
    t P X hcounter.1 hcounter.2.1 g
  have hright1 : g * X.1 * g⁻¹ ≠ 1 := by
    intro h
    apply X.2.2.1
    calc
      (X.1 : G) = g⁻¹ * (g * X.1 * g⁻¹) * g := by group
      _ = 1 := by rw [h]; simp
  have hright2 : (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) = 1 := by
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  exact isConj_of_odd_orderOf_mul hshift.1 hshift.2 hright1 hright2
    (odd_orderOf_shifted_involution_product
      hsmaller t P hcounter hcore X g R hRweak)

theorem exists_conjugator_second_to_shifted
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    ∃ z : G, z⁻¹ * X.1 * z =
      shiftedInvolution t P X hcounter.1 hcounter.2.1 g := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_shifted_second
    hsmaller t P hcounter hcore X g R hRweak)
  refine ⟨g⁻¹ * c, ?_⟩
  calc
    (g⁻¹ * c)⁻¹ * X.1 * (g⁻¹ * c) =
        c⁻¹ * (g * X.1 * g⁻¹) * c := by group
    _ = c⁻¹ *
        (c * shiftedInvolution t P X hcounter.1 hcounter.2.1 g * c⁻¹) *
          c := by rw [hc]
    _ = shiftedInvolution t P X hcounter.1 hcounter.2.1 g := by group

def shiftedConjugate {G : Type*} [Group G] (t z : G) : G :=
  z⁻¹ * t * z

def shiftedCentralizer {G : Type*} [Group G] (t u : G) : Subgroup G :=
  Subgroup.centralizer {t * u}

theorem shiftedConjugate_mem_shiftedCentralizer
    {G : Type*} [Group G] (t x u z : G)
    (hz : z⁻¹ * x * z = t * u) (htx : t * x = x * t) :
    shiftedConjugate t z ∈ shiftedCentralizer t u := by
  rw [shiftedCentralizer, (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  rw [← hz]
  dsimp only [shiftedConjugate]
  calc
    (z⁻¹ * t * z) * (z⁻¹ * x * z) = z⁻¹ * (t * x) * z := by group
    _ = z⁻¹ * (x * t) * z := by rw [htx]
    _ = (z⁻¹ * x * z) * (z⁻¹ * t * z) := by group

theorem involution_mem_shiftedCentralizer
    {G : Type*} [Group G] (t u : G) (htu : t * u = u * t) :
    t ∈ shiftedCentralizer t u := by
  rw [shiftedCentralizer, (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
  calc
    t * (t * u) = t * (u * t) := by rw [← htu]
    _ = (t * u) * t := by rw [mul_assoc]

theorem shifted_involution_ne_one
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    shiftedInvolution t P X ht1 ht2 g ≠ 1 :=
  (shiftedInvolution_isInvolution t P X ht1 ht2 g).1

theorem shiftedCentralizer_ne_top
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G) :
    shiftedCentralizer t
      (halfOrderPower t P X hcounter.1 hcounter.2.1 g) ≠ ⊤ := by
  intro htop
  have hscenter : shiftedInvolution t P X hcounter.1 hcounter.2.1 g ∈
      Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : y ∈ shiftedCentralizer t
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g) := by
      rw [htop]
      exact Subgroup.mem_top y
    rw [shiftedCentralizer, (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))] at hy
    simpa only [shiftedInvolution] using hy
  rw [center_eq_bot_of_weakZStar_counterexample
    hsmaller t P hcounter hcore] at hscenter
  exact shifted_involution_ne_one t P X hcounter.1 hcounter.2.1 g (by
    simpa using hscenter)

theorem exists_shiftedCentralizer_sylow_involution
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (_hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G) :
    ∃ htH : t ∈ shiftedCentralizer t
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g),
      ∃ R : Sylow 2 (shiftedCentralizer t
          (halfOrderPower t P X hcounter.1 hcounter.2.1 g)),
        WeaklyClosedIn (⟨t, htH⟩ : shiftedCentralizer t
          (halfOrderPower t P X hcounter.1 hcounter.2.1 g)) R := by
  have hcomm := involution_commutes_halfOrderPower
    t P X hcounter.1 hcounter.2.1 g
  let htH := involution_mem_shiftedCentralizer t
    (halfOrderPower t P X hcounter.1 hcounter.2.1 g) hcomm
  exact ⟨htH, exists_sylow_weaklyClosedIn_subgroup
    t P hcounter.1 hcounter.2.1 hcounter.2.2.1
    (shiftedCentralizer t
      (halfOrderPower t P X hcounter.1 hcounter.2.1 g)) htH⟩

theorem weaklyClosedIn_commute_of_mem
    {G : Type*} [Group G] (t x : G) (P : Subgroup G)
    (hweak : WeaklyClosedIn t P) (hxP : x ∈ P) : t * x = x * t := by
  have hconj_mem : x * t * x⁻¹ ∈ P :=
    P.mul_mem (P.mul_mem hxP hweak.1) (P.inv_mem hxP)
  exact (mul_inv_eq_iff_eq_mul.mp (hweak.2 x hconj_mem)).symm

theorem exists_shiftedCentralizer_sylow_conjugate
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (_hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g z : G)
    (hz : z⁻¹ * X.1 * z = t *
      halfOrderPower t P X hcounter.1 hcounter.2.1 g) :
    ∃ hsH : shiftedConjugate t z ∈ shiftedCentralizer t
        (halfOrderPower t P X hcounter.1 hcounter.2.1 g),
      ∃ S : Sylow 2 (shiftedCentralizer t
          (halfOrderPower t P X hcounter.1 hcounter.2.1 g)),
        WeaklyClosedIn (⟨shiftedConjugate t z, hsH⟩ : shiftedCentralizer t
          (halfOrderPower t P X hcounter.1 hcounter.2.1 g)) S := by
  have htx := weaklyClosedIn_commute_of_mem
    t X.1 P hcounter.2.2.1 X.2.1
  let hsH := shiftedConjugate_mem_shiftedCentralizer
    t X.1 (halfOrderPower t P X hcounter.1 hcounter.2.1 g) z hz htx
  have hweakConj : WeaklyClosedIn (shiftedConjugate t z)
      ((z⁻¹ • P : Sylow 2 G) : Subgroup G) := by
    simpa only [shiftedConjugate, inv_inv] using
      (weaklyClosedIn_smul t P hcounter.2.2.1 z⁻¹)
  have hs1 : shiftedConjugate t z ≠ 1 := by
    intro hs
    apply hcounter.1
    calc
      t = z * shiftedConjugate t z * z⁻¹ := by
        dsimp only [shiftedConjugate]
        group
      _ = 1 := by rw [hs]; simp
  have hs2 : shiftedConjugate t z * shiftedConjugate t z = 1 := by
    dsimp only [shiftedConjugate]
    calc
      (z⁻¹ * t * z) * (z⁻¹ * t * z) = z⁻¹ * (t * t) * z := by group
      _ = 1 := by rw [hcounter.2.1]; simp
  exact ⟨hsH, exists_sylow_weaklyClosedIn_subgroup
    (shiftedConjugate t z) (z⁻¹ • P) hs1 hs2 hweakConj
    (shiftedCentralizer t
      (halfOrderPower t P X hcounter.1 hcounter.2.1 g)) hsH⟩

theorem quotient_oddCore_involution_mem_center
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (H : Subgroup G) (hH : H ≠ ⊤) (tH : H)
    (ht1 : tH ≠ 1) (ht2 : tH * tH = 1)
    (R : Sylow 2 H) (hRweak : WeaklyClosedIn tH R) :
    QuotientGroup.mk' (oddCore H) tH ∈
      Subgroup.center (H ⧸ oddCore H) := by
  letI : Fintype H := Fintype.ofFinite H
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hH)
  have hcard : Nat.card H < Nat.card G := Finite.card_subtype_lt hx
  have hconclusion := hsmaller H hcard tH R ht1 ht2 hRweak
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (oddCore H) q
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply (QuotientGroup.eq_one_iff
    (N := oddCore H) (y * tH * y⁻¹ * tH⁻¹)).mpr
  exact hconclusion y

theorem quotient_oddCore_conjugate_mem_center
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (H : Subgroup G) (hH : H ≠ ⊤) (sH : H)
    (hs1 : sH ≠ 1) (hs2 : sH * sH = 1)
    (S : Sylow 2 H) (hSweak : WeaklyClosedIn sH S) :
    QuotientGroup.mk' (oddCore H) sH ∈
      Subgroup.center (H ⧸ oddCore H) :=
  quotient_oddCore_involution_mem_center
    hsmaller H hH sH hs1 hs2 S hSweak

theorem zpowers_quotient_conjugate_isPGroup
    {H : Type*} [Group H] [Finite H]
    (s : H) (hs2 : s * s = 1) :
    IsPGroup 2
      (Subgroup.zpowers (QuotientGroup.mk' (oddCore H) s)) := by
  have hq2 : QuotientGroup.mk' (oddCore H) s *
      QuotientGroup.mk' (oddCore H) s = 1 := by
    rw [← map_mul, hs2, map_one]
  by_cases hq1 : QuotientGroup.mk' (oddCore H) s = 1
  · apply IsPGroup.of_card (n := 0)
    rw [Nat.card_zpowers, orderOf_eq_one_iff.mpr hq1, pow_zero]
  · exact second_involution_zpowers_isPGroup
      (QuotientGroup.mk' (oddCore H) s) hq1 hq2

theorem zpowers_quotient_conjugate_normal
    {H : Type*} [Group H] [Finite H] (s : H)
    (hcenter : QuotientGroup.mk' (oddCore H) s ∈
      Subgroup.center (H ⧸ oddCore H)) :
    (Subgroup.zpowers (QuotientGroup.mk' (oddCore H) s)).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hcomm : Commute g (QuotientGroup.mk' (oddCore H) s) :=
    Subgroup.mem_center_iff.mp hcenter g
  have hcommPow := hcomm.zpow_right i
  have heq : g * QuotientGroup.mk' (oddCore H) s ^ i * g⁻¹ =
      QuotientGroup.mk' (oddCore H) s ^ i := by
    calc
      g * QuotientGroup.mk' (oddCore H) s ^ i * g⁻¹ =
          QuotientGroup.mk' (oddCore H) s ^ i * g * g⁻¹ := by
            rw [hcommPow.eq]
      _ = QuotientGroup.mk' (oddCore H) s ^ i := by simp
  rw [heq]
  exact (Subgroup.zpowers (QuotientGroup.mk' (oddCore H) s)).zpow_mem
    (Subgroup.mem_zpowers (QuotientGroup.mk' (oddCore H) s)) i

theorem quotient_conjugate_zpowers_le_quotientSylow
    {H : Type*} [Group H] [Finite H]
    (R : Sylow 2 H) (s : H)
    (hnormal : (Subgroup.zpowers
      (QuotientGroup.mk' (oddCore H) s)).Normal)
    (hp : IsPGroup 2 (Subgroup.zpowers
      (QuotientGroup.mk' (oddCore H) s))) :
    Subgroup.zpowers (QuotientGroup.mk' (oddCore H) s) ≤
      quotientSylow (oddCore H) R := by
  letI : (Subgroup.zpowers
      (QuotientGroup.mk' (oddCore H) s)).Normal := hnormal
  exact hp.le_sylow_of_normal (quotientSylow (oddCore H) R)

theorem exists_sylow_lift_conjugate
    {H : Type*} [Group H] [Finite H]
    (R : Sylow 2 H) (s : H)
    (hle : Subgroup.zpowers (QuotientGroup.mk' (oddCore H) s) ≤
      quotientSylow (oddCore H) R) :
    ∃ r : R, QuotientGroup.mk' (oddCore H) (r : H) =
      QuotientGroup.mk' (oddCore H) s := by
  have hmem := hle (Subgroup.mem_zpowers
    (QuotientGroup.mk' (oddCore H) s))
  rw [coe_quotientSylow] at hmem
  obtain ⟨r, hrR, hrq⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨r, hrR⟩, hrq⟩

theorem sylow_lift_sq
    {H : Type*} [Group H] [Finite H]
    (R : Sylow 2 H) (s : H) (hs2 : s * s = 1) (r : R)
    (hrq : QuotientGroup.mk' (oddCore H) (r : H) =
      QuotientGroup.mk' (oddCore H) s) :
    (r : H) * (r : H) = 1 := by
  have hr2R : (r : H) * (r : H) ∈ R := R.mul_mem r.property r.property
  have hr2O : (r : H) * (r : H) ∈ oddCore H := by
    apply (QuotientGroup.eq_one_iff
      (N := oddCore H) ((r : H) * (r : H))).mp
    calc
      QuotientGroup.mk' (oddCore H) ((r : H) * (r : H)) =
          QuotientGroup.mk' (oddCore H) s *
            QuotientGroup.mk' (oddCore H) s := by rw [map_mul, hrq]
      _ = 1 := by rw [← map_mul, hs2, map_one]
  exact Subgroup.disjoint_def.mp
    (sylow_disjoint_of_odd_card R (oddCore H) (odd_card_oddCore H))
    hr2R hr2O

theorem sylow_lift_ne_one
    {H : Type*} [Group H] [Finite H]
    (R : Sylow 2 H) (s : H) (hs1 : s ≠ 1) (hs2 : s * s = 1)
    (r : R) (hrq : QuotientGroup.mk' (oddCore H) (r : H) =
      QuotientGroup.mk' (oddCore H) s) : (r : H) ≠ 1 := by
  have hsorder : orderOf s = 2 := orderOf_eq_two_of_involution s hs1 hs2
  have hqs1 : QuotientGroup.mk' (oddCore H) s ≠ 1 :=
    quotient_involution_ne_one (oddCore H) (odd_card_oddCore H) s hsorder
  intro hr1
  apply hqs1
  rw [← hrq, hr1, map_one]

theorem conjugate_div_lift_mem_oddCore
    {H : Type*} [Group H] [Finite H] (s r : H)
    (hrq : QuotientGroup.mk' (oddCore H) r =
      QuotientGroup.mk' (oddCore H) s) :
    s / r ∈ oddCore H := by
  apply QuotientGroup.eq_iff_div_mem.mp
  exact hrq.symm

theorem oddCore_isConj_conjugate_lift
    {H : Type*} [Group H] [Finite H]
    (s r : H) (hs2 : s * s = 1) (hr2 : r * r = 1)
    (hsr : s / r ∈ oddCore H) : IsConj s r := by
  obtain ⟨k, hk⟩ := involutions_conjugate_of_div_mem_odd_subgroup
    (oddCore H) (odd_card_oddCore H) hr2 hs2 hsr
  exact isConj_iff.mpr ⟨k, hk⟩

theorem lift_isConj_involution
    {G : Type*} [Group G] (H : Subgroup G)
    (s r : H) (t z : G)
    (hsdef : (s : G) = z⁻¹ * t * z) (hconj : IsConj s r) :
    IsConj (r : G) t := by
  obtain ⟨a, ha⟩ := isConj_iff.mp hconj
  have hsr : IsConj (s : G) (r : G) := by
    apply isConj_iff.mpr
    exact ⟨(a : G), congrArg Subtype.val ha⟩
  have hst : IsConj (s : G) t := by
    apply isConj_iff.mpr
    refine ⟨z, ?_⟩
    rw [hsdef]
    group
  exact hsr.symm.trans hst

theorem exists_ambient_sylow_extension
    {G : Type*} [Group G] (H : Subgroup G) (R : Sylow 2 H) :
    ∃ Q : Sylow 2 G, (Q : Subgroup G).comap H.subtype = R :=
  R.exists_comap_subtype_eq

theorem involution_mem_ambient_sylow
    {G : Type*} [Group G] (H : Subgroup G) (R : Sylow 2 H)
    (Q : Sylow 2 G) (hQ : (Q : Subgroup G).comap H.subtype = R)
    (t : G) (htH : t ∈ H) (htR : (⟨t, htH⟩ : H) ∈ R) : t ∈ Q := by
  have ht : (⟨t, htH⟩ : H) ∈ (Q : Subgroup G).comap H.subtype := by
    rw [hQ]
    exact htR
  exact ht

theorem sylow_lift_mem_ambient_sylow
    {G : Type*} [Group G] (H : Subgroup G) (R : Sylow 2 H)
    (Q : Sylow 2 G) (hQ : (Q : Subgroup G).comap H.subtype = R)
    (r : R) : (r : G) ∈ Q := by
  have hr : (r : H) ∈ (Q : Subgroup G).comap H.subtype := by
    rw [hQ]
    exact r.property
  exact hr

theorem weaklyClosedIn_ambient_sylow_extension
    {G : Type*} [Group G] [Fintype G]
    (t : G) (P Q : Sylow 2 G) (hweak : WeaklyClosedIn t P)
    (htQ : t ∈ Q) : WeaklyClosedIn t Q :=
  weaklyClosedIn_sylow_of_weaklyClosedIn t P Q hweak htQ

theorem sylow_lift_eq_involution
    {G : Type*} [Group G] (t r : G) (Q : Subgroup G)
    (hweak : WeaklyClosedIn t Q) (hrQ : r ∈ Q)
    (hrconj : IsConj r t) : r = t := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hrconj.symm
  have heq := hweak.2 g (hg ▸ hrQ)
  rwa [hg] at heq

theorem conjugate_mul_involution_mem_oddCore
    {H : Type*} [Group H] (s r t : H)
    (hsr : s / r ∈ oddCore H) (hrt : r = t) (htinv : t⁻¹ = t) :
    s * t ∈ oddCore H := by
  subst r
  simpa only [div_eq_mul_inv, htinv] using hsr

theorem odd_orderOf_conjugate_mul_involution
    {H : Type*} [Group H] [Finite H] (s t : H)
    (hst : s * t ∈ oddCore H) : Odd (orderOf (s * t)) := by
  exact Odd.of_dvd_nat (odd_card_oddCore H)
    (Subgroup.orderOf_dvd_natCard (oddCore H) hst)

theorem exists_centralizer_conjugator_to_involution
    {H : Type*} [Group H] [Finite H]
    (s t : H) (hs1 : s ≠ 1) (hs2 : s * s = 1)
    (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hodd : Odd (orderOf (s * t))) :
    ∃ a : H, a⁻¹ * s * a = t := by
  obtain ⟨c, hc⟩ := isConj_iff.mp
    (isConj_of_odd_orderOf_mul hs1 hs2 ht1 ht2 hodd)
  exact ⟨c⁻¹, by simpa using hc⟩

theorem isConj_involution_mul_second_halfOrderPower
    {G : Type*} [Group G] (t x u z a : G)
    (ht2 : t * t = 1)
    (hz : z⁻¹ * x * z = t * u)
    (haC : a ∈ shiftedCentralizer t u)
    (ha : a⁻¹ * shiftedConjugate t z * a = t) :
    IsConj (t * x) u := by
  have hcomm : a * (t * u) = (t * u) * a := by
    rw [shiftedCentralizer, (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))] at haC
    exact haC
  have hfix : a⁻¹ * (t * u) * a = t * u := by
    calc
      a⁻¹ * (t * u) * a = a⁻¹ * ((t * u) * a) := by rw [mul_assoc]
      _ = a⁻¹ * (a * (t * u)) := by rw [← hcomm]
      _ = t * u := by group
  apply isConj_iff.mpr
  refine ⟨a⁻¹ * z⁻¹, ?_⟩
  calc
    (a⁻¹ * z⁻¹) * (t * x) * (a⁻¹ * z⁻¹)⁻¹ =
        a⁻¹ * shiftedConjugate t z *
          (z⁻¹ * x * z) * a := by
            dsimp only [shiftedConjugate]
            group
    _ = (a⁻¹ * shiftedConjugate t z * a) *
        (a⁻¹ * (t * u) * a) := by rw [hz]; group
    _ = t * (t * u) := by rw [ha, hfix]
    _ = u := by rw [← mul_assoc, ht2, one_mul]

theorem isConj_involution_mul_second_halfOrderPower_of_counterexample
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    IsConj (t * X.1)
      (halfOrderPower t P X hcounter.1 hcounter.2.1 g) := by
  let u := halfOrderPower t P X hcounter.1 hcounter.2.1 g
  let H := shiftedCentralizer t u
  obtain ⟨z, hz⟩ := exists_conjugator_second_to_shifted
    hsmaller t P hcounter hcore X g R hRweak
  have hz' : z⁻¹ * X.1 * z = t * u := by
    simpa only [u, shiftedInvolution] using hz
  obtain ⟨htH, Rt, hRtweak⟩ :=
    exists_shiftedCentralizer_sylow_involution
      hsmaller t P hcounter hcore X g
  obtain ⟨hsH, Ss, hSsweak⟩ :=
    exists_shiftedCentralizer_sylow_conjugate
      hsmaller t P hcounter hcore X g z hz'
  have hH : H ≠ ⊤ := by
    simpa only [H, u] using
      (shiftedCentralizer_ne_top hsmaller t P hcounter hcore X g)
  let tH : H := ⟨t, by simpa only [H, u] using htH⟩
  let sH : H := ⟨shiftedConjugate t z, by simpa only [H, u] using hsH⟩
  have htH1 : tH ≠ 1 := by
    intro ht
    exact hcounter.1 (congrArg Subtype.val ht)
  have htH2 : tH * tH = 1 := Subtype.ext hcounter.2.1
  have hsH1 : sH ≠ 1 := by
    intro hs
    apply hcounter.1
    have hsval : shiftedConjugate t z = 1 := congrArg Subtype.val hs
    calc
      t = z * shiftedConjugate t z * z⁻¹ := by
        dsimp only [shiftedConjugate]
        group
      _ = 1 := by rw [hsval]; simp
  have hsH2 : sH * sH = 1 := by
    apply Subtype.ext
    dsimp only [sH, shiftedConjugate]
    calc
      (z⁻¹ * t * z) * (z⁻¹ * t * z) = z⁻¹ * (t * t) * z := by group
      _ = 1 := by rw [hcounter.2.1]; simp
  have hSsweak' : WeaklyClosedIn sH Ss := by
    simpa only [sH, H, u] using hSsweak
  have hscenter := quotient_oddCore_conjugate_mem_center
    hsmaller H hH sH hsH1 hsH2 Ss hSsweak'
  have hsp := zpowers_quotient_conjugate_isPGroup sH hsH2
  have hsn := zpowers_quotient_conjugate_normal sH hscenter
  have hsle := quotient_conjugate_zpowers_le_quotientSylow Rt sH hsn hsp
  obtain ⟨r, hrq⟩ := exists_sylow_lift_conjugate Rt sH hsle
  have hr2 : (r : H) * (r : H) = 1 := sylow_lift_sq Rt sH hsH2 r hrq
  have hsr : sH / (r : H) ∈ oddCore H :=
    conjugate_div_lift_mem_oddCore sH r hrq
  have hsrconj : IsConj sH (r : H) :=
    oddCore_isConj_conjugate_lift sH r hsH2 hr2 hsr
  have hrconj : IsConj (r : G) t := by
    apply lift_isConj_involution H sH (r : H) t z
    · rfl
    · exact hsrconj
  obtain ⟨Q, hQ⟩ := exists_ambient_sylow_extension H Rt
  have htRt : tH ∈ Rt := by
    have htHeq : tH = (⟨t, htH⟩ : H) := Subtype.ext rfl
    rw [htHeq]
    exact hRtweak.1
  have htQ : t ∈ Q := involution_mem_ambient_sylow
    H Rt Q hQ t tH.property htRt
  have hrQ : (r : G) ∈ Q := sylow_lift_mem_ambient_sylow H Rt Q hQ r
  have hQweak := weaklyClosedIn_ambient_sylow_extension
    t P Q hcounter.2.2.1 htQ
  have hrt : (r : G) = t :=
    sylow_lift_eq_involution t r Q hQweak hrQ hrconj
  have hrtH : (r : H) = tH := Subtype.ext hrt
  have htinv : tH⁻¹ = tH := by
    apply Subtype.ext
    exact (eq_inv_of_mul_eq_one_left hcounter.2.1).symm
  have hst : sH * tH ∈ oddCore H :=
    conjugate_mul_involution_mem_oddCore sH r tH hsr hrtH htinv
  have hodd : Odd (orderOf (sH * tH)) :=
    odd_orderOf_conjugate_mul_involution sH tH hst
  obtain ⟨a, ha⟩ := exists_centralizer_conjugator_to_involution
    sH tH hsH1 hsH2 htH1 htH2 hodd
  have ha' : (a : G)⁻¹ * shiftedConjugate t z * (a : G) = t := by
    exact congrArg Subtype.val ha
  simpa only [u] using
    (isConj_involution_mul_second_halfOrderPower
      t X.1 u z (a : G) hcounter.2.1 hz'
      (by simpa only [H] using a.property) ha')

end Submission
