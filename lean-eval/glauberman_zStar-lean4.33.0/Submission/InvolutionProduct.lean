import Submission.WeakZStar

namespace Submission

theorem second_involution_zpowers_isPGroup
    {G : Type*} [Group G] [Finite G]
    (x : G) (hx1 : x ≠ 1) (hx2 : x * x = 1) :
    IsPGroup 2 (Subgroup.zpowers x) := by
  have hxorder : orderOf x = 2 := orderOf_eq_two_of_involution x hx1 hx2
  rw [IsPGroup.iff_card]
  refine ⟨1, ?_⟩
  rw [Nat.card_zpowers, hxorder, pow_one]

theorem second_involution_not_conj_involution
    {G : Type*} [Group G] (t x : G) (hxt : ¬ IsConj t x) :
    ¬ IsConj x t := by
  exact fun h ↦ hxt h.symm

theorem second_involution_not_conj_one
    {G : Type*} [Group G] (x : G) (hx1 : x ≠ 1) : ¬ IsConj x 1 := by
  simpa using hx1

theorem isConj_of_odd_orderOf_mul
    {G : Type*} [Group G] [Finite G] {a b : G}
    (_ha1 : a ≠ 1) (ha2 : a * a = 1)
    (_hb1 : b ≠ 1) (hb2 : b * b = 1)
    (hodd : Odd (orderOf (a * b))) : IsConj a b := by
  obtain ⟨k, hk⟩ := hodd
  let r := a * b
  have hainv : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha2).symm
  have hbinv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb2).symm
  have har : a * r * a⁻¹ = r⁻¹ := by
    calc
      a * r * a⁻¹ = a * (a * b) * a := by rw [hainv]
      _ = b * a := by rw [← mul_assoc, ha2, one_mul]
      _ = r⁻¹ := by
        dsimp only [r]
        rw [mul_inv_rev, hainv, hbinv]
  have hpowinv : (r ^ k)⁻¹ = a * r ^ k * a := by
    calc
      (r ^ k)⁻¹ = a * r ^ k * a⁻¹ := by
        rw [← conj_pow, har, inv_pow]
      _ = a * r ^ k * a := by rw [hainv]
  have hrpow : r ^ (2 * k + 1) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one r
  have h2k : r ^ (2 * k) = r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc
      r * r ^ (2 * k) = r ^ (2 * k + 1) := by group
      _ = 1 := hrpow
  apply isConj_iff.mpr
  refine ⟨r ^ k, ?_⟩
  rw [hpowinv]
  calc
    r ^ k * a * (a * r ^ k * a) =
        r ^ k * (a * a) * r ^ k * a := by group
    _ = r ^ k * r ^ k * a := by rw [ha2]; simp
    _ = r ^ (2 * k) * a := by group
    _ = r⁻¹ * a := by rw [h2k]
    _ = b := by
      dsimp only [r]
      rw [mul_inv_rev, hbinv, hainv, mul_assoc, ha2, mul_one]

def involutionProduct
    {G : Type*} [Group G] (t : G) (P : Subgroup G)
    (X : SecondInvolutionWitness t P) (g : G) : G :=
  t * (g * X.1 * g⁻¹)

theorem even_orderOf_involutionProduct
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    Even (orderOf (involutionProduct t P X g)) := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  let xg : G := g * X.1 * g⁻¹
  have hxg1 : xg ≠ 1 := by
    intro hxg
    apply X.2.2.1
    calc
      (X.1 : G) = g⁻¹ * xg * g := by dsimp only [xg]; group
      _ = 1 := by rw [hxg]; simp
  have hxg2 : xg * xg = 1 := by
    dsimp only [xg]
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  have hconj : IsConj t xg :=
    isConj_of_odd_orderOf_mul ht1 ht2 hxg1 hxg2 (by
      simpa only [involutionProduct, xg] using hodd)
  have hXxg : IsConj X.1 xg := isConj_iff.mpr ⟨g, rfl⟩
  exact X.2.2.2.2 (hconj.trans hXxg.symm)

noncomputable def halfOrderExponent
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) : ℕ :=
  (even_orderOf_involutionProduct t P X ht1 ht2 g).choose

theorem orderOf_involutionProduct_eq_two_mul_halfOrderExponent
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    orderOf (involutionProduct t P X g) =
      2 * halfOrderExponent t P X ht1 ht2 g := by
  calc
    orderOf (involutionProduct t P X g) =
        halfOrderExponent t P X ht1 ht2 g +
          halfOrderExponent t P X ht1 ht2 g :=
      (even_orderOf_involutionProduct t P X ht1 ht2 g).choose_spec
    _ = 2 * halfOrderExponent t P X ht1 ht2 g := by omega

theorem halfOrderExponent_pos
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    0 < halfOrderExponent t P X ht1 ht2 g := by
  have horder := orderOf_pos (involutionProduct t P X g)
  rw [orderOf_involutionProduct_eq_two_mul_halfOrderExponent
    t P X ht1 ht2 g] at horder
  omega

noncomputable def halfOrderPower
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) : G :=
  involutionProduct t P X g ^ halfOrderExponent t P X ht1 ht2 g

theorem halfOrderPower_sq
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderPower t P X ht1 ht2 g *
      halfOrderPower t P X ht1 ht2 g = 1 := by
  rw [← pow_two, halfOrderPower, ← pow_mul]
  rw [mul_comm, ← orderOf_involutionProduct_eq_two_mul_halfOrderExponent
    t P X ht1 ht2 g]
  exact pow_orderOf_eq_one _

theorem halfOrderPower_ne_one
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderPower t P X ht1 ht2 g ≠ 1 := by
  intro hone
  have hdvd : orderOf (involutionProduct t P X g) ∣
      halfOrderExponent t P X ht1 ht2 g :=
    orderOf_dvd_of_pow_eq_one (by simpa only [halfOrderPower] using hone)
  rw [orderOf_involutionProduct_eq_two_mul_halfOrderExponent
    t P X ht1 ht2 g] at hdvd
  have hpos := halfOrderExponent_pos t P X ht1 ht2 g
  have hle : 2 * halfOrderExponent t P X ht1 ht2 g ≤
      halfOrderExponent t P X ht1 ht2 g := Nat.le_of_dvd hpos hdvd
  omega

noncomputable def halfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) : Subgroup G :=
  Subgroup.centralizer
    (Subgroup.zpowers (halfOrderPower t P X ht1 ht2 g) : Set G)

private theorem semiconj_involutionProduct_left
    {G : Type*} [Group G] (t b : G)
    (ht2 : t * t = 1) (hb2 : b * b = 1) :
    SemiconjBy t (t * b) (t * b)⁻¹ := by
  rw [SemiconjBy]
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  have hbinv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb2).symm
  calc
    t * (t * b) = b := by rw [← mul_assoc, ht2, one_mul]
    _ = (t * b)⁻¹ * t := by rw [mul_inv_rev, htinv, hbinv, mul_assoc, ht2, mul_one]

private theorem semiconj_involutionProduct_right
    {G : Type*} [Group G] (t b : G)
    (ht2 : t * t = 1) (hb2 : b * b = 1) :
    SemiconjBy b (t * b) (t * b)⁻¹ := by
  rw [SemiconjBy]
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  have hbinv : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb2).symm
  calc
    b * (t * b) = b * t * b := by rw [mul_assoc]
    _ = (t * b)⁻¹ * b := by rw [mul_inv_rev, htinv, hbinv]

private theorem halfOrderPower_inv
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    (halfOrderPower t P X ht1 ht2 g)⁻¹ =
      halfOrderPower t P X ht1 ht2 g := by
  exact (eq_inv_of_mul_eq_one_left (halfOrderPower_sq t P X ht1 ht2 g)).symm

theorem left_involution_mem_halfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    t ∈ halfOrderCentralizer t P X ht1 ht2 g := by
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hb2 : (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) = 1 := by
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  have hsemi := (semiconj_involutionProduct_left
    t (g * X.1 * g⁻¹) ht2 hb2).pow_right
      (halfOrderExponent t P X ht1 ht2 g)
  have hsemi' : SemiconjBy t
      (halfOrderPower t P X ht1 ht2 g)
      (halfOrderPower t P X ht1 ht2 g)⁻¹ := by
    simpa only [halfOrderPower, involutionProduct, inv_pow] using hsemi
  rw [halfOrderPower_inv t P X ht1 ht2 g] at hsemi'
  change halfOrderPower t P X ht1 ht2 g ^ i * t =
    t * halfOrderPower t P X ht1 ht2 g ^ i
  exact (show Commute t (halfOrderPower t P X ht1 ht2 g) from hsemi').symm.zpow_left i

theorem right_involution_mem_halfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    g * X.1 * g⁻¹ ∈ halfOrderCentralizer t P X ht1 ht2 g := by
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hb2 : (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) = 1 := by
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  have hsemi := (semiconj_involutionProduct_right
    t (g * X.1 * g⁻¹) ht2 hb2).pow_right
      (halfOrderExponent t P X ht1 ht2 g)
  have hsemi' : SemiconjBy (g * X.1 * g⁻¹)
      (halfOrderPower t P X ht1 ht2 g)
      (halfOrderPower t P X ht1 ht2 g)⁻¹ := by
    simpa only [halfOrderPower, involutionProduct, inv_pow] using hsemi
  rw [halfOrderPower_inv t P X ht1 ht2 g] at hsemi'
  change halfOrderPower t P X ht1 ht2 g ^ i * (g * X.1 * g⁻¹) =
    (g * X.1 * g⁻¹) * halfOrderPower t P X ht1 ht2 g ^ i
  exact (show Commute (g * X.1 * g⁻¹)
    (halfOrderPower t P X ht1 ht2 g) from hsemi').symm.zpow_left i

noncomputable def halfOrderLeftInvolution
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderCentralizer t P X ht1 ht2 g :=
  ⟨t, left_involution_mem_halfOrderCentralizer t P X ht1 ht2 g⟩

noncomputable def halfOrderRightInvolution
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderCentralizer t P X ht1 ht2 g :=
  ⟨g * X.1 * g⁻¹,
    right_involution_mem_halfOrderCentralizer t P X ht1 ht2 g⟩

private theorem involutionProduct_sq_mem_halfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    involutionProduct t P X g ^ 2 ∈
      halfOrderCentralizer t P X ht1 ht2 g := by
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ((Commute.pow_pow_self (involutionProduct t P X g)
    (halfOrderExponent t P X ht1 ht2 g) 2).zpow_left i).eq

noncomputable def involutionProductSquareInHalfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderCentralizer t P X ht1 ht2 g :=
  ⟨involutionProduct t P X g ^ 2,
    involutionProduct_sq_mem_halfOrderCentralizer t P X ht1 ht2 g⟩

theorem halfOrderCentralizer_ne_top
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G) :
    halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g ≠ ⊤ := by
  intro htop
  have hhcenter : halfOrderPower t P X hcounter.1 hcounter.2.1 g ∈
      Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g := by
      rw [htop]
      exact Subgroup.mem_top x
    rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff] at hx
    exact (hx _ (Subgroup.mem_zpowers _)).symm
  rw [center_eq_bot_of_weakZStar_counterexample
    hsmaller t P hcounter hcore] at hhcenter
  exact halfOrderPower_ne_one t P X hcounter.1 hcounter.2.1 g (by
    simpa using hhcenter)

theorem exists_halfOrderCentralizer_sylow
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (_hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G) :
    ∃ R : Sylow 2
        (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g),
      WeaklyClosedIn
        (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R := by
  exact exists_sylow_weaklyClosedIn_subgroup
    t P hcounter.1 hcounter.2.1 hcounter.2.2.1
    (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)
    (left_involution_mem_halfOrderCentralizer
      t P X hcounter.1 hcounter.2.1 g)

theorem weakZStar_in_halfOrderCentralizer
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    ∀ a : halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g,
      a * halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g * a⁻¹ *
          (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g)⁻¹ ∈
        oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) := by
  let H := halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g
  let tH : H := halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g
  letI : Fintype H := Fintype.ofFinite H
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt
    (lt_top_iff_ne_top.mpr
      (halfOrderCentralizer_ne_top hsmaller t P hcounter hcore X g))
  have hcard : Nat.card H < Nat.card G := Finite.card_subtype_lt hx
  have htH1 : tH ≠ 1 := by
    intro htH
    exact hcounter.1 (congr_arg Subtype.val htH)
  have htH2 : tH * tH = 1 := by
    apply Subtype.ext
    exact hcounter.2.1
  simpa only [H, tH] using hsmaller H hcard tH R htH1 htH2 hRweak

theorem centralizer_involution_commutator_eq_inv_product_sq
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    halfOrderRightInvolution t P X ht1 ht2 g *
        halfOrderLeftInvolution t P X ht1 ht2 g *
        (halfOrderRightInvolution t P X ht1 ht2 g)⁻¹ *
        (halfOrderLeftInvolution t P X ht1 ht2 g)⁻¹ =
      (involutionProductSquareInHalfOrderCentralizer
        t P X ht1 ht2 g)⁻¹ := by
  apply Subtype.ext
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  have hb2 : (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) = 1 := by
    calc
      (g * X.1 * g⁻¹) * (g * X.1 * g⁻¹) =
          g * (X.1 * X.1) * g⁻¹ := by group
      _ = 1 := by rw [X.2.2.2.1]; simp
  have hbinv : (g * X.1 * g⁻¹)⁻¹ = g * X.1 * g⁻¹ :=
    (eq_inv_of_mul_eq_one_left hb2).symm
  simp only [halfOrderRightInvolution, halfOrderLeftInvolution,
    involutionProductSquareInHalfOrderCentralizer, Subgroup.coe_mul,
    Subgroup.coe_inv]
  change (g * X.1 * g⁻¹) * t * (g * X.1 * g⁻¹)⁻¹ * t⁻¹ =
    (involutionProduct t P X g ^ 2)⁻¹
  rw [htinv, hbinv, pow_two]
  have hyinv : (t * (g * X.1 * g⁻¹))⁻¹ =
      (g * X.1 * g⁻¹) * t := by
    rw [mul_inv_rev, hbinv, htinv]
  rw [involutionProduct, mul_inv_rev, hyinv]
  group

theorem involutionProduct_sq_mem_oddCore_halfOrderCentralizer
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    involutionProductSquareInHalfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g ∈
      oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) := by
  have hcomm := weakZStar_in_halfOrderCentralizer
    hsmaller t P hcounter hcore X g R hRweak
    (halfOrderRightInvolution t P X hcounter.1 hcounter.2.1 g)
  rw [centralizer_involution_commutator_eq_inv_product_sq
    t P X hcounter.1 hcounter.2.1 g] at hcomm
  simpa using (oddCore
    (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)).inv_mem hcomm

theorem odd_orderOf_involutionProduct_sq
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    Odd (orderOf (involutionProductSquareInHalfOrderCentralizer
      t P X hcounter.1 hcounter.2.1 g)) := by
  have hmem := involutionProduct_sq_mem_oddCore_halfOrderCentralizer
    hsmaller t P hcounter hcore X g R hRweak
  exact Odd.of_dvd_nat
    (odd_card_oddCore
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (Subgroup.orderOf_dvd_natCard
      (oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)) hmem)

theorem odd_halfOrderExponent
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    Odd (halfOrderExponent t P X hcounter.1 hcounter.2.1 g) := by
  have htwo : 2 ∣ orderOf (involutionProduct t P X g) := by
    rw [orderOf_involutionProduct_eq_two_mul_halfOrderExponent
      t P X hcounter.1 hcounter.2.1 g]
    exact dvd_mul_right 2 _
  have hsquareorder :
      orderOf (involutionProductSquareInHalfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g) =
        halfOrderExponent t P X hcounter.1 hcounter.2.1 g := by
    rw [← Subgroup.orderOf_coe
      (involutionProductSquareInHalfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g)]
    change orderOf (involutionProduct t P X g ^ 2) = _
    rw [orderOf_pow_of_dvd (by norm_num) htwo]
    rw [orderOf_involutionProduct_eq_two_mul_halfOrderExponent
      t P X hcounter.1 hcounter.2.1 g]
    omega
  rw [← hsquareorder]
  exact odd_orderOf_involutionProduct_sq
    hsmaller t P hcounter hcore X g R hRweak

private theorem involutionProduct_pow_half_succ_mem_halfOrderCentralizer
    {G : Type*} [Group G] [Finite G]
    (t : G) (P : Subgroup G) (X : SecondInvolutionWitness t P)
    (ht1 : t ≠ 1) (ht2 : t * t = 1) (g : G) :
    involutionProduct t P X g ^
        (halfOrderExponent t P X ht1 ht2 g + 1) ∈
      halfOrderCentralizer t P X ht1 ht2 g := by
  rw [halfOrderCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ((Commute.pow_pow_self (involutionProduct t P X g)
    (halfOrderExponent t P X ht1 ht2 g + 1)
    (halfOrderExponent t P X ht1 ht2 g)).zpow_right i).symm.eq

theorem involutionProduct_pow_half_succ_mem_oddCore
    {G : Type} [Group G] [Fintype G]
    (hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) (X : SecondInvolutionWitness t P) (g : G)
    (R : Sylow 2
      (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g))
    (hRweak : WeaklyClosedIn
      (halfOrderLeftInvolution t P X hcounter.1 hcounter.2.1 g) R) :
    (⟨involutionProduct t P X g ^
        (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1),
      involutionProduct_pow_half_succ_mem_halfOrderCentralizer
        t P X hcounter.1 hcounter.2.1 g⟩ :
      halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) ∈
        oddCore (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g) := by
  obtain ⟨k, hk⟩ := odd_halfOrderExponent
    hsmaller t P hcounter hcore X g R hRweak
  have hsquare := involutionProduct_sq_mem_oddCore_halfOrderCentralizer
    hsmaller t P hcounter hcore X g R hRweak
  have hpow := (oddCore
    (halfOrderCentralizer t P X hcounter.1 hcounter.2.1 g)).pow_mem
      hsquare (k + 1)
  convert hpow using 1
  apply Subtype.ext
  change involutionProduct t P X g ^
      (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1) =
    (involutionProduct t P X g ^ 2) ^ (k + 1)
  calc
    involutionProduct t P X g ^
        (halfOrderExponent t P X hcounter.1 hcounter.2.1 g + 1) =
      involutionProduct t P X g ^ (2 * (k + 1)) := by
        rw [hk]
        congr 1
    _ = (involutionProduct t P X g ^ 2) ^ (k + 1) := by rw [pow_mul]

end Submission
