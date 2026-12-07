import Submission.BrauerSuzukiExt.Parity
import Submission.BrauerSuzukiExt.Brauer

namespace Submission.BrauerSuzukiExt.ClassSumParity

/-- Ordered factorizations of `x` by conjugates of `t`. -/
abbrev involutionFactorizations
    (G : Type*) [Group G] (t x : G) :=
  {p : ClassSum.conjugateClass G t × ClassSum.conjugateClass G t //
    p.1.1 * p.2.1 = x}

/-- A product of two distinct conjugate involutions has an odd number of
ordered factorizations by conjugate involutions. The factorizations form the
fixed-point set of `y ↦ α (y⁻¹)` on the odd centralizer of the product. -/
theorem odd_natCard_involutionFactorizations
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ u : P, orderOf u = 2 → u = (⟨t, htP⟩ : P))
    (a b : ClassSum.conjugateClass G t) (hab : a ≠ b) :
    Odd (Nat.card (involutionFactorizations G t (a.1 * b.1))) := by
  classical
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have haSq : a.1 * a.1 = 1 :=
    ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq a
  have hbSq : b.1 * b.1 = 1 :=
    ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq b
  have haInv : a.1⁻¹ = a.1 := by
    rw [inv_eq_iff_mul_eq_one]
    exact haSq
  have hbInv : b.1⁻¹ = b.1 := by
    rw [inv_eq_iff_mul_eq_one]
    exact hbSq
  have haOrder : orderOf a.1 = 2 := by
    obtain ⟨g, hg⟩ := a.2
    exact (SemiconjBy.orderOf_eq (g : G) hg).symm.trans ht
  have hbOrder : orderOf b.1 = 2 := by
    obtain ⟨g, hg⟩ := b.2
    exact (SemiconjBy.orderOf_eq (g : G) hg).symm.trans ht
  let x : G := a.1 * b.1
  let N : Subgroup G := Subgroup.centralizer {x}
  have hax : a.1 * x * a.1⁻¹ = x⁻¹ := by
    dsimp only [x]
    rw [haInv]
    calc
      a.1 * (a.1 * b.1) * a.1 =
          (a.1 * a.1) * b.1 * a.1 := by group
      _ = b.1 * a.1 := by rw [haSq, one_mul]
      _ = (a.1 * b.1)⁻¹ := by rw [mul_inv_rev, haInv, hbInv]
  have haMapsN :
      ∀ y : G, y ∈ N → a.1 * y * a.1⁻¹ ∈ N := by
    intro y hy
    have hyComm : Commute y x :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hy
    have hconjComm := hyComm.conj a.1
    rw [hax] at hconjComm
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mpr
      (Commute.inv_right_iff.mp hconjComm).eq
  have haConjTwice (y : G) :
      a.1 * (a.1 * y * a.1⁻¹) * a.1⁻¹ = y := by
    rw [haInv]
    calc
      a.1 * (a.1 * y * a.1) * a.1 =
          (a.1 * a.1) * y * (a.1 * a.1) := by group
      _ = y := by rw [haSq, one_mul, mul_one]
  have haNormalizes : a.1 ∈ Subgroup.normalizer (N : Set G) := by
    intro y
    constructor
    · exact haMapsN y
    · intro hy
      have htwice := haMapsN (a.1 * y * a.1⁻¹) hy
      rwa [haConjTwice] at htwice
  let aN : Subgroup.normalizer (N : Set G) := ⟨a.1, haNormalizes⟩
  let α : MulAut N := N.normalizerMonoidHom aN
  have hα : α * α = 1 := by
    ext y
    change a.1 * (a.1 * (y : G) * a.1⁻¹) * a.1⁻¹ = (y : G)
    exact haConjTwice y
  have hNodd : Odd (Nat.card N) :=
    Endpoint.odd_natCard_centralizer_mul_conjugateClass
      P t htP ht hunique a b hab
  let Cocycles := {y : N // α y = y⁻¹}
  have hCocycles : Odd (Nat.card Cocycles) :=
    Parity.odd_natCard_eq_inv_of_involutive α hα hNodd
  have haNotN : a.1 ∉ N := by
    intro haN
    have hcommAX : Commute a.1 x :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp haN
    have habEq : a.1 * b.1 = b.1 * a.1 := by
      have hba : b.1 * a.1 = a.1 * b.1 := by
        calc
          b.1 * a.1 = (a.1 * x) * a.1 := by
            dsimp only [x]
            rw [← mul_assoc, haSq, one_mul]
          _ = (x * a.1) * a.1 := by rw [hcommAX.eq]
          _ = x := by rw [mul_assoc, haSq, mul_one]
          _ = a.1 * b.1 := rfl
      exact hba.symm
    have habComm : Commute a.1 b.1 := habEq
    have habEq :=
      Endpoint.eq_of_commute_of_order_two
        P t htP hunique haOrder hbOrder habComm
    exact hab (Subtype.ext habEq)
  have hxOdd : Odd (orderOf x) := by
    exact ClassSum.odd_orderOf_mul_conjugateClass t ht
      (Helpers.unique_involution_sylow_isolated
        P t htP ht hunique) a b
  let toFactorization :
      Cocycles → involutionFactorizations G t x := fun y ↦ by
    let c : G := (y.1 : G) * a.1
    have hyC : Commute (y.1 : G) x :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp y.1.2
    have hαy :
        a.1 * (y.1 : G) * a.1⁻¹ = ((y.1 : G))⁻¹ :=
      congrArg Subtype.val y.2
    have hcSq : c * c = 1 := by
      dsimp only [c]
      calc
        ((y.1 : G) * a.1) * ((y.1 : G) * a.1) =
            (y.1 : G) * (a.1 * (y.1 : G) * a.1⁻¹) *
              (a.1 * a.1) := by group
        _ = 1 := by rw [hαy, haSq, mul_one, mul_inv_cancel]
    have hcNe : c ≠ 1 := by
      intro hc
      have hya : (y.1 : G) = a.1 := by
        apply mul_right_cancel (b := a.1)
        simpa only [c, mul_assoc, haSq, mul_one, one_mul] using hc
      exact haNotN (hya ▸ y.1.2)
    have hcOrder : orderOf c = 2 := by
      apply orderOf_eq_prime
      · simpa only [pow_two] using hcSq
      · exact hcNe
    have hcConj : IsConj t c := by
      obtain ⟨gc, hgc⟩ :=
        CharacterTheory.involution_conjugate_of_unique_sylow
          P t htP ht hunique c hcOrder
      exact isConj_iff.mpr ⟨gc⁻¹, by
        calc
          gc⁻¹ * t * (gc⁻¹)⁻¹ =
              gc⁻¹ * t * gc := by rw [inv_inv]
          _ = gc⁻¹ * (gc * c * gc⁻¹) * gc := by rw [hgc]
          _ = c := by group⟩
    have hcInv : c⁻¹ = c := by
      rw [inv_eq_iff_mul_eq_one]
      exact hcSq
    have hcx : c * x * c⁻¹ = x⁻¹ := by
      dsimp only [c]
      rw [mul_inv_rev, haInv]
      calc
        ((y.1 : G) * a.1) * x * (a.1 * (y.1 : G)⁻¹) =
            (y.1 : G) * (a.1 * x * a.1⁻¹) *
              (y.1 : G)⁻¹ := by rw [haInv]; group
        _ = (y.1 : G) * x⁻¹ * (y.1 : G)⁻¹ := by rw [hax]
        _ = x⁻¹ := by
          rw [hyC.inv_right.eq]
          simp
    let d : G := c * x
    have hdSq : d * d = 1 := by
      dsimp only [d]
      calc
        (c * x) * (c * x) =
            (c * x * c⁻¹) * (c * c) * x := by group
        _ = 1 := by rw [hcx, hcSq, mul_one, inv_mul_cancel]
    have hdNe : d ≠ 1 := by
      intro hd
      have hxc : x = c := by
        apply mul_left_cancel (a := c)
        simpa only [d, hcSq, one_mul, mul_one] using hd
      have hxOrder : orderOf x = 2 := hxc ▸ hcOrder
      obtain ⟨k, hk⟩ := hxOdd
      omega
    have hdOrder : orderOf d = 2 := by
      apply orderOf_eq_prime
      · simpa only [pow_two] using hdSq
      · exact hdNe
    have hdConj : IsConj t d := by
      obtain ⟨gd, hgd⟩ :=
        CharacterTheory.involution_conjugate_of_unique_sylow
          P t htP ht hunique d hdOrder
      exact isConj_iff.mpr ⟨gd⁻¹, by
        calc
          gd⁻¹ * t * (gd⁻¹)⁻¹ =
              gd⁻¹ * t * gd := by rw [inv_inv]
          _ = gd⁻¹ * (gd * d * gd⁻¹) * gd := by rw [hgd]
          _ = d := by group⟩
    exact ⟨(⟨c, hcConj⟩, ⟨d, hdConj⟩), by
      change c * d = x
      dsimp only [d]
      rw [← mul_assoc, hcSq, one_mul]⟩
  let toCocycle :
      involutionFactorizations G t x → Cocycles := fun p ↦ by
    let c : G := p.1.1.1
    let d : G := p.1.2.1
    have hcSq : c * c = 1 :=
      ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq p.1.1
    have hdSq : d * d = 1 :=
      ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq p.1.2
    have hcInv : c⁻¹ = c := by
      rw [inv_eq_iff_mul_eq_one]
      exact hcSq
    have hdInv : d⁻¹ = d := by
      rw [inv_eq_iff_mul_eq_one]
      exact hdSq
    have hcd : c * d = x := p.2
    have hcx : c * x * c⁻¹ = x⁻¹ := by
      rw [hcInv, ← hcd, mul_inv_rev, hcInv, hdInv]
      calc
        c * (c * d) * c = (c * c) * d * c := by group
        _ = d * c := by rw [hcSq, one_mul]
    let y : G := c * a.1
    have hyN : y ∈ N := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      change Commute y x
      have hcxInv : c * x⁻¹ * c⁻¹ = x := by
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using
          congrArg Inv.inv hcx
      change y * x = x * y
      dsimp only [y]
      calc
        (c * a.1) * x =
            c * (a.1 * x * a.1⁻¹) * a.1 := by
          rw [haInv]
          calc
            (c * a.1) * x =
                ((c * a.1) * x) * (a.1 * a.1) := by
              rw [haSq, mul_one]
            _ = c * (a.1 * x * a.1) * a.1 := by group
        _ = c * x⁻¹ * a.1 := by rw [hax]
        _ = (c * x⁻¹ * c⁻¹) * (c * a.1) := by group
        _ = x * (c * a.1) := by rw [hcxInv]
    let yN : N := ⟨y, hyN⟩
    refine ⟨yN, ?_⟩
    apply Subtype.ext
    change a.1 * y * a.1⁻¹ = y⁻¹
    dsimp only [y]
    rw [haInv, mul_inv_rev, haInv, hcInv]
    simp only [mul_assoc, haSq, mul_one]
  let e : Cocycles ≃ involutionFactorizations G t x := {
    toFun := toFactorization
    invFun := toCocycle
    left_inv := by
      intro y
      apply Subtype.ext
      apply Subtype.ext
      change (((y.1 : G) * a.1) * a.1 : G) = (y.1 : G)
      rw [mul_assoc, haSq, mul_one]
    right_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change ((p.1.1.1 * a.1) * a.1 : G) = p.1.1.1
        rw [mul_assoc, haSq, mul_one]
      · apply Subtype.ext
        change (((p.1.1.1 * a.1) * a.1) * x : G) = p.1.2.1
        have hcSq :=
          ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq p.1.1
        calc
          ((p.1.1.1 * a.1) * a.1) * x =
              p.1.1.1 * (a.1 * a.1) * x := by group
          _ = p.1.1.1 * x := by rw [haSq, mul_one]
          _ = p.1.1.1 * (p.1.1.1 * p.1.2.1) := by rw [p.2]
          _ = p.1.2.1 := by rw [← mul_assoc, hcSq, one_mul]
  }
  have hresult := hCocycles
  rw [Nat.card_congr e] at hresult
  simpa only [x] using hresult

/-- Every represented product of two conjugate involutions has an odd number
of such factorizations.  The diagonal fiber is the involution class itself;
the distinct case is the inversion-cocycle calculation above. -/
theorem odd_natCard_involutionFactorizations_mul
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ u : P, orderOf u = 2 → u = (⟨t, htP⟩ : P))
    (hclassOdd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (a b : ClassSum.conjugateClass G t) :
    Odd
      (Nat.card
        (involutionFactorizations G t (a.1 * b.1))) := by
  classical
  by_cases hab : a = b
  · subst b
    have htSq : t * t = 1 := by
      simpa only [pow_two] using
        (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
    have haSq :=
      ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq a
    let e :
        involutionFactorizations G t (a.1 * a.1) ≃
          ClassSum.conjugateClass G t :=
      {
        toFun := fun p ↦ p.1.1
        invFun := fun c ↦
          ⟨(c, c), by
            have hcSq :=
              ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq c
            exact hcSq.trans haSq.symm⟩
        left_inv := by
          intro p
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            have hcSq :=
              ClassSum.mul_self_eq_one_of_mem_conjugateClass htSq p.1.1
            have hp :
                p.1.1.1 * p.1.2.1 = a.1 * a.1 :=
              p.2
            calc
              p.1.1.1 = p.1.1.1 * 1 := (mul_one _).symm
              _ = p.1.1.1 * (a.1 * a.1) :=
                congrArg (fun z : G ↦ p.1.1.1 * z) haSq.symm
              _ = p.1.1.1 * (p.1.1.1 * p.1.2.1) :=
                congrArg (fun z : G ↦ p.1.1.1 * z) hp.symm
              _ = (p.1.1.1 * p.1.1.1) * p.1.2.1 :=
                (mul_assoc _ _ _).symm
              _ = 1 * p.1.2.1 := by rw [hcSq]
              _ = p.1.2.1 := one_mul _
        right_inv := by
          intro c
          rfl
      }
    rw [Nat.card_congr e]
    exact hclassOdd
  · exact odd_natCard_involutionFactorizations
      P t htP ht hunique a b hab

private theorem involutionClassSum_sq_apply_mul_eq_one_of_odd
    {G : Type*} [Group G] [Finite G]
    (t : G) (a b : ClassSum.conjugateClass G t)
    (hodd :
      Odd
        (Nat.card
          (involutionFactorizations G t (a.1 * b.1)))) :
    (Brauer.involutionClassSum G t ^ 2) (a.1 * b.1) = 1 := by
  classical
  have hcast :
      (Nat.card
        (involutionFactorizations G t (a.1 * b.1)) : ZMod 2) = 1 :=
    hodd.natCast_zmod_two
  rw [pow_two, Brauer.involutionClassSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change
    ((∑ c : ClassSum.conjugateClass G t,
      ∑ d : ClassSum.conjugateClass G t,
        (MonoidAlgebra.single c.1 1 * MonoidAlgebra.single d.1 1 :
          MonoidAlgebra (ZMod 2) G)) : G →₀ ZMod 2) (a.1 * b.1) = 1
  rw [Finset.sum_apply']
  simp_rw [Finset.sum_apply']
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, Finsupp.single_apply]
  calc
    _ =
        Finset.sum (Finset.univ ×ˢ Finset.univ)
          (fun p :
              ClassSum.conjugateClass G t × ClassSum.conjugateClass G t ↦
            if p.1.1 * p.2.1 = a.1 * b.1 then (1 : ZMod 2) else 0) := by
      symm
      exact Finset.sum_product _ _ _
    _ =
        (((Finset.univ ×ˢ Finset.univ).filter fun p :
            ClassSum.conjugateClass G t × ClassSum.conjugateClass G t ↦
              p.1.1 * p.2.1 = a.1 * b.1).card : ZMod 2) :=
      Finset.sum_boole _ _
    _ =
        (Nat.card
          (involutionFactorizations G t (a.1 * b.1)) : ZMod 2) := by
      rw [Nat.subtype_card
        ((Finset.univ ×ˢ Finset.univ).filter fun p :
          ClassSum.conjugateClass G t × ClassSum.conjugateClass G t ↦
            p.1.1 * p.2.1 = a.1 * b.1) (by simp)]
    _ = 1 := hcast

/-- At every product of two distinct conjugate involutions, the square of
the involution class sum has coefficient one over `𝔽₂`. -/
theorem involutionClassSum_sq_apply_mul_eq_one
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ u : P, orderOf u = 2 → u = (⟨t, htP⟩ : P))
    (a b : ClassSum.conjugateClass G t) (hab : a ≠ b) :
    (Brauer.involutionClassSum G t ^ 2) (a.1 * b.1) = 1 := by
  exact involutionClassSum_sq_apply_mul_eq_one_of_odd t a b
    (odd_natCard_involutionFactorizations
      P t htP ht hunique a b hab)

/-- The same coefficient formula also covers the diagonal product `1`. -/
theorem involutionClassSum_sq_apply_mul_eq_one'
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ u : P, orderOf u = 2 → u = (⟨t, htP⟩ : P))
    (hclassOdd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (a b : ClassSum.conjugateClass G t) :
    (Brauer.involutionClassSum G t ^ 2) (a.1 * b.1) = 1 := by
  exact involutionClassSum_sq_apply_mul_eq_one_of_odd t a b
    (odd_natCard_involutionFactorizations_mul
      P t htP ht hunique hclassOdd a b)

end Submission.BrauerSuzukiExt.ClassSumParity
