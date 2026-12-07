import Submission.BrauerSuzukiExt.Brauer
import Submission.BrauerSuzukiExt.Modular

namespace Submission.BrauerSuzukiExt.Principal

open scoped BigOperators

/-- An odd involution conjugacy class has augmentation one over `𝔽₂`. -/
theorem involutionClassSum_augmentation_of_odd
    {G : Type*} [Group G] [Finite G] (t : G)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t))) :
    Modular.groupAlgebraAugmentation
      (Brauer.involutionClassSum G t) = 1 := by
  classical
  change Modular.groupAlgebraAugmentation
      (∑ a : ClassSum.conjugateClass G t,
        MonoidAlgebra.single a.1 1) = 1
  rw [map_sum]
  have hsingle (a : ClassSum.conjugateClass G t) :
      Modular.groupAlgebraAugmentation
          (MonoidAlgebra.single a.1 1) = 1 := by
    rw [Modular.groupAlgebraAugmentation_apply]
    simp
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    hodd.natCast_zmod_two, one_mul]

/-- The scaled sandwich factor `p * A²` has a left inverse relative to the
principal component identity `p`. -/
theorem exists_involutionClassSum_sq_relative_inverse
    {G : Type*} [Group G] [Finite G] (t : G)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t))) :
    ∃ r : MonoidAlgebra (ZMod 2) G,
      r * ((Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) *
        Brauer.involutionClassSum G t ^ 2) =
      (Modular.principalGroupAlgebraIdempotent G :
        MonoidAlgebra (ZMod 2) G) := by
  classical
  let A := MonoidAlgebra (ZMod 2) G
  let R := Subring.center A
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype A :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite R :=
    Finite.of_injective (fun x : R ↦ (x : A)) Subtype.val_injective
  letI : Fintype R := Fintype.ofFinite R
  let εR : R →+* ZMod 2 :=
    Modular.centerGroupAlgebraAugmentation (G := G)
  let kR : R :=
    ⟨Brauer.involutionClassSum G t,
      Brauer.involutionClassSum_mem_center t⟩
  have hkAug : εR kR = 1 :=
    involutionClassSum_augmentation_of_odd t hodd
  have hkkAug : εR (kR * kR) = 1 := by
    rw [map_mul, hkAug, one_mul]
  obtain ⟨r, hr⟩ :=
    Modular.exists_mul_principalAugmentationIdempotent_mul_eq_self
      R εR (kR * kR) hkkAug
  refine ⟨(r : A), ?_⟩
  have hpEq :
      (Modular.principalGroupAlgebraIdempotent G : A) =
        (Modular.principalAugmentationIdempotent R εR : R) := by
    rfl
  have hrA := congrArg Subtype.val hr
  rw [hpEq]
  simpa [pow_two, kR] using hrA

/-- For the canonical principal component, the projected-discrepancy ideal is
idempotent without assuming that `A²` itself acts as the identity. -/
theorem principalProjectedDiscrepancyIdeal_sq_eq_self
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t))) :
    (Brauer.projectedDiscrepancyIdeal G t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G)).asIdeal ^ 2 =
      (Brauer.projectedDiscrepancyIdeal G t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G)).asIdeal := by
  let p : MonoidAlgebra (ZMod 2) G :=
    Modular.principalGroupAlgebraIdempotent G
  have hpIdem : p * p = p :=
    Modular.principalGroupAlgebraIdempotent_isIdempotent G
  have hpCentral (g : G) :
      p * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * p := by
    exact (Subring.mem_center_iff.mp
      (Modular.principalGroupAlgebraIdempotent G).2
      (MonoidAlgebra.single g 1)).symm
  obtain ⟨r, hr⟩ :=
    exists_involutionClassSum_sq_relative_inverse t hodd
  exact Brauer.projectedDiscrepancyIdeal_sq_eq_self_of_relative_inverse
    t ht hisolated hodd p hpIdem hpCentral r (by simpa only [p] using hr)

/-- Every projected discrepancy on the principal augmentation component is
nilpotent. Its square is a central augmentation-kernel element, so finite-ring
idempotent lifting applies even before the whole generated ideal is known to
be radical. -/
theorem projectedDiscrepancy_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (a : ClassSum.conjugateClass G t) :
    IsNilpotent
      ((Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) *
        (Brauer.involutionClassSum G t +
          MonoidAlgebra.single a.1 1)) := by
  classical
  let A := MonoidAlgebra (ZMod 2) G
  let R := Subring.center A
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype A :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite R :=
    Finite.of_injective (fun x : R ↦ (x : A)) Subtype.val_injective
  letI : Fintype R := Fintype.ofFinite R
  let εR : R →+* ZMod 2 :=
    Modular.centerGroupAlgebraAugmentation (G := G)
  let εS : ZMod 2 →+* ZMod 2 := RingHom.id (ZMod 2)
  let pR : R := Modular.principalAugmentationIdempotent R εR
  let k : A := Brauer.involutionClassSum G t
  let kR : R := ⟨k, Brauer.involutionClassSum_mem_center t⟩
  let xR : R := kR * kR + 1
  have hkAug : εR kR = 1 := by
    exact involutionClassSum_augmentation_of_odd t hodd
  have hxR : εR xR = 0 := by
    dsimp only [xR]
    rw [map_add, map_mul, hkAug, map_one]
    exact CharTwo.add_self_eq_zero 1
  have hε : εS.comp εR = εR := by
    ext x
    rfl
  have hcentralNil : IsNilpotent (pR * xR) :=
    Modular.principalAugmentationIdempotent_mul_ker_isNilpotent
      εR εS εR hε xR hxR
  let p : A := pR
  let B : A := MonoidAlgebra.single a.1 1
  let d : A := p * (k + B)
  have hpIdem : p * p = p := by
    exact congrArg Subtype.val
      (Modular.principalAugmentationIdempotent_isIdempotent R εR)
  have hpComm (z : A) : p * z = z * p := by
    exact (Subring.mem_center_iff.mp pR.2 z).symm
  have hkComm (z : A) : k * z = z * k := by
    exact (Subring.mem_center_iff.mp
      (Brauer.involutionClassSum_mem_center t) z).symm
  have ht2 : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hB2 : B * B = 1 := by
    have ha2 := ClassSum.mul_self_eq_one_of_mem_conjugateClass ht2 a
    dsimp only [B]
    rw [MonoidAlgebra.single_mul_single, one_mul, ha2,
      ← MonoidAlgebra.one_def]
  have hBkAdd : B * k + B * k = 0 := by
    apply Finsupp.ext
    intro x
    exact CharTwo.add_self_eq_zero ((B * k) x)
  have hkk : (k + B) * (k + B) = k * k + 1 := by
    calc
      (k + B) * (k + B) =
          k * k + k * B + (B * k + B * B) := by
        rw [add_mul, mul_add, mul_add]
      _ = k * k + (B * k + B * k) + B * B := by
        rw [hkComm B]
        ac_rfl
      _ = k * k + B * B := by rw [hBkAdd, add_zero]
      _ = k * k + 1 := by rw [hB2]
  have hdSq : d * d = ((pR * xR : R) : A) := by
    calc
      d * d = (p * p) * ((k + B) * (k + B)) := by
        dsimp only [d]
        calc
          (p * (k + B)) * (p * (k + B)) =
              p * ((k + B) * p) * (k + B) := by
            simp only [mul_assoc]
          _ = p * (p * (k + B)) * (k + B) := by
            rw [← hpComm (k + B)]
          _ = (p * p) * ((k + B) * (k + B)) := by
            simp only [mul_assoc]
      _ = p * (k * k + 1) := by rw [hpIdem, hkk]
      _ = ((pR * xR : R) : A) := by rfl
  have hdSqNil : IsNilpotent (d * d) := by
    rw [hdSq]
    exact hcentralNil.map R.subtype
  obtain ⟨n, hn⟩ := hdSqNil
  refine ⟨2 * n, ?_⟩
  change d ^ (2 * n) = 0
  rw [pow_mul]
  simpa only [pow_two] using hn

/-- If the involution class sum acts by zero in characteristic two, then the
principal augmentation idempotent acts by zero as well. The difference
between the class sum and an involution is nilpotent on the principal
component, while the involution itself acts invertibly. -/
theorem principalGroupAlgebraIdempotent_asAlgebraHom_eq_zero
    {G V : Type*} [Group G] [Finite G]
    [AddCommMonoid V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V)
    (t : G) (ht : orderOf t = 2)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (hclass :
      (∑ b : ClassSum.conjugateClass G t, ρ b.1) = 0) :
    ρ.asAlgebraHom
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) = 0 := by
  classical
  let p : MonoidAlgebra (ZMod 2) G :=
    Modular.principalGroupAlgebraIdempotent G
  let A : MonoidAlgebra (ZMod 2) G :=
    Brauer.involutionClassSum G t
  let B : MonoidAlgebra (ZMod 2) G :=
    MonoidAlgebra.single t 1
  let d := p * (A + B)
  let Φ := ρ.asAlgebraHom
  let P : Module.End (ZMod 2) V := Φ p
  let T : Module.End (ZMod 2) V := ρ t
  let a : ClassSum.conjugateClass G t := ⟨t, IsConj.refl t⟩
  have hdNil : IsNilpotent d := by
    simpa only [d, p, A, B, a] using
      (projectedDiscrepancy_isNilpotent t ht hodd a)
  have hANil : Φ A = 0 := by
    dsimp only [Φ, A, Brauer.involutionClassSum]
    rw [map_sum]
    simpa only [Representation.asAlgebraHom_single_one] using hclass
  have hmapD : Φ d = P * T := by
    dsimp only [d, P, T, B]
    rw [map_mul, map_add, hANil,
      Representation.asAlgebraHom_single_one, zero_add]
  have hPTNil : IsNilpotent (P * T) := by
    rw [← hmapD]
    exact hdNil.map Φ.toRingHom
  have hpIdem :
      IsIdempotentElem
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) :=
    Modular.principalGroupAlgebraIdempotent_isIdempotent G
  have hPIdem : IsIdempotentElem P := by
    change Φ p * Φ p = Φ p
    rw [← map_mul, hpIdem]
  have hPTComm : Commute P T := by
    change Φ p * ρ t = ρ t * Φ p
    rw [← Representation.asAlgebraHom_single_one]
    change
      Φ p * Φ (MonoidAlgebra.single t 1) =
        Φ (MonoidAlgebra.single t 1) * Φ p
    rw [← map_mul, ← map_mul]
    apply congrArg Φ
    simpa only [p] using
      (Subring.mem_center_iff.mp
        (Modular.principalGroupAlgebraIdempotent G).2
        (MonoidAlgebra.single t 1)).symm
  obtain ⟨n, hn⟩ := hPTNil
  by_cases hnzero : n = 0
  · subst n
    have hone : (1 : Module.End (ZMod 2) V) = 0 := by
      simpa using hn
    change P = 0
    calc
      P = 1 * P := (one_mul P).symm
      _ = 0 * P := by rw [hone]
      _ = 0 := zero_mul P
  · have hpow :
        (P * T) ^ n = P * T ^ n := by
      rw [hPTComm.mul_pow, IsIdempotentElem.pow_eq hPIdem hnzero]
    have hPTpow : P * T ^ n = 0 := hpow.symm.trans hn
    apply LinearMap.ext
    intro v
    obtain ⟨w, hw⟩ :=
      (Representation.apply_bijective ρ (t ^ n)).2 v
    have hTpow : T ^ n = ρ (t ^ n) := by
      exact (map_pow ρ t n).symm
    calc
      P v = P (ρ (t ^ n) w) := by rw [hw]
      _ = P ((T ^ n) w) := by rw [hTpow]
      _ = (P * T ^ n) w := by rfl
      _ = 0 := by rw [hPTpow]; rfl

/-- The whole projected-discrepancy ideal annihilates any characteristic-two
representation on which the involution class sum acts as zero. -/
theorem projectedDiscrepancyIdeal_le_ker_asAlgebraHom
    {G V : Type*} [Group G] [Finite G]
    [AddCommMonoid V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V)
    (t : G) (ht : orderOf t = 2)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (hclass :
      (∑ b : ClassSum.conjugateClass G t, ρ b.1) = 0) :
    Brauer.projectedDiscrepancyIdeal G t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) ≤
      TwoSidedIdeal.ker ρ.asAlgebraHom.toRingHom := by
  have hp :=
    principalGroupAlgebraIdempotent_asAlgebraHom_eq_zero
      ρ t ht hodd hclass
  rw [Brauer.projectedDiscrepancyIdeal, TwoSidedIdeal.span_le]
  rintro x ⟨a, rfl⟩
  change ρ.asAlgebraHom
      ((Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) *
        (Brauer.involutionClassSum G t +
          MonoidAlgebra.single a.1 1)) = 0
  rw [map_mul, hp, zero_mul]

end Submission.BrauerSuzukiExt.Principal
