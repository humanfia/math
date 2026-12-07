import Submission.Restriction

set_option backward.isDefEq.respectTransparency false

namespace Submission.Transfer

open scoped BigOperators

/-- Embed the group algebra of an involution centralizer in the ambient group
algebra. -/
noncomputable def centralizerEmbedding
    {G : Type*} [Group G] (t : G) :
    MonoidAlgebra (ZMod 2) (Subgroup.centralizer ({t} : Set G)) →+*
      MonoidAlgebra (ZMod 2) G :=
  MonoidAlgebra.mapDomainRingHom (ZMod 2)
    (Subgroup.centralizer ({t} : Set G)).subtype

@[simp]
theorem centralizerEmbedding_single
    {G : Type*} [Group G] (t : G)
    (c : Subgroup.centralizer ({t} : Set G)) (r : ZMod 2) :
    centralizerEmbedding t (MonoidAlgebra.single c r) =
      MonoidAlgebra.single (c : G) r := by
  exact MonoidAlgebra.mapDomain_single

/-- The conjugate of a centralizer-algebra vector depends only on the
centralizer coset of its conjugating element. -/
noncomputable def conjugationTraceTerm
    {G : Type*} [Group G] (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    G ⧸ Subgroup.centralizer ({t} : Set G) →
      MonoidAlgebra (ZMod 2) G :=
  fun q ↦ Quotient.liftOn' q
    (fun g ↦
      MonoidAlgebra.single g 1 * centralizerEmbedding t e *
        MonoidAlgebra.single g⁻¹ 1)
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      let c : Subgroup.centralizer ({t} : Set G) := ⟨a⁻¹ * b, hab⟩
      have hb : b = a * (c : G) := by
        dsimp only [c]
        group
      have hbInv : b⁻¹ = (c : G)⁻¹ * a⁻¹ := by
        rw [hb, mul_inv_rev]
      have hcComm :
          MonoidAlgebra.single (c : G) 1 *
              centralizerEmbedding t e =
            centralizerEmbedding t e *
              MonoidAlgebra.single (c : G) 1 := by
        have h :=
          Subring.mem_center_iff.mp e.property
            (MonoidAlgebra.single c 1)
        have hm := congrArg (centralizerEmbedding t) h
        simpa only [map_mul, centralizerEmbedding_single] using hm
      calc
        MonoidAlgebra.single a 1 * centralizerEmbedding t e *
              MonoidAlgebra.single a⁻¹ 1 =
            MonoidAlgebra.single a 1 *
              (centralizerEmbedding t e *
                (MonoidAlgebra.single (c : G) 1 *
                  MonoidAlgebra.single (c : G)⁻¹ 1)) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [MonoidAlgebra.single_mul_single, one_mul,
                  mul_inv_cancel, ← MonoidAlgebra.one_def, mul_one]
        _ = MonoidAlgebra.single a 1 *
              (MonoidAlgebra.single (c : G) 1 *
                centralizerEmbedding t e *
                MonoidAlgebra.single (c : G)⁻¹ 1) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [hcComm]
                simp only [mul_assoc]
        _ = MonoidAlgebra.single b 1 * centralizerEmbedding t e *
              MonoidAlgebra.single b⁻¹ 1 := by
                rw [hbInv, hb]
                rw [show
                    MonoidAlgebra.single (a * (c : G)) (1 : ZMod 2) =
                      MonoidAlgebra.single a (1 : ZMod 2) *
                        MonoidAlgebra.single (c : G) (1 : ZMod 2) by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                rw [show
                    MonoidAlgebra.single ((c : G)⁻¹ * a⁻¹) (1 : ZMod 2) =
                      MonoidAlgebra.single (c : G)⁻¹ (1 : ZMod 2) *
                        MonoidAlgebra.single a⁻¹ (1 : ZMod 2) by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                noncomm_ring)

@[simp]
theorem conjugationTraceTerm_mk
    {G : Type*} [Group G] (t g : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    conjugationTraceTerm t e
        (g : G ⧸ Subgroup.centralizer ({t} : Set G)) =
      MonoidAlgebra.single g 1 * centralizerEmbedding t e *
        MonoidAlgebra.single g⁻¹ 1 :=
  rfl

/-- Conjugating a trace term translates its coset index. -/
theorem conjugationTraceTerm_smul
    {G : Type*} [Group G] (t g : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G))))
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    conjugationTraceTerm t e (g • q) =
      MonoidAlgebra.single g 1 * conjugationTraceTerm t e q *
        MonoidAlgebra.single g⁻¹ 1 := by
  refine QuotientGroup.induction_on q ?_
  intro h
  simp only [conjugationTraceTerm_mk]
  change
    MonoidAlgebra.single (g * h) 1 * centralizerEmbedding t e *
        MonoidAlgebra.single (g * h)⁻¹ 1 =
      MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single h 1 * centralizerEmbedding t e *
            MonoidAlgebra.single h⁻¹ 1) *
        MonoidAlgebra.single g⁻¹ 1
  rw [mul_inv_rev]
  rw [show MonoidAlgebra.single (g * h) (1 : ZMod 2) =
      MonoidAlgebra.single g (1 : ZMod 2) *
        MonoidAlgebra.single h (1 : ZMod 2) by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  rw [show MonoidAlgebra.single (h⁻¹ * g⁻¹) (1 : ZMod 2) =
      MonoidAlgebra.single h⁻¹ (1 : ZMod 2) *
        MonoidAlgebra.single g⁻¹ (1 : ZMod 2) by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  noncomm_ring

/-- Restriction is a left inverse to the centralizer group-algebra
embedding. -/
@[simp]
theorem centralizerRestriction_centralizerEmbedding
    {G : Type*} [Group G] (t : G)
    (x : MonoidAlgebra (ZMod 2)
      (Subgroup.centralizer ({t} : Set G))) :
    Restriction.centralizerRestriction t (centralizerEmbedding t x) = x := by
  apply MonoidAlgebra.coeff_injective
  unfold MonoidAlgebra.coeff
  change
    Finsupp.comapDomain
        (Subgroup.centralizer ({t} : Set G)).subtype
        (Finsupp.mapDomain
          (Subgroup.centralizer ({t} : Set G)).subtype x)
        (Subgroup.centralizer ({t} : Set G)).subtype_injective.injOn =
      x
  exact Finsupp.comapDomain_mapDomain
    (Subgroup.centralizer ({t} : Set G)).subtype
    (Subgroup.centralizer ({t} : Set G)).subtype_injective x

/-- The augmentation is unchanged by the centralizer group-algebra
embedding. -/
@[simp]
theorem centralizerEmbedding_augmentation
    {G : Type*} [Group G] (t : G)
    (x : MonoidAlgebra (ZMod 2)
      (Subgroup.centralizer ({t} : Set G))) :
    Modular.groupAlgebraAugmentation (centralizerEmbedding t x) =
      Modular.groupAlgebraAugmentation x := by
  change
    (Modular.groupAlgebraAugmentation.comp
      (centralizerEmbedding t)) x =
      Modular.groupAlgebraAugmentation x
  have hhom :
      Modular.groupAlgebraAugmentation.comp
          (centralizerEmbedding t) =
        (Modular.groupAlgebraAugmentation :
          MonoidAlgebra (ZMod 2)
            (Subgroup.centralizer ({t} : Set G)) →+* ZMod 2) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [centralizerEmbedding, Modular.groupAlgebraAugmentation]
    · intro c
      simp [centralizerEmbedding, Modular.groupAlgebraAugmentation]
  exact DFunLike.congr_fun hhom x

/-- Conjugation trace from the involution centralizer to the ambient group
algebra. -/
noncomputable def conjugationTrace
    {G : Type*} [Group G] [Finite G] (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    MonoidAlgebra (ZMod 2) G := by
  classical
  letI : Fintype (G ⧸ Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  exact ∑ q, conjugationTraceTerm t e q

theorem conjugationTrace_eq_sum
    {G : Type*} [Group G] [Finite G] (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    conjugationTrace t e =
      ∑ q : G ⧸ Subgroup.centralizer ({t} : Set G),
        conjugationTraceTerm t e q := by
  classical
  letI : Fintype (G ⧸ Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  rfl

/-- Conjugation trace is central in the ambient group algebra. -/
theorem conjugationTrace_mem_center
    {G : Type*} [Group G] [Finite G] (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    conjugationTrace t e ∈
      Subring.center (MonoidAlgebra (ZMod 2) G) := by
  classical
  letI : Fintype (G ⧸ Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  rw [Subring.mem_center_iff]
  intro z
  apply MonoidAlgebra.induction_on z
  · intro g
    simp only [conjugationTrace_eq_sum]
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm
        (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
        MonoidAlgebra.single g 1 * conjugationTraceTerm t e q =
          conjugationTraceTerm t e (g • q) *
            MonoidAlgebra.single g 1 := by
      have h := conjugationTraceTerm_smul t g e q
      calc
        MonoidAlgebra.single g 1 * conjugationTraceTerm t e q =
            (MonoidAlgebra.single g 1 * conjugationTraceTerm t e q *
              MonoidAlgebra.single g⁻¹ 1) *
              MonoidAlgebra.single g 1 := by
                symm
                calc
                  (MonoidAlgebra.single g 1 *
                        conjugationTraceTerm t e q *
                        MonoidAlgebra.single g⁻¹ 1) *
                      MonoidAlgebra.single g 1 =
                    MonoidAlgebra.single g 1 *
                      conjugationTraceTerm t e q *
                      (MonoidAlgebra.single g⁻¹ 1 *
                        MonoidAlgebra.single g 1) := by
                          noncomm_ring
                  _ = MonoidAlgebra.single g 1 *
                        conjugationTraceTerm t e q := by
                          rw [MonoidAlgebra.single_mul_single, one_mul,
                            inv_mul_cancel, ← MonoidAlgebra.one_def, mul_one]
        _ = conjugationTraceTerm t e (g • q) *
              MonoidAlgebra.single g 1 := by rw [← h]
    calc
      (∑ q, MonoidAlgebra.single g 1 *
          conjugationTraceTerm t e q) =
          ∑ q, conjugationTraceTerm t e (g • q) *
            MonoidAlgebra.single g 1 := by
              apply Finset.sum_congr rfl
              intro q _
              exact hterm q
      _ = ∑ q, conjugationTraceTerm t e q *
            MonoidAlgebra.single g 1 :=
          Equiv.sum_comp (MulAction.toPerm g)
            (fun q ↦ conjugationTraceTerm t e q *
              MonoidAlgebra.single g 1)
  · intro x y hx hy
    simp only [add_mul, mul_add, hx, hy]
  · intro r x hx
    simp only [smul_mul_assoc, mul_smul_comm, hx]

/-- Isolation says that the distinguished involution fixes only the base
centralizer coset. -/
theorem involution_fixed_centralizerCoset_iff
    {G : Type*} [Group G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    t • q = q ↔
      q = ((1 : G) :
        G ⧸ Subgroup.centralizer ({t} : Set G)) := by
  let C := Subgroup.centralizer ({t} : Set G)
  constructor
  · intro hq
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro g hfix
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C) at hfix
    have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
    have hconjC : g⁻¹ * t * g ∈ C := by
      have hmem := QuotientGroup.eq.mp hfix
      simpa only [mul_inv_rev, inv_inv, mul_assoc, htInv] using hmem
    have hconj : g⁻¹ * t * g = t := by
      have h := hisolated g⁻¹ (by
        simpa only [inv_inv] using
          (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC)
      simpa only [inv_inv] using h
    have hgC : g ∈ C := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      calc
        g * t = g * (g⁻¹ * t * g) := by rw [hconj]
        _ = t * g := by group
    exact QuotientGroup.eq.mpr (by
      simpa only [mul_one] using C.inv_mem hgC)
  · rintro rfl
    rw [MulAction.Quotient.smul_mk]
    change ((t * 1 : G) : G ⧸ C) = ((1 : G) : G ⧸ C)
    simp only [mul_one]
    exact QuotientGroup.eq.mpr (by
      have htC : t ∈ C := by
        rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      simpa only [mul_one] using C.inv_mem htC)

/-- Every conjugation-trace term has the augmentation of the original
centralizer vector. -/
theorem conjugationTraceTerm_augmentation
    {G : Type*} [Group G] (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G))))
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    Modular.groupAlgebraAugmentation (conjugationTraceTerm t e q) =
      Modular.groupAlgebraAugmentation
        (e : MonoidAlgebra (ZMod 2)
          (Subgroup.centralizer ({t} : Set G))) := by
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [conjugationTraceTerm_mk]
  simp only [map_mul, centralizerEmbedding_augmentation]
  simp [Modular.groupAlgebraAugmentation]

/-- A conjugation trace over an odd number of centralizer cosets preserves
augmentation one. -/
theorem conjugationTrace_augmentation_of_odd
    {G : Type*} [Group G] [Finite G]
    (t : G)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G))))
    (heAug : Modular.groupAlgebraAugmentation
      (e : MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G))) = 1)
    (hodd : Odd
      (Nat.card (G ⧸ Subgroup.centralizer ({t} : Set G)))) :
    Modular.groupAlgebraAugmentation (conjugationTrace t e) = 1 := by
  classical
  letI : Fintype (G ⧸ Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  rw [conjugationTrace_eq_sum, map_sum]
  simp_rw [conjugationTraceTerm_augmentation t e, heAug]
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    hodd.natCast_zmod_two, one_mul]

/-- Under isolation, coefficient restriction of the conjugation trace returns
the original centralizer vector. All non-base cosets form two-element orbits
under the distinguished involution and cancel in characteristic two. -/
theorem centralizerRestriction_conjugationTrace
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (e : Subring.center
      (MonoidAlgebra (ZMod 2)
        (Subgroup.centralizer ({t} : Set G)))) :
    Restriction.centralizerRestriction t (conjugationTrace t e) = e := by
  classical
  let C := Subgroup.centralizer ({t} : Set G)
  let X := G ⧸ C
  letI : Fintype X := Fintype.ofFinite X
  apply MonoidAlgebra.coeff_injective
  unfold MonoidAlgebra.coeff
  apply Finsupp.ext
  intro c
  change
    (MonoidAlgebra.coeff (conjugationTrace t e)) (c : G) =
      (MonoidAlgebra.coeff
        (e : MonoidAlgebra (ZMod 2) C)) c
  rw [conjugationTrace_eq_sum]
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  let σ : X → X := fun q ↦ t • q
  let v : X → ZMod 2 := fun q ↦ conjugationTraceTerm t e q c
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have hσ : Function.Involutive σ := by
    intro q
    dsimp only [σ]
    rw [← mul_smul, htSq, one_smul]
  have hv (q : X) : v (σ q) = v q := by
    dsimp only [v, σ]
    rw [conjugationTraceTerm_smul]
    rw [MonoidAlgebra.mul_single_apply,
      MonoidAlgebra.single_mul_apply]
    simp only [one_mul, mul_one, inv_inv]
    congr 1
    have hc : (c : G) * t = t * (c : G) :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp c.property
    rw [htInv]
    calc
      t * ((c : G) * t) = t * (t * (c : G)) := by rw [hc]
      _ = (t * t) * (c : G) := by
        rw [mul_assoc]
      _ = (c : G) := by rw [htSq, one_mul]
  have hsum :=
    Restriction.zmodTwo_sum_involution σ hσ v hv
  change (∑ q : X, v q) =
    (e : MonoidAlgebra (ZMod 2) C) c
  calc
    (∑ q : X, v q) =
        ∑ q : X, if σ q = q then v q else 0 := hsum
    _ = v ((1 : G) : X) := by
      dsimp only [σ]
      simp_rw [involution_fixed_centralizerCoset_iff
        t ht hisolated]
      exact Fintype.sum_ite_eq'
        (((1 : G) : X)) v
    _ = (e : MonoidAlgebra (ZMod 2) C) c := by
      dsimp only [v]
      rw [conjugationTraceTerm_mk]
      simp only [inv_one]
      rw [← MonoidAlgebra.one_def, one_mul, mul_one]
      have h :=
        congrArg
          (fun x : MonoidAlgebra (ZMod 2) C ↦ x c)
          (centralizerRestriction_centralizerEmbedding t e)
      exact
        (Restriction.centralizerRestriction_apply t
          (centralizerEmbedding t e) c).symm.trans h

/-- For an isolated involution with odd centralizer index, coefficient
restriction carries the ambient principal component exactly to the principal
component of the involution centralizer. -/
theorem centralizerRestriction_principalGroupAlgebraIdempotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (hodd : Odd
      (Nat.card
        (G ⧸ Subgroup.centralizer ({t} : Set G)))) :
    Restriction.centralizerRestriction t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G) =
      (Modular.principalGroupAlgebraIdempotent
          (Subgroup.centralizer ({t} : Set G)) :
        MonoidAlgebra (ZMod 2)
          (Subgroup.centralizer ({t} : Set G))) := by
  classical
  let C := Subgroup.centralizer ({t} : Set G)
  let A := MonoidAlgebra (ZMod 2) G
  let R := Subring.center A
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype A :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite R :=
    Finite.of_injective (fun x : R ↦ (x : A)) Subtype.val_injective
  letI : Fintype R := Fintype.ofFinite R
  let e : Subring.center (MonoidAlgebra (ZMod 2) C) :=
    Modular.principalGroupAlgebraIdempotent C
  let p : A :=
    Modular.principalGroupAlgebraIdempotent G
  let q : MonoidAlgebra (ZMod 2) C :=
    Restriction.centralizerRestriction t p
  let z : A := conjugationTrace t e
  have hzCenter : z ∈ Subring.center A :=
    conjugationTrace_mem_center t e
  let zR : R := ⟨z, hzCenter⟩
  obtain ⟨n, hnpos, hnIdem⟩ :=
    Modular.exists_pos_pow_isIdempotent R zR
  have heAug :
      Modular.groupAlgebraAugmentation
          (e : MonoidAlgebra (ZMod 2) C) = 1 :=
    Modular.principalGroupAlgebraIdempotent_augmentation C
  have hzAug :
      Modular.centerGroupAlgebraAugmentation zR = 1 :=
    conjugationTrace_augmentation_of_odd t e heAug hodd
  have hznAug :
      Modular.centerGroupAlgebraAugmentation (zR ^ n) = 1 := by
    rw [map_pow, hzAug, one_pow]
  have hcontain :=
    Modular.principalAugmentationIdempotent_mul_eq_self
      R (Modular.centerGroupAlgebraAugmentation (G := G))
      (zR ^ n) hnIdem hznAug
  have hpEq :
      (Modular.principalGroupAlgebraIdempotent G : A) =
        (Modular.principalAugmentationIdempotent R
          (Modular.centerGroupAlgebraAugmentation (G := G)) : R) := by
    rfl
  have hpMulPow : p * z ^ n = p := by
    change
      (Modular.principalGroupAlgebraIdempotent G : A) * z ^ n =
        (Modular.principalGroupAlgebraIdempotent G : A)
    rw [hpEq]
    exact congrArg Subtype.val hcontain
  have hpComm :
      MonoidAlgebra.single t 1 * p =
        p * MonoidAlgebra.single t 1 :=
    Subring.mem_center_iff.mp
      (Modular.principalGroupAlgebraIdempotent G).property
      (MonoidAlgebra.single t 1)
  have hzComm :
      MonoidAlgebra.single t 1 * z =
        z * MonoidAlgebra.single t 1 :=
    Subring.mem_center_iff.mp hzCenter
      (MonoidAlgebra.single t 1)
  have hzPowComm :
      MonoidAlgebra.single t 1 * z ^ n =
        z ^ n * MonoidAlgebra.single t 1 :=
    (show Commute (MonoidAlgebra.single t 1) z from hzComm).pow_right n
  have hBrz :
      Restriction.centralizerRestriction t z =
        (e : MonoidAlgebra (ZMod 2) C) :=
    centralizerRestriction_conjugationTrace t ht hisolated e
  have heIdem :
      IsIdempotentElem (e : MonoidAlgebra (ZMod 2) C) :=
    Modular.principalGroupAlgebraIdempotent_isIdempotent C
  have hBrPow :
      Restriction.centralizerRestriction t (z ^ n) =
        (e : MonoidAlgebra (ZMod 2) C) := by
    rw [Restriction.centralizerRestriction_pow t ht z hzComm n, hBrz]
    exact IsIdempotentElem.pow_eq heIdem hnpos.ne'
  have hright : q * (e : MonoidAlgebra (ZMod 2) C) = q := by
    change
      Restriction.centralizerRestriction t p *
          (e : MonoidAlgebra (ZMod 2) C) =
        Restriction.centralizerRestriction t p
    rw [← hBrPow,
      ← Restriction.centralizerRestriction_mul
        t ht p (z ^ n) hpComm hzPowComm,
      hpMulPow]
  have hleft : (e : MonoidAlgebra (ZMod 2) C) * q =
      (e : MonoidAlgebra (ZMod 2) C) := by
    exact
      Restriction.principalCentralizerIdempotent_mul_restriction_eq_self
        t ht
  have heComm :
      (e : MonoidAlgebra (ZMod 2) C) * q =
        q * (e : MonoidAlgebra (ZMod 2) C) :=
    (Subring.mem_center_iff.mp e.property q).symm
  change q = (e : MonoidAlgebra (ZMod 2) C)
  calc
    q = q * (e : MonoidAlgebra (ZMod 2) C) := hright.symm
    _ = (e : MonoidAlgebra (ZMod 2) C) * q := heComm.symm
    _ = (e : MonoidAlgebra (ZMod 2) C) := hleft

end Submission.Transfer
