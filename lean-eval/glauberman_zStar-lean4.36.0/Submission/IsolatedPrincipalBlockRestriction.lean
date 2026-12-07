import Submission.PrincipalBlockPrimeFieldDescent
import Submission.IsolatedInvolutionFactorOrbit

namespace Submission

open scoped BigOperators
noncomputable section

attribute [local instance] Fintype.ofFinite

theorem exists_positive_pow_isIdempotentElem_of_finite
    {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  obtain ⟨i, j, hij, hpow⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
  wlog hlt : i < j generalizing i j
  · have hji : j < i := by omega
    exact this j i hij.symm hpow.symm hji
  let d := j - i
  let n := d * (i + 1)
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hn : 0 < n := Nat.mul_pos hd (Nat.succ_pos i)
  have hle : i ≤ n := by
    dsimp only [n]
    nlinarith
  have hshift (a : ℕ) (ha : i ≤ a) : x ^ (a + d) = x ^ a := by
    calc
      x ^ (a + d) = x ^ (j + (a - i)) := by
        congr 1
        dsimp only [d]
        omega
      _ = x ^ j * x ^ (a - i) := by rw [pow_add]
      _ = x ^ i * x ^ (a - i) := by rw [hpow]
      _ = x ^ (i + (a - i)) := by rw [pow_add]
      _ = x ^ a := by rw [Nat.add_sub_of_le ha]
  have hperiod (m : ℕ) : x ^ (n + m * d) = x ^ n := by
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          x ^ (n + (m + 1) * d) = x ^ ((n + m * d) + d) := by
            congr 1
            rw [Nat.add_mul, one_mul]
            omega
          _ = x ^ (n + m * d) :=
            hshift _ (hle.trans (Nat.le_add_right n (m * d)))
          _ = x ^ n := ih
  refine ⟨n, hn, ?_⟩
  rw [show IsIdempotentElem (x ^ n) ↔ x ^ (n + n) = x ^ n by
    simp only [IsIdempotentElem, ← pow_add]]
  simpa only [n, Nat.mul_comm] using hperiod (i + 1)

theorem brauerGroupAlgebraFrobeniusEquiv_brauerCentralizerEmbedding
    {G : Type} [Group G] (t : G)
    (z : MonoidAlgebra BrauerField
      (Subgroup.centralizer ({t} : Set G))) :
    brauerGroupAlgebraFrobeniusEquiv G
        (brauerCentralizerEmbedding t z) =
      brauerCentralizerEmbedding t
        (brauerGroupAlgebraFrobeniusEquiv
          (Subgroup.centralizer ({t} : Set G)) z) := by
  let left : MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)) →+*
      MonoidAlgebra BrauerField G :=
    (brauerGroupAlgebraFrobeniusEquiv G).toRingHom.comp
      (brauerCentralizerEmbedding t).toRingHom
  let right : MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)) →+*
      MonoidAlgebra BrauerField G :=
    (brauerCentralizerEmbedding t).toRingHom.comp
      (brauerGroupAlgebraFrobeniusEquiv
        (Subgroup.centralizer ({t} : Set G))).toRingHom
  have hhom : left = right := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [left, right, brauerGroupAlgebraFrobeniusEquiv,
        brauerFieldFrobeniusEquiv]
    · intro c
      simp [left, right, brauerGroupAlgebraFrobeniusEquiv]
  exact DFunLike.congr_fun hhom z

theorem brauerGroupAlgebraFrobeniusEquiv_brauerConjugationTraceTerm
    {G : Type} [Group G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G))))
    (hz : brauerGroupAlgebraFrobeniusEquiv
        (Subgroup.centralizer ({t} : Set G)) z.1 = z.1)
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    brauerGroupAlgebraFrobeniusEquiv G
        (brauerConjugationTraceTerm t z q) =
      brauerConjugationTraceTerm t z q := by
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [brauerConjugationTraceTerm_mk]
  simp only [map_mul]
  rw [brauerGroupAlgebraFrobeniusEquiv_brauerCentralizerEmbedding, hz]
  simp [brauerGroupAlgebraFrobeniusEquiv,
    brauerFieldFrobeniusEquiv]

theorem brauerConjugationTrace_principalBlock_frobenius
    {G : Type} [Group G] [Finite G] (t : G) :
    brauerGroupAlgebraFrobeniusEquiv G
        (brauerConjugationTrace t
          (blockIdempotentCenter
            (principalBlock
              (Subgroup.centralizer ({t} : Set G))))) =
      brauerConjugationTrace t
        (blockIdempotentCenter
          (principalBlock
            (Subgroup.centralizer ({t} : Set G)))) := by
  rw [brauerConjugationTrace, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply brauerGroupAlgebraFrobeniusEquiv_brauerConjugationTraceTerm
  exact principalBlockIdempotent_frobenius
    (Subgroup.centralizer ({t} : Set G))

theorem exists_zmodTwo_coeff_of_frobenius_fixed
    {G : Type} [Group G] [Finite G]
    (x : MonoidAlgebra BrauerField G)
    (hx : brauerGroupAlgebraFrobeniusEquiv G x = x) (g : G) :
    ∃ r : ZMod 2,
      algebraMap (ZMod 2) BrauerField r = x.coeff g := by
  have hcoeff := congrArg
    (fun z : MonoidAlgebra BrauerField G ↦ z.coeff g) hx
  have hsquare : (x.coeff g) ^ 2 = x.coeff g := by
    simpa only [brauerGroupAlgebraFrobeniusEquiv,
      MonoidAlgebra.coeff_mapRingEquiv,
      brauerFieldFrobeniusEquiv_apply] using hcoeff
  have hfactor : x.coeff g * (x.coeff g - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr (by simpa only [pow_two] using hsquare)
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hfactor with hzero | hone
  · exact ⟨0, by simpa only [map_zero] using hzero.symm⟩
  · have : x.coeff g = 1 := sub_eq_zero.mp hone
    exact ⟨1, by simpa only [map_one] using this.symm⟩

noncomputable def zmodTwoDescentOfFrobeniusFixed
    {G : Type} [Group G] [Finite G]
    (x : MonoidAlgebra BrauerField G)
    (hx : brauerGroupAlgebraFrobeniusEquiv G x = x) :
    MonoidAlgebra (ZMod 2) G := by
  classical
  exact MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun g ↦
      Classical.choose
        (exists_zmodTwo_coeff_of_frobenius_fixed x hx g))

@[simp]
theorem zmodTwoDescentOfFrobeniusFixed_coeff
    {G : Type} [Group G] [Finite G]
    (x : MonoidAlgebra BrauerField G)
    (hx : brauerGroupAlgebraFrobeniusEquiv G x = x) (g : G) :
    (zmodTwoDescentOfFrobeniusFixed x hx).coeff g =
      Classical.choose
        (exists_zmodTwo_coeff_of_frobenius_fixed x hx g) := by
  rw [zmodTwoDescentOfFrobeniusFixed]
  change (Finsupp.equivFunOnFinite.symm (fun h : G ↦
      Classical.choose
        (exists_zmodTwo_coeff_of_frobenius_fixed x hx h))) g = _
  exact congrFun
    (Finsupp.equivFunOnFinite.apply_symm_apply fun h : G ↦
      Classical.choose
        (exists_zmodTwo_coeff_of_frobenius_fixed x hx h)) g

theorem zmodTwoDescentOfFrobeniusFixed_scalarExtension
    {G : Type} [Group G] [Finite G]
    (x : MonoidAlgebra BrauerField G)
    (hx : brauerGroupAlgebraFrobeniusEquiv G x = x) :
    MonoidAlgebra.mapRingHom G (algebraMap (ZMod 2) BrauerField)
        (zmodTwoDescentOfFrobeniusFixed x hx) = x := by
  ext g
  rw [MonoidAlgebra.coeff_mapRingHom,
    zmodTwoDescentOfFrobeniusFixed_coeff]
  exact Classical.choose_spec
    (exists_zmodTwo_coeff_of_frobenius_fixed x hx g)

local instance finiteZModTwoGroupAlgebra
    {G : Type} [Group G] [Finite G] :
    Finite (MonoidAlgebra (ZMod 2) G) :=
  Finite.of_injective
    (fun x : MonoidAlgebra (ZMod 2) G ↦ fun g ↦ x.coeff g)
    (by
      intro x y hxy
      apply MonoidAlgebra.coeff_injective
      exact Finsupp.ext fun g ↦ congrFun hxy g)

theorem modularGroupAlgebraAugmentation_brauerCentralizerEmbedding
    {G : Type} [Group G] (t : G)
    (z : MonoidAlgebra BrauerField
      (Subgroup.centralizer ({t} : Set G))) :
    modularGroupAlgebraAugmentation (brauerCentralizerEmbedding t z) =
      modularGroupAlgebraAugmentation z := by
  let left : MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)) →+* BrauerField :=
    modularGroupAlgebraAugmentation.toRingHom.comp
      (brauerCentralizerEmbedding t).toRingHom
  let right : MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)) →+* BrauerField :=
    modularGroupAlgebraAugmentation.toRingHom
  have hhom : left = right := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [left, right, modularGroupAlgebraAugmentation]
    · intro c
      simp [left, right, modularGroupAlgebraAugmentation]
  exact DFunLike.congr_fun hhom z

theorem modularGroupAlgebraAugmentation_brauerConjugationTraceTerm
    {G : Type} [Group G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G))))
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    modularGroupAlgebraAugmentation
        (brauerConjugationTraceTerm t z q) =
      modularGroupAlgebraAugmentation z.1 := by
  refine QuotientGroup.induction_on q ?_
  intro g
  rw [brauerConjugationTraceTerm_mk, map_mul, map_mul,
    modularGroupAlgebraAugmentation_brauerCentralizerEmbedding]
  simp [modularGroupAlgebraAugmentation]

theorem modularGroupAlgebraAugmentation_brauerConjugationTrace
    {G : Type} [Group G] [Finite G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)))) :
    modularGroupAlgebraAugmentation (brauerConjugationTrace t z) =
      (Subgroup.centralizer ({t} : Set G)).index •
        modularGroupAlgebraAugmentation z.1 := by
  classical
  letI : Fintype (G ⧸ Subgroup.centralizer ({t} : Set G)) :=
    QuotientGroup.fintype (Subgroup.centralizer ({t} : Set G))
  rw [brauerConjugationTrace, map_sum]
  simp_rw [modularGroupAlgebraAugmentation_brauerConjugationTraceTerm]
  rw [Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

theorem modularGroupAlgebraAugmentation_brauerConjugationTrace_principal
    {G : Type} [Group G] [Finite G] (t : G)
    (hodd : Odd (Subgroup.centralizer ({t} : Set G)).index) :
    modularGroupAlgebraAugmentation
        (brauerConjugationTrace t
          (blockIdempotentCenter
            (principalBlock
              (Subgroup.centralizer ({t} : Set G))))) = 1 := by
  rw [modularGroupAlgebraAugmentation_brauerConjugationTrace,
    show modularGroupAlgebraAugmentation
        (blockIdempotentCenter
          (principalBlock
            (Subgroup.centralizer ({t} : Set G)))).1 = 1 from
      principalBlock_augmentation_eq_one
        (Subgroup.centralizer ({t} : Set G)), nsmul_one]
  rw [CharP.cast_eq_mod BrauerField 2, Nat.odd_iff.mp hodd]
  rfl

noncomputable def involutionCentralizerRestrictionCenterAlgHom
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ModularGroupAlgebraCenter G →ₐ[BrauerField]
      MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)) :=
  (involutionCentralizerAlgEquiv t).toAlgHom.comp
    ((Subalgebra.val
      (ModularGroupAlgebraCenter
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)))).comp
      (brauerHomomorphismCenter (Subgroup.zpowers t) hQ))

theorem involutionCentralizerRestrictionCenterAlgHom_apply
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (x : ModularGroupAlgebraCenter G) :
    involutionCentralizerRestrictionCenterAlgHom t hQ x =
      involutionCentralizerRestriction t x.1 := by
  exact involutionCentralizerAlgEquiv_brauerHomomorphismCenter t hQ x

theorem involutionCentralizerRestriction_mul_of_central
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (x y : ModularGroupAlgebraCenter G) :
    involutionCentralizerRestriction t (x.1 * y.1) =
      involutionCentralizerRestriction t x.1 *
        involutionCentralizerRestriction t y.1 := by
  calc
    involutionCentralizerRestriction t (x.1 * y.1) =
        involutionCentralizerRestrictionCenterAlgHom t hQ (x * y) := by
          rw [involutionCentralizerRestrictionCenterAlgHom_apply]
          rfl
    _ = involutionCentralizerRestrictionCenterAlgHom t hQ x *
          involutionCentralizerRestrictionCenterAlgHom t hQ y := by
            rw [map_mul]
    _ = involutionCentralizerRestriction t x.1 *
          involutionCentralizerRestriction t y.1 := by
            rw [involutionCentralizerRestrictionCenterAlgHom_apply,
              involutionCentralizerRestrictionCenterAlgHom_apply]

theorem involutionCentralizerRestriction_pow_of_central
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (x : ModularGroupAlgebraCenter G) (n : ℕ) :
    involutionCentralizerRestriction t (x.1 ^ n) =
      (involutionCentralizerRestriction t x.1) ^ n := by
  calc
    involutionCentralizerRestriction t (x.1 ^ n) =
        involutionCentralizerRestrictionCenterAlgHom t hQ (x ^ n) := by
          rw [involutionCentralizerRestrictionCenterAlgHom_apply]
          rfl
    _ = (involutionCentralizerRestrictionCenterAlgHom t hQ x) ^ n := by
      rw [map_pow]
    _ = (involutionCentralizerRestriction t x.1) ^ n := by
      rw [involutionCentralizerRestrictionCenterAlgHom_apply]

theorem modularGroupAlgebraAugmentation_involutionCentralizerAlgEquiv
    {G : Type} [Group G] (t : G)
    (x : MonoidAlgebra BrauerField
      (Subgroup.centralizer (Subgroup.zpowers t : Set G))) :
    modularGroupAlgebraAugmentation (involutionCentralizerAlgEquiv t x) =
      modularGroupAlgebraAugmentation x := by
  let left : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) →+*
      BrauerField :=
    modularGroupAlgebraAugmentation.toRingHom.comp
      (involutionCentralizerAlgEquiv t).toRingEquiv.toRingHom
  let right : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) →+*
      BrauerField :=
    modularGroupAlgebraAugmentation.toRingHom
  have hhom : left = right := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [left, right, involutionCentralizerAlgEquiv,
        modularGroupAlgebraAugmentation]
    · intro c
      simp [left, right, involutionCentralizerAlgEquiv,
        modularGroupAlgebraAugmentation]
  exact DFunLike.congr_fun hhom x

theorem involutionCentralizerRestriction_principalBlock_augmentation_eq_one
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    modularGroupAlgebraAugmentation
        (involutionCentralizerRestriction t
          (blockIdempotent (principalBlock G))) = 1 := by
  have hrestriction :=
    involutionCentralizerAlgEquiv_brauerHomomorphismCenter t hQ
      (blockIdempotentCenter (principalBlock G))
  change involutionCentralizerAlgEquiv t
      (brauerHomomorphismCenter (Subgroup.zpowers t) hQ
        (blockIdempotentCenter (principalBlock G))).1 =
    involutionCentralizerRestriction t
      (blockIdempotent (principalBlock G)) at hrestriction
  rw [← hrestriction,
    modularGroupAlgebraAugmentation_involutionCentralizerAlgEquiv]
  exact principalBlock_brauerImage_augmentation_eq_one
    (Subgroup.zpowers t) hQ

theorem principalBlockIdempotent_mul_eq_self_of_idempotent_central_augmentation_one
    {G : Type} [Group G] [Finite G]
    (r : MonoidAlgebra BrauerField G)
    (hrIdempotent : IsIdempotentElem r)
    (hrCentral : ∀ z, r * z = z * r)
    (hrAugmentation : modularGroupAlgebraAugmentation r = 1) :
    blockIdempotent (principalBlock G) * r =
      blockIdempotent (principalBlock G) := by
  let e := blockIdempotent (principalBlock G)
  let f := e * r
  have hePrimitive : IsPrimitiveCentralIdempotent e :=
    blockIdempotent_primitive (principalBlock G)
  have hefCommute : Commute e r := by
    exact (hrCentral e).symm
  have hfIdempotent : IsIdempotentElem f := by
    exact IsIdempotentElem.mul_of_commute
      hefCommute hePrimitive.1 hrIdempotent
  have hfCentral : ∀ z, f * z = z * f := by
    intro z
    dsimp only [f]
    calc
      (e * r) * z = e * (r * z) := by rw [mul_assoc]
      _ = e * (z * r) := by rw [hrCentral z]
      _ = (e * z) * r := by rw [mul_assoc]
      _ = (z * e) * r := by rw [hePrimitive.2.1 z]
      _ = z * (e * r) := by rw [mul_assoc]
  have hfe : f * e = f := by
    dsimp only [f]
    calc
      (e * r) * e = e * (r * e) := by rw [mul_assoc]
      _ = e * (e * r) := by rw [hrCentral e]
      _ = (e * e) * r := by rw [mul_assoc]
      _ = e * r := by rw [hePrimitive.1.eq]
  have hfNe : f ≠ 0 := by
    intro hzero
    have hmapped := congrArg modularGroupAlgebraAugmentation hzero
    dsimp only [f, e] at hmapped
    rw [map_mul, principalBlock_augmentation_eq_one,
      hrAugmentation, one_mul, map_zero] at hmapped
    exact one_ne_zero hmapped
  rcases hePrimitive.2.2.2 f hfIdempotent hfCentral hfe with hzero | heq
  · exact (hfNe hzero).elim
  · exact heq

theorem involutionCentralizerRestriction_principalBlock
    {G : Type} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (hodd : Odd (Subgroup.centralizer ({t} : Set G)).index) :
    involutionCentralizerRestriction t
        (blockIdempotent (principalBlock G)) =
      blockIdempotent
        (principalBlock (Subgroup.centralizer ({t} : Set G))) := by
  let localCenter := blockIdempotentCenter
    (principalBlock (Subgroup.centralizer ({t} : Set G)))
  let trace := brauerConjugationTrace t localCenter
  have htraceFrobenius : brauerGroupAlgebraFrobeniusEquiv G trace = trace := by
    exact brauerConjugationTrace_principalBlock_frobenius t
  let descended := zmodTwoDescentOfFrobeniusFixed trace htraceFrobenius
  obtain ⟨n, hn, hdescendedIdempotent⟩ :=
    exists_positive_pow_isIdempotentElem_of_finite descended
  have hdescendedScalar :
      MonoidAlgebra.mapRingHom G (algebraMap (ZMod 2) BrauerField)
          descended = trace := by
    exact zmodTwoDescentOfFrobeniusFixed_scalarExtension
      trace htraceFrobenius
  have htracePowScalar :
      MonoidAlgebra.mapRingHom G (algebraMap (ZMod 2) BrauerField)
          (descended ^ n) = trace ^ n := by
    rw [map_pow, hdescendedScalar]
  have htracePowIdempotent : IsIdempotentElem (trace ^ n) := by
    rw [← htracePowScalar]
    exact hdescendedIdempotent.map
      (MonoidAlgebra.mapRingHom G (algebraMap (ZMod 2) BrauerField))
  let traceCenter : ModularGroupAlgebraCenter G :=
    brauerConjugationTraceCenter t localCenter
  have htracePowCentral : ∀ z, trace ^ n * z = z * trace ^ n := by
    intro z
    have hcenter := Subalgebra.mem_center_iff.mp (traceCenter ^ n).2 z
    exact hcenter.symm
  have htraceAugmentation : modularGroupAlgebraAugmentation trace = 1 := by
    exact modularGroupAlgebraAugmentation_brauerConjugationTrace_principal
      t hodd
  have htracePowAugmentation :
      modularGroupAlgebraAugmentation (trace ^ n) = 1 := by
    rw [map_pow, htraceAugmentation, one_pow]
  have habsorb :
      blockIdempotent (principalBlock G) * trace ^ n =
        blockIdempotent (principalBlock G) :=
    principalBlockIdempotent_mul_eq_self_of_idempotent_central_augmentation_one
      (trace ^ n) htracePowIdempotent htracePowCentral
      htracePowAugmentation
  have hrestricted := congrArg (involutionCentralizerRestriction t) habsorb
  let ambientPrincipalCenter := blockIdempotentCenter (principalBlock G)
  change involutionCentralizerRestriction t
      (ambientPrincipalCenter.1 * (traceCenter ^ n).1) =
    involutionCentralizerRestriction t ambientPrincipalCenter.1 at hrestricted
  rw [involutionCentralizerRestriction_mul_of_central t hQ] at hrestricted
  change involutionCentralizerRestriction t ambientPrincipalCenter.1 *
      involutionCentralizerRestriction t (traceCenter.1 ^ n) =
    involutionCentralizerRestriction t ambientPrincipalCenter.1 at hrestricted
  rw [involutionCentralizerRestriction_pow_of_central t hQ traceCenter n,
    show involutionCentralizerRestriction t traceCenter.1 = localCenter.1 from
      involutionCentralizerRestriction_brauerConjugationTrace
        t ht hisolated localCenter] at hrestricted
  have hlocalPow : localCenter.1 ^ n = localCenter.1 := by
    dsimp only [localCenter]
    exact (blockIdempotent_primitive
      (principalBlock (Subgroup.centralizer ({t} : Set G)))).1.pow_eq
        (Nat.ne_of_gt hn)
  rw [hlocalPow] at hrestricted
  let restricted := involutionCentralizerRestriction t
    (blockIdempotent (principalBlock G))
  have hrestrictedIdempotent : IsIdempotentElem restricted := by
    dsimp only [restricted]
    rw [← involutionBrauerBlockFilter_eq_centralizerRestriction
      t hQ (principalBlock G)]
    exact involutionBrauerBlockFilter_isIdempotent
      t hQ (principalBlock G)
  have hrestrictedCentral : ∀ z, restricted * z = z * restricted := by
    intro z
    dsimp only [restricted]
    rw [← involutionBrauerBlockFilter_eq_centralizerRestriction
      t hQ (principalBlock G)]
    exact involutionBrauerBlockFilter_central
      t hQ (principalBlock G) z
  have hrestrictedNe : restricted ≠ 0 := by
    intro hzero
    have hmapped := congrArg modularGroupAlgebraAugmentation hzero
    dsimp only [restricted] at hmapped
    rw [involutionCentralizerRestriction_principalBlock_augmentation_eq_one
      t hQ, map_zero] at hmapped
    exact one_ne_zero hmapped
  have hsub : restricted * localCenter.1 = restricted := by
    exact hrestricted
  rcases (blockIdempotent_primitive
      (principalBlock (Subgroup.centralizer ({t} : Set G)))).2.2.2
      restricted hrestrictedIdempotent hrestrictedCentral hsub with
    hzero | heq
  · exact (hrestrictedNe hzero).elim
  · exact heq

end

end Submission
