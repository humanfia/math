import Submission.LocalBrauerOrdinaryDecomposition

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem centralIdempotent_mul_projectiveIdempotent_eq_zero_of_action_eq_zero
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (e : ModularGroupAlgebra G)
    (heidem : IsIdempotentElem e)
    (hecentral : ∀ a : ModularGroupAlgebra G, e * a = a * e)
    (haction : modularGroupAlgebraAction φ e = 0) :
    e * brauerIrrepProjectiveIdempotent φ = 0 := by
  let quotientMap :=
    Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
  letI := brauerIrrepQuotientModule φ
  let quotientProjective : brauerIrrepIdeal φ :=
    ⟨quotientMap (brauerIrrepProjectiveIdempotent φ), by
      rw [brauerIrrepProjectiveIdempotent_quotient,
        brauerIrrepIdeal_eq_span_quotientIdempotent]
      exact Ideal.mem_span_singleton_self _⟩
  let preimage := (brauerIrrepIdealEquiv φ).symm quotientProjective
  have hpreimage : e • preimage = 0 := by
    exact LinearMap.congr_fun haction preimage
  have hquotientPreimage : quotientMap e • preimage = 0 := by
    change e • preimage = 0
    exact hpreimage
  have hquotientProjective :
      quotientMap e • quotientProjective = 0 := by
    calc
      quotientMap e • quotientProjective =
          (brauerIrrepIdealEquiv φ) (quotientMap e • preimage) := by
        rw [map_smul]
        exact congrArg (quotientMap e • ·)
          ((brauerIrrepIdealEquiv φ).apply_symm_apply
            quotientProjective).symm
      _ = 0 := by rw [hquotientPreimage, map_zero]
  let ep := e * brauerIrrepProjectiveIdempotent φ
  have hepIdem : IsIdempotentElem ep := by
    change (e * brauerIrrepProjectiveIdempotent φ) *
        (e * brauerIrrepProjectiveIdempotent φ) =
      e * brauerIrrepProjectiveIdempotent φ
    calc
      (e * brauerIrrepProjectiveIdempotent φ) *
          (e * brauerIrrepProjectiveIdempotent φ) =
        e * (brauerIrrepProjectiveIdempotent φ * e) *
          brauerIrrepProjectiveIdempotent φ := by simp only [mul_assoc]
      _ = e * (e * brauerIrrepProjectiveIdempotent φ) *
          brauerIrrepProjectiveIdempotent φ := by
            rw [← hecentral (brauerIrrepProjectiveIdempotent φ)]
      _ = (e * e) *
          (brauerIrrepProjectiveIdempotent φ *
            brauerIrrepProjectiveIdempotent φ) := by
              simp only [mul_assoc]
      _ = e * brauerIrrepProjectiveIdempotent φ := by
        rw [heidem.eq,
          (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq]
  have hepMem : ep ∈ Ring.jacobson (ModularGroupAlgebra G) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotientMap (e * brauerIrrepProjectiveIdempotent φ) = 0
    simpa [quotientMap, quotientProjective] using
      congrArg Subtype.val hquotientProjective
  have hradicalNilpotent :=
    IsArtinianRing.isNilpotent_jacobson_bot
      (R := ModularGroupAlgebra G)
  rw [Ideal.jacobson_bot] at hradicalNilpotent
  obtain ⟨n, hn⟩ := hradicalNilpotent
  have hepNilpotent : IsNilpotent ep := by
    refine ⟨n, ?_⟩
    have hpow := Ideal.pow_mem_pow hepMem n
    rw [hn] at hpow
    exact hpow
  exact hepIdem.eq_zero_of_isNilpotent hepNilpotent

theorem brauerHomomorphism_blockIdempotent_mul_projectiveIdempotent_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hzero : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0) :
    brauerHomomorphism Q hQ (blockIdempotentFixed Q B) *
        brauerIrrepProjectiveIdempotent φ = 0 := by
  exact centralIdempotent_mul_projectiveIdempotent_eq_zero_of_action_eq_zero
    φ (brauerHomomorphism Q hQ (blockIdempotentFixed Q B))
    (brauerHomomorphism_blockIdempotent_isIdempotent Q hQ B)
    (brauerHomomorphism_blockIdempotent_central Q hQ B) hzero

private theorem coeff_mem_of_mem_smul_top_public
    {G : Type} [Group G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G}
    (hx : x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))) (g : G) : x.coeff g ∈ J := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    simpa using J.mul_mem_right (y.coeff g) hr
  · intro a b ha hb
    simpa using J.add_mem ha hb

private theorem mem_smul_top_of_coeff_mem_public
    {G : Type} [Group G] [Finite G] {J : Ideal BrauerWittRing}
    {x : MonoidAlgebra BrauerWittRing G}
    (hx : ∀ g, x.coeff g ∈ J) :
    x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  rw [← MonoidAlgebra.sum_coeff_single x,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Submodule.sum_mem
  intro g _
  have hsmul := Submodule.smul_mem_smul (hx g)
    (show MonoidAlgebra.single g 1 ∈
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) from Submodule.mem_top)
  simpa [MonoidAlgebra.smul_single] using hsmul

private theorem mul_mem_mul_smul_top_public
    {G : Type} [Group G] [Finite G] {J K : Ideal BrauerWittRing}
    {x y : MonoidAlgebra BrauerWittRing G}
    (hx : x ∈ J • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)))
    (hy : y ∈ K • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G))) :
    x * y ∈ (J * K) • (⊤ : Submodule BrauerWittRing
      (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem_public
  intro g
  rw [MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (by simp)]
  apply Ideal.sum_mem
  intro h _
  exact Ideal.mul_mem_mul
    (coeff_mem_of_mem_smul_top_public hx h)
    (coeff_mem_of_mem_smul_top_public hy (h⁻¹ * g))

private theorem mem_brauerWittIdeal_smul_top_of_reduction_eq_zero_public
    {G : Type} [Group G] [Finite G]
    {E : MonoidAlgebra BrauerWittRing G}
    (hE : brauerWittGroupAlgebraReduction G E = 0) :
    E ∈ Ideal.span {(2 : BrauerWittRing)} •
      (⊤ : Submodule BrauerWittRing
        (MonoidAlgebra BrauerWittRing G)) := by
  apply mem_smul_top_of_coeff_mem_public
  intro g
  rw [← brauerWittReduction_ker, RingHom.mem_ker]
  have hcoeff := congrArg
    (fun x : MonoidAlgebra BrauerField G ↦ x.coeff g) hE
  change brauerWittReduction (E.coeff g) = 0
  simpa [brauerWittGroupAlgebraReduction,
    MonoidAlgebra.coeff_mapRingHom] using hcoeff

theorem idempotent_eq_zero_of_brauerWittGroupAlgebraReduction_eq_zero
    {G : Type} [Group G] [Finite G]
    {E : MonoidAlgebra BrauerWittRing G} (hidem : IsIdempotentElem E)
    (hred : brauerWittGroupAlgebraReduction G E = 0) : E = 0 := by
  apply IsHausdorff.haus'
    (I := Ideal.span {(2 : BrauerWittRing)})
  intro n
  rw [SModEq.zero]
  have hone :=
    mem_brauerWittIdeal_smul_top_of_reduction_eq_zero_public hred
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul := mul_mem_mul_smul_top_public ih hone
      simpa [pow_succ, hidem.eq] using hmul

theorem localBrauerWittBlockFilter_mul_projectiveIdempotent_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (hzero : modularGroupAlgebraAction φ
      (brauerHomomorphism Q hQ (blockIdempotentFixed Q B)) = 0) :
    localBrauerWittBlockFilter Q hQ B *
        brauerIrrepWittProjectiveIdempotent φ = 0 := by
  have hproductIdempotent : IsIdempotentElem
      (localBrauerWittBlockFilter Q hQ B *
        brauerIrrepWittProjectiveIdempotent φ) := by
    change (localBrauerWittBlockFilter Q hQ B *
        brauerIrrepWittProjectiveIdempotent φ) *
      (localBrauerWittBlockFilter Q hQ B *
        brauerIrrepWittProjectiveIdempotent φ) =
      localBrauerWittBlockFilter Q hQ B *
        brauerIrrepWittProjectiveIdempotent φ
    calc
      (localBrauerWittBlockFilter Q hQ B *
          brauerIrrepWittProjectiveIdempotent φ) *
        (localBrauerWittBlockFilter Q hQ B *
          brauerIrrepWittProjectiveIdempotent φ) =
        localBrauerWittBlockFilter Q hQ B *
          (brauerIrrepWittProjectiveIdempotent φ *
            localBrauerWittBlockFilter Q hQ B) *
          brauerIrrepWittProjectiveIdempotent φ := by
            simp only [mul_assoc]
      _ = localBrauerWittBlockFilter Q hQ B *
          (localBrauerWittBlockFilter Q hQ B *
            brauerIrrepWittProjectiveIdempotent φ) *
          brauerIrrepWittProjectiveIdempotent φ := by
            rw [← localBrauerWittBlockFilter_central Q hQ B]
      _ = (localBrauerWittBlockFilter Q hQ B *
            localBrauerWittBlockFilter Q hQ B) *
          (brauerIrrepWittProjectiveIdempotent φ *
            brauerIrrepWittProjectiveIdempotent φ) := by
              simp only [mul_assoc]
      _ = localBrauerWittBlockFilter Q hQ B *
          brauerIrrepWittProjectiveIdempotent φ := by
        rw [(localBrauerWittBlockFilter_isIdempotent Q hQ B).eq,
          (brauerIrrepWittProjectiveIdempotent_isIdempotent φ).eq]
  apply idempotent_eq_zero_of_brauerWittGroupAlgebraReduction_eq_zero
    hproductIdempotent
  rw [map_mul, localBrauerWittBlockFilter_reduction,
    brauerIrrepWittProjectiveIdempotent_reduction]
  exact brauerHomomorphism_blockIdempotent_mul_projectiveIdempotent_eq_zero
    Q hQ B φ hzero

end

end Submission
