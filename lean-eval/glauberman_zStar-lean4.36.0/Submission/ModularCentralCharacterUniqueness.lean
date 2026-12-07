import Submission.InducedModularCentralCharacter
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Idempotents

namespace Submission

noncomputable section

local instance modularCentralCharacterUniquenessDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

theorem modularCenterAlgHom_eq_of_block_value_one
    {G : Type} [Group G] [Finite G]
    (ω₁ ω₂ : ModularGroupAlgebraCenter G →ₐ[BrauerField] BrauerField)
    (B : BrauerBlock G)
    (hω₁ : ω₁ (blockIdempotentCenter B) = 1)
    (hω₂ : ω₂ (blockIdempotentCenter B) = 1) :
    ω₁ = ω₂ := by
  let A := ModularGroupAlgebraCenter G
  letI : IsArtinian BrauerField A := inferInstance
  letI : IsArtinianRing A := isArtinian_of_tower BrauerField inferInstance
  have hω₁Surjective : Function.Surjective ω₁ := by
    intro r
    refine ⟨algebraMap BrauerField A r, ?_⟩
    exact ω₁.commutes r
  have hω₂Surjective : Function.Surjective ω₂ := by
    intro r
    refine ⟨algebraMap BrauerField A r, ?_⟩
    exact ω₂.commutes r
  let I : MaximalSpectrum A :=
    ⟨RingHom.ker ω₁.toRingHom,
      RingHom.ker_isMaximal_of_surjective ω₁.toRingHom hω₁Surjective⟩
  let J : MaximalSpectrum A :=
    ⟨RingHom.ker ω₂.toRingHom,
      RingHom.ker_isMaximal_of_surjective ω₂.toRingHom hω₂Surjective⟩
  have hIJ : I = J := by
    by_contra hne
    let separator : ∀ K : MaximalSpectrum A, A ⧸ K.asIdeal :=
      fun K ↦ if K = I then 1 else 0
    have hseparator : IsIdempotentElem separator := by
      change separator * separator = separator
      funext K
      by_cases hKI : K = I
      · subst K
        simp [separator]
      · simp [separator, hKI]
    let quotientSeparator : A ⧸ nilradical A :=
      (IsArtinianRing.quotNilradicalEquivPi A).symm separator
    have hquotientSeparator : IsIdempotentElem quotientSeparator := by
      exact hseparator.map
        (IsArtinianRing.quotNilradicalEquivPi A).symm.toRingHom
    have hnilpotentKernel : ∀ a ∈ RingHom.ker
        (Ideal.Quotient.mk (nilradical A)), IsNilpotent a := by
      intro a ha
      apply mem_nilradical.mp
      exact Ideal.Quotient.eq_zero_iff_mem.mp ha
    obtain ⟨f, hfIdempotent, hfQuotient⟩ :=
      exists_isIdempotentElem_eq_of_ker_isNilpotent
        (Ideal.Quotient.mk (nilradical A)) hnilpotentKernel
        quotientSeparator
        (Ideal.Quotient.mk_surjective quotientSeparator)
        hquotientSeparator
    have hfIQuotient : Ideal.Quotient.mk I.asIdeal f = 1 := by
      change IsArtinianRing.quotNilradicalEquivPi A
        (Ideal.Quotient.mk (nilradical A) f) I = 1
      rw [hfQuotient]
      exact
        (congrFun
          ((IsArtinianRing.quotNilradicalEquivPi A).apply_symm_apply separator) I).trans
          (by simp [separator])
    have hfJQuotient : Ideal.Quotient.mk J.asIdeal f = 0 := by
      change IsArtinianRing.quotNilradicalEquivPi A
        (Ideal.Quotient.mk (nilradical A) f) J = 0
      rw [hfQuotient]
      exact
        (congrFun
          ((IsArtinianRing.quotNilradicalEquivPi A).apply_symm_apply separator) J).trans
          (by simp [separator, Ne.symm hne])
    have hfω₁ : ω₁ f = 1 := by
      have hmem : f - 1 ∈ I.asIdeal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change Ideal.Quotient.mk I.asIdeal (f - 1) = 0
        calc
          Ideal.Quotient.mk I.asIdeal (f - 1) =
              Ideal.Quotient.mk I.asIdeal f -
                Ideal.Quotient.mk I.asIdeal 1 := by
            exact map_sub (Ideal.Quotient.mk I.asIdeal) f 1
          _ = 1 - 1 := by rw [hfIQuotient, map_one]
          _ = 0 := sub_self 1
      change f - 1 ∈ RingHom.ker ω₁.toRingHom at hmem
      have hzero := RingHom.mem_ker.mp hmem
      exact sub_eq_zero.mp (by simpa using hzero)
    have hfω₂ : ω₂ f = 0 := by
      have hmem : f ∈ J.asIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp hfJQuotient
      change f ∈ RingHom.ker ω₂.toRingHom at hmem
      exact RingHom.mem_ker.mp hmem
    let e := blockIdempotentCenter B
    let subIdempotent : A := f * e
    have hsubIdempotent : IsIdempotentElem subIdempotent := by
      change (f * e) * (f * e) = f * e
      calc
        (f * e) * (f * e) = (f * f) * (e * e) := by ac_rfl
        _ = f * e := by
          rw [hfIdempotent.eq]
          apply congrArg (f * ·)
          apply Subtype.ext
          exact blockIdempotent_mul_self B
    have hsubCentral : ∀ z : MonoidAlgebra BrauerField G,
        subIdempotent.1 * z = z * subIdempotent.1 := by
      intro z
      exact (Subalgebra.mem_center_iff.mp subIdempotent.2 z).symm
    have hsubLe : subIdempotent.1 * (blockIdempotent B) =
        subIdempotent.1 := by
      change (f.1 * blockIdempotent B) * blockIdempotent B =
        f.1 * blockIdempotent B
      rw [mul_assoc, blockIdempotent_mul_self]
    have hsubIdempotentVal : IsIdempotentElem subIdempotent.1 :=
      hsubIdempotent.map
        (Subalgebra.val (Subalgebra.center BrauerField
          (MonoidAlgebra BrauerField G))).toRingHom
    rcases (blockIdempotent_primitive B).2.2.2 subIdempotent.1
        hsubIdempotentVal hsubCentral hsubLe with hzero | heq
    · have hsubtypeZero : subIdempotent = 0 := Subtype.ext hzero
      have hvalue : ω₁ subIdempotent = 1 := by
        change ω₁ (f * e) = 1
        rw [map_mul, hfω₁, hω₁, one_mul]
      rw [hsubtypeZero, map_zero] at hvalue
      exact zero_ne_one hvalue
    · have hsubtypeEq : subIdempotent = e := Subtype.ext heq
      have hvalue : ω₂ subIdempotent = 0 := by
        change ω₂ (f * e) = 0
        rw [map_mul, hfω₂, zero_mul]
      rw [hsubtypeEq, hω₂] at hvalue
      exact one_ne_zero hvalue
  apply AlgHom.ext
  intro z
  have hker : RingHom.ker ω₁.toRingHom = RingHom.ker ω₂.toRingHom := by
    exact congrArg MaximalSpectrum.asIdeal hIJ
  have hmem₁ : z - algebraMap BrauerField A (ω₁ z) ∈
      RingHom.ker ω₁.toRingHom := by
    rw [RingHom.mem_ker]
    change ω₁ (z - algebraMap BrauerField A (ω₁ z)) = 0
    rw [map_sub, ω₁.commutes]
    exact sub_self _
  have hmem₂ : z - algebraMap BrauerField A (ω₁ z) ∈
      RingHom.ker ω₂.toRingHom := hker ▸ hmem₁
  have hzero := RingHom.mem_ker.mp hmem₂
  rw [map_sub] at hzero
  change ω₂ z - ω₂ (algebraMap BrauerField A (ω₁ z)) = 0 at hzero
  have hscalar : ω₂ (algebraMap BrauerField A (ω₁ z)) = ω₁ z :=
    ω₂.commutes (ω₁ z)
  rw [hscalar] at hzero
  have heq : ω₂ z = ω₁ z :=
    sub_eq_zero.mp hzero
  exact heq.symm

noncomputable def brauerImagePrimitiveFactorIrrep
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    BrauerIrrep (Subgroup.centralizer (Q : Set G)) :=
  Classical.choose (exists_brauerIrrep_mem_block
    (brauerImagePrimitiveFactorBlock x))

theorem brauerImagePrimitiveFactorIrrep_block
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    Quotient.mk' (Sum.inr (brauerImagePrimitiveFactorIrrep x) :
      BlockVertex (Subgroup.centralizer (Q : Set G))) =
        brauerImagePrimitiveFactorBlock x :=
  Classical.choose_spec (exists_brauerIrrep_mem_block
    (brauerImagePrimitiveFactorBlock x))

theorem inducedModularCentralCharacter_factor_eq
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x y : BrauerImagePrimitiveFactor Q hQ B) :
    inducedModularCentralCharacter Q hQ
        (brauerImagePrimitiveFactorIrrep x) =
      inducedModularCentralCharacter Q hQ
        (brauerImagePrimitiveFactorIrrep y) := by
  apply modularCenterAlgHom_eq_of_block_value_one _ _ B
  · exact inducedModularCentralCharacter_block_eq_one_of_primitiveFactor
      Q hQ B x (brauerImagePrimitiveFactorIrrep x)
        (brauerImagePrimitiveFactorIrrep_block x)
  · exact inducedModularCentralCharacter_block_eq_one_of_primitiveFactor
      Q hQ B y (brauerImagePrimitiveFactorIrrep y)
        (brauerImagePrimitiveFactorIrrep_block y)

end

end Submission
