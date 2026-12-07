import Submission.PrimitiveCentralBlock

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance brauerImageFactorCentralCharacterDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

noncomputable def primitiveCentralBlock
    {G : Type} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (he : IsPrimitiveCentralIdempotent e) : BrauerBlock G :=
  Classical.choose (exists_blockIdempotent_eq_of_primitiveCentral e he)

theorem primitiveCentralBlock_spec
    {G : Type} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (he : IsPrimitiveCentralIdempotent e) :
    e = blockIdempotent (primitiveCentralBlock e he) :=
  Classical.choose_spec (exists_blockIdempotent_eq_of_primitiveCentral e he)

noncomputable def brauerImagePrimitiveFactorBlock
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    BrauerBlock (Subgroup.centralizer (Q : Set G)) :=
  primitiveCentralBlock x.1 x.2.1

theorem brauerImagePrimitiveFactor_eq_blockIdempotent
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    x.1 = blockIdempotent (brauerImagePrimitiveFactorBlock x) :=
  primitiveCentralBlock_spec x.1 x.2.1

theorem brauerImagePrimitiveFactorBlock_injective
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    {x y : BrauerImagePrimitiveFactor Q hQ B}
    (hxy : brauerImagePrimitiveFactorBlock x =
      brauerImagePrimitiveFactorBlock y) : x = y := by
  apply Subtype.ext
  rw [brauerImagePrimitiveFactor_eq_blockIdempotent x,
    brauerImagePrimitiveFactor_eq_blockIdempotent y, hxy]

noncomputable def brauerImagePrimitiveFactorCenter
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  ⟨x.1, by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact (x.2.1.2.1 z).symm⟩

theorem modularCentralCharacter_blockIdempotentCenter
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (B : BrauerBlock G) :
    modularCentralCharacter φ (blockIdempotentCenter B) =
      if Quotient.mk' (Sum.inr φ : BlockVertex G) = B then 1 else 0 := by
  by_cases hφB : Quotient.mk' (Sum.inr φ : BlockVertex G) = B
  · rw [if_pos hφB]
    exact (modularCentralCharacter_blockIdempotent_eq_one_iff φ B).mpr hφB
  · rw [if_neg hφB]
    let value := modularCentralCharacter φ (blockIdempotentCenter B)
    have hcenterIdempotent :
        blockIdempotentCenter B * blockIdempotentCenter B =
          blockIdempotentCenter B := by
      apply Subtype.ext
      exact blockIdempotent_mul_self B
    have hvalueIdempotent : value * value = value := by
      calc
        value * value = modularCentralCharacter φ
            (blockIdempotentCenter B * blockIdempotentCenter B) := by
          rw [map_mul]
        _ = value := by rw [hcenterIdempotent]
    have hfactor : value * (value - 1) = 0 := by
      rw [mul_sub, mul_one, hvalueIdempotent, sub_self]
    rcases mul_eq_zero.mp hfactor with hzero | hone
    · exact hzero
    · exact (hφB ((modularCentralCharacter_blockIdempotent_eq_one_iff φ B).mp
        (sub_eq_zero.mp hone))).elim

theorem modularCentralCharacter_primitiveFactor
    {G : Type} [Group G] [Finite G]
    {Q : Subgroup G} {hQ : IsPGroup 2 Q} {B : BrauerBlock G}
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G)))
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    modularCentralCharacter φ (brauerImagePrimitiveFactorCenter x) =
      if Quotient.mk' (Sum.inr φ :
          BlockVertex (Subgroup.centralizer (Q : Set G))) =
          brauerImagePrimitiveFactorBlock x then 1 else 0 := by
  have hcenter : brauerImagePrimitiveFactorCenter x =
      blockIdempotentCenter (brauerImagePrimitiveFactorBlock x) := by
    apply Subtype.ext
    exact brauerImagePrimitiveFactor_eq_blockIdempotent x
  rw [hcenter]
  exact modularCentralCharacter_blockIdempotentCenter φ
    (brauerImagePrimitiveFactorBlock x)

noncomputable def brauerImageFactorOrbitSumCenter
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B) :
    ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)) :=
  ⟨brauerImageFactorOrbitSum Q hQ B x, by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact (brauerImageFactorOrbitSum_central Q hQ B x z).symm⟩

theorem modularCentralCharacter_factorOrbitSum
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (brauerImageFactorOrbitSumCenter Q hQ B x) =
      ∑ y ∈ brauerImageFactorOrbitFinset Q hQ B x,
        if Quotient.mk' (Sum.inr φ :
            BlockVertex (Subgroup.centralizer (Q : Set G))) =
            brauerImagePrimitiveFactorBlock y then 1 else 0 := by
  change modularCentralCharacter φ
      ⟨∑ y ∈ brauerImageFactorOrbitFinset Q hQ B x, y.1,
        (brauerImageFactorOrbitSumCenter Q hQ B x).2⟩ = _
  rw [show (⟨∑ y ∈ brauerImageFactorOrbitFinset Q hQ B x, y.1,
      (brauerImageFactorOrbitSumCenter Q hQ B x).2⟩ :
      ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G))) =
      ∑ y ∈ brauerImageFactorOrbitFinset Q hQ B x,
        brauerImagePrimitiveFactorCenter y by
          apply Subtype.ext
          simp [brauerImagePrimitiveFactorCenter]]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact modularCentralCharacter_primitiveFactor φ y

theorem modularCentralCharacter_factorOrbitSum_eq_one_iff
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (φ : BrauerIrrep (Subgroup.centralizer (Q : Set G))) :
    modularCentralCharacter φ
        (brauerImageFactorOrbitSumCenter Q hQ B x) = 1 ↔
      ∃ y ∈ brauerImageFactorOrbitFinset Q hQ B x,
        Quotient.mk' (Sum.inr φ :
          BlockVertex (Subgroup.centralizer (Q : Set G))) =
          brauerImagePrimitiveFactorBlock y := by
  rw [modularCentralCharacter_factorOrbitSum]
  let orbit := brauerImageFactorOrbitFinset Q hQ B x
  let label := Quotient.mk' (Sum.inr φ :
    BlockVertex (Subgroup.centralizer (Q : Set G)))
  by_cases hexists : ∃ y ∈ orbit,
      label = brauerImagePrimitiveFactorBlock y
  · obtain ⟨y, hyOrbit, hyLabel⟩ := hexists
    have hother : ∀ z ∈ orbit, z ≠ y →
        (if label = brauerImagePrimitiveFactorBlock z then
          (1 : BrauerField) else 0) = 0 := by
      intro z _ hzy
      rw [if_neg]
      intro hzLabel
      apply hzy
      apply brauerImagePrimitiveFactorBlock_injective
      exact hzLabel.symm.trans hyLabel
    have hsum : (∑ z ∈ orbit,
        if label = brauerImagePrimitiveFactorBlock z then
          (1 : BrauerField) else 0) = 1 := by
      rw [Finset.sum_eq_single y]
      · rw [if_pos hyLabel]
      · exact hother
      · exact fun hnotMem => (hnotMem hyOrbit).elim
    constructor
    · intro _
      simpa only [orbit, label] using
        (show ∃ z ∈ orbit,
          label = brauerImagePrimitiveFactorBlock z from
            ⟨y, hyOrbit, hyLabel⟩)
    · intro _
      simpa only [orbit, label] using hsum
  · have hall : ∀ y ∈ orbit,
        (if label = brauerImagePrimitiveFactorBlock y then
          (1 : BrauerField) else 0) = 0 := by
      intro y hy
      rw [if_neg]
      exact fun hlabel => hexists ⟨y, hy, hlabel⟩
    have hsum : (∑ y ∈ orbit,
        if label = brauerImagePrimitiveFactorBlock y then
          (1 : BrauerField) else 0) = 0 :=
      Finset.sum_eq_zero hall
    constructor
    · intro hone
      have hone' : (∑ y ∈ orbit,
          if label = brauerImagePrimitiveFactorBlock y then
            (1 : BrauerField) else 0) = 1 := by
        simpa only [orbit, label] using hone
      rw [hsum] at hone'
      exact (zero_ne_one hone').elim
    · intro h
      apply (hexists ?_).elim
      simpa only [orbit, label] using h

end

end Submission
