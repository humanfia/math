import Submission.BrauerPairUniqueness

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def brauerFieldFrobeniusEquiv : BrauerField ≃+* BrauerField :=
  RingEquiv.ofBijective (frobenius BrauerField 2)
    (by
      change Function.Bijective (fun x : BrauerField ↦ x ^ 2)
      exact PerfectRing.bijective_frobenius)

@[simp]
theorem brauerFieldFrobeniusEquiv_apply (x : BrauerField) :
    brauerFieldFrobeniusEquiv x = x ^ 2 := by
  rfl

noncomputable def brauerGroupAlgebraFrobeniusEquiv
    (G : Type) [Group G] :
    MonoidAlgebra BrauerField G ≃+* MonoidAlgebra BrauerField G :=
  MonoidAlgebra.mapRingEquiv G brauerFieldFrobeniusEquiv

theorem isPrimitiveCentralIdempotent_map_brauerGroupAlgebraFrobenius
    {G : Type} [Group G]
    {e : MonoidAlgebra BrauerField G}
    (he : IsPrimitiveCentralIdempotent e) :
    IsPrimitiveCentralIdempotent (brauerGroupAlgebraFrobeniusEquiv G e) := by
  let equiv := brauerGroupAlgebraFrobeniusEquiv G
  change IsPrimitiveCentralIdempotent (equiv e)
  refine ⟨he.1.map equiv, ?_, ?_, ?_⟩
  · intro z
    have hcomm := congrArg equiv (he.2.1 (equiv.symm z))
    simpa only [map_mul, RingEquiv.apply_symm_apply] using hcomm
  · intro hzero
    apply he.2.2.1
    exact equiv.injective (hzero.trans (map_zero equiv).symm)
  · intro f hfIdempotent hfCentral hfe
    have hfIdempotent' : IsIdempotentElem (equiv.symm f) :=
      hfIdempotent.map equiv.symm
    have hfCentral' : ∀ z, equiv.symm f * z = z * equiv.symm f := by
      intro z
      have hcomm := congrArg equiv.symm (hfCentral (equiv z))
      simpa only [map_mul, RingEquiv.symm_apply_apply] using hcomm
    have hfe' : equiv.symm f * e = equiv.symm f := by
      have hsub := congrArg equiv.symm hfe
      simpa only [map_mul, RingEquiv.symm_apply_apply] using hsub
    rcases he.2.2.2 (equiv.symm f) hfIdempotent' hfCentral' hfe' with
      hzero | heq
    · left
      simpa only [RingEquiv.apply_symm_apply, map_zero] using congrArg equiv hzero
    · right
      simpa only [RingEquiv.apply_symm_apply] using congrArg equiv heq

theorem modularGroupAlgebraAugmentation_frobenius
    {G : Type} [Group G]
    (x : MonoidAlgebra BrauerField G) :
    modularGroupAlgebraAugmentation (brauerGroupAlgebraFrobeniusEquiv G x) =
      brauerFieldFrobeniusEquiv (modularGroupAlgebraAugmentation x) := by
  let left : MonoidAlgebra BrauerField G →+* BrauerField :=
    modularGroupAlgebraAugmentation.toRingHom.comp
      (brauerGroupAlgebraFrobeniusEquiv G).toRingHom
  let right : MonoidAlgebra BrauerField G →+* BrauerField :=
    brauerFieldFrobeniusEquiv.toRingHom.comp
      modularGroupAlgebraAugmentation.toRingHom
  have hhom : left = right := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [left, right, brauerGroupAlgebraFrobeniusEquiv,
        modularGroupAlgebraAugmentation]
    · intro g
      simp [left, right, brauerGroupAlgebraFrobeniusEquiv,
        modularGroupAlgebraAugmentation]
  exact DFunLike.congr_fun hhom x

theorem principalBlockIdempotent_frobenius
    (G : Type) [Group G] [Finite G] :
    brauerGroupAlgebraFrobeniusEquiv G
        (blockIdempotent (principalBlock G)) =
      blockIdempotent (principalBlock G) := by
  let e := blockIdempotent (principalBlock G)
  let ef := brauerGroupAlgebraFrobeniusEquiv G e
  have hefPrimitive : IsPrimitiveCentralIdempotent ef :=
    isPrimitiveCentralIdempotent_map_brauerGroupAlgebraFrobenius
      (blockIdempotent_primitive (principalBlock G))
  have hefAugmentation : modularGroupAlgebraAugmentation ef = 1 := by
    dsimp only [ef, e]
    rw [modularGroupAlgebraAugmentation_frobenius,
      principalBlock_augmentation_eq_one, map_one]
  have hproduct : e * ef ≠ 0 := by
    intro hzero
    have hmapped := congrArg modularGroupAlgebraAugmentation hzero
    rw [map_mul, principalBlock_augmentation_eq_one,
      hefAugmentation, one_mul, map_zero] at hmapped
    exact one_ne_zero hmapped
  exact (primitiveCentralIdempotent_eq_of_mul_ne_zero
    (blockIdempotent_primitive (principalBlock G)) hefPrimitive hproduct).symm

theorem principalBlockIdempotent_coeff_sq
    (G : Type) [Group G] [Finite G] (g : G) :
    (blockIdempotent (principalBlock G)).coeff g ^ 2 =
      (blockIdempotent (principalBlock G)).coeff g := by
  have hcoeff := congrArg
    (fun z : MonoidAlgebra BrauerField G ↦ z.coeff g)
    (principalBlockIdempotent_frobenius G)
  simpa only [brauerGroupAlgebraFrobeniusEquiv,
    MonoidAlgebra.coeff_mapRingEquiv,
    brauerFieldFrobeniusEquiv_apply] using hcoeff

theorem exists_zmodTwo_principalBlockIdempotent_coeff
    (G : Type) [Group G] [Finite G] (g : G) :
    ∃ r : ZMod 2,
      algebraMap (ZMod 2) BrauerField r =
        (blockIdempotent (principalBlock G)).coeff g := by
  let a := (blockIdempotent (principalBlock G)).coeff g
  have ha : a * (a - 1) = 0 := by
    rw [mul_sub, mul_one]
    exact sub_eq_zero.mpr (by
      simpa only [pow_two] using principalBlockIdempotent_coeff_sq G g)
  rcases eq_zero_or_eq_zero_of_mul_eq_zero ha with haZero | haOne
  · exact ⟨0, by simpa only [map_zero] using haZero.symm⟩
  · have : a = 1 := sub_eq_zero.mp haOne
    exact ⟨1, by simpa only [map_one] using this.symm⟩

noncomputable def zmodTwoPrincipalBlockIdempotent
    (G : Type) [Group G] [Finite G] : MonoidAlgebra (ZMod 2) G := by
  classical
  exact MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun g ↦
      Classical.choose (exists_zmodTwo_principalBlockIdempotent_coeff G g))

@[simp]
theorem zmodTwoPrincipalBlockIdempotent_coeff
    (G : Type) [Group G] [Finite G] (g : G) :
    (zmodTwoPrincipalBlockIdempotent G).coeff g =
      Classical.choose (exists_zmodTwo_principalBlockIdempotent_coeff G g) := by
  rw [zmodTwoPrincipalBlockIdempotent]
  change (Finsupp.equivFunOnFinite.symm (fun h : G ↦
      Classical.choose
        (exists_zmodTwo_principalBlockIdempotent_coeff G h))) g = _
  exact congrFun
    (Finsupp.equivFunOnFinite.apply_symm_apply fun h : G ↦
      Classical.choose (exists_zmodTwo_principalBlockIdempotent_coeff G h)) g

theorem zmodTwoPrincipalBlockIdempotent_scalarExtension
    (G : Type) [Group G] [Finite G] :
    MonoidAlgebra.mapRingHom G (algebraMap (ZMod 2) BrauerField)
        (zmodTwoPrincipalBlockIdempotent G) =
      blockIdempotent (principalBlock G) := by
  ext g
  rw [MonoidAlgebra.coeff_mapRingHom,
    zmodTwoPrincipalBlockIdempotent_coeff]
  exact Classical.choose_spec
    (exists_zmodTwo_principalBlockIdempotent_coeff G g)

end

end Submission
