import Submission.Lib.AbelianTorsionPoints
namespace Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory MonoidalCategory MonObj
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.PointedAlbanese
open Submission.Lib.AbelianTorsionPoints
universe u
variable {S : Scheme.{u}}
noncomputable abbrev multiplication (A : AbelianScheme S) (n : ℕ) : A.group.X ⟶ A.group.X :=
  (𝟙 A.group.X) ^ n
/-- Translation by a test point identifies the fiber above its multiple with
the torsion scheme over the test scheme. -/
theorem translated_fiber (A : AbelianScheme S) (n : ℕ) {T : Over S} (a : T ⟶ A.group.X) :
    let K := (subgroup n A).X
    IsPullback ((fst K T ≫ torsionInclusion A n) * (snd K T ≫ a))
      (snd K T) (multiplication A n) (a ≫ multiplication A n) := by
  let := A.commutative
  let K := (subgroup n A).X
  let i := torsionInclusion A n
  have hi := mono_torsionInclusion A n
  apply IsPullback.mk'
  · simp only [multiplication, comp_pow, Category.comp_id, mul_pow]
    rw [← comp_pow (torsionInclusion A n) n (fst K T), torsionInclusion_pow, comp_one, _root_.one_mul]
  · intro U g h e₁ e₂
    apply CartesianMonoidalCategory.hom_ext _ _ _ e₂
    apply (cancel_mono i).mp
    simpa only [comp_mul, ← Category.assoc, e₂, mul_left_inj] using e₁
  · intro U b c h
    have hpow : b ^ n = (c ≫ a) ^ n := by
      simpa only [multiplication, comp_pow, Category.comp_id] using h
    let d := b / (c ≫ a)
    have hd : d ^ n = 1 := by simp [d, div_pow, hpow]
    let t := (torsionPointsEquiv A n U).symm ⟨d, hd⟩
    have ht : t ≫ i = d :=
      congrArg Subtype.val ((torsionPointsEquiv A n U).apply_symm_apply ⟨d, hd⟩)
    refine ⟨lift t c, ?_, by simp⟩
    simp [comp_mul, ← Category.assoc, i, d] at ht ⊢
    rw [ht, div_mul_cancel]
/-- For proper morphisms, finiteness descends under any surjective base
change, by the criterion of finite point fibers. -/
theorem finite_of_surjective_base_change {X Y T : Scheme.{u}} (f : X ⟶ Y) (q : T ⟶ Y)
    [IsProper f] [Surjective q] [IsFinite (pullback.snd f q)] : IsFinite f := by
  refine @IsFinite.of_isProper_of_locallyQuasiFinite _ _ f _ ?_
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  obtain ⟨t, rfl⟩ := q.surjective y
  have he := Scheme.image_preimage_eq_of_isPullback (IsPullback.of_hasPullback f q).flip {t}
  rw [Set.image_singleton] at he
  rw [← he]
  exact ((pullback.snd f q).finite_preimage_singleton t).image _
private theorem flat_descends : MorphismProperty.DescendsAlong @Flat
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) := by
  apply HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat)
  refine .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact Module.Flat.of_flat_tensorProduct R T S
set_option backward.isDefEq.respectTransparency false in
/-- One finite flat fiber over a multiple of a point on an fpqc cover
suffices to prove that the torsion is finite flat. -/
theorem finite_flat_torsion_of_test_point (A : AbelianScheme S) (n : ℕ)
    {T : Over S} [Flat T.hom] [Surjective T.hom] [QuasiCompact T.hom] (a : T ⟶ A.group.X)
    (hf : IsFinite (pullback.snd (multiplication A n).left (a ≫ multiplication A n).left))
    (hl : Flat (pullback.snd (multiplication A n).left (a ≫ multiplication A n).left)) :
    IsFinite (subgroup n A).X.hom ∧ Flat (subgroup n A).X.hom := by
  have sq := (translated_fiber A n a).map (Over.forget S)
  let k := (subgroup n A).X.hom
  have h₁ : IsFinite (pullback.snd k T.hom) := by
    change IsFinite ((Over.forget S).map (snd _ _))
    rw [← sq.isoPullback_hom_snd]
    exact (MorphismProperty.cancel_left_of_respectsIso (C := Scheme) @IsFinite sq.isoPullback.hom _).mpr hf
  have h₂ : Flat (pullback.snd k T.hom) := by
    change Flat ((Over.forget S).map (snd _ _))
    rw [← sq.isoPullback_hom_snd]
    exact (MorphismProperty.cancel_left_of_respectsIso (C := Scheme) @Flat sq.isoPullback.hom _).mpr hl
  have := A.proper
  have hc : IsProper ((multiplication A n).left ≫ A.group.X.hom) := by
    rw [Over.w]
    exact A.proper
  have hm := IsProper.of_comp (multiplication A n).left A.group.X.hom
  have : IsProper k := MorphismProperty.of_isPullback (P := @IsProper)
    ((isPullback_torsionInclusion A n).map (Over.forget S)) hm
  let := flat_descends.{u}
  exact ⟨finite_of_surjective_base_change k T.hom,
    MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h₂⟩
end Submission.Obl.Mazur__abelian_five_torsion_finite_flat
