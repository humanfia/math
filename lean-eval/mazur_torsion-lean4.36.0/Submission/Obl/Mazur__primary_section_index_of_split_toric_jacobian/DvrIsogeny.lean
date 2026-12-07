import Submission.Lib.AbelianHomExtension
import Submission.Lib.GeometricDivisors
import Submission.Lib.GroupSchemePower
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Dvr
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.FlatDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory Limits GrpObj MonObj MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S : Scheme.{u}} {X Y : Over S} [GrpObj X] [GrpObj Y] (h : X ⟶ Y) [IsMonHom h]
private abbrev kerScheme := pullback h (1 : 𝟙_ (Over S) ⟶ Y)
private abbrev kerIncl : kerScheme h ⟶ X := pullback.fst _ _
omit [GrpObj X] [IsMonHom h] in
private theorem ker_zero : kerIncl h ≫ h = 1 :=
  pullback.condition.trans (comp_one _)
private theorem translated_kernel {T : Over S} (a : T ⟶ X) :
    IsPullback ((fst (kerScheme h) T ≫ kerIncl h) * (snd (kerScheme h) T ≫ a))
      (snd (kerScheme h) T) h (a ≫ h) := by
  let i := kerIncl h
  have : Mono (1 : 𝟙_ (Over S) ⟶ Y) := SemiCartesianMonoidalCategory.isTerminalTensorUnit.mono_from _
  have hi : Mono i := inferInstanceAs (Mono (pullback.fst h (1 : 𝟙_ (Over S) ⟶ Y)))
  apply IsPullback.mk'
  · rw [mul_comp, Category.assoc, ker_zero, comp_one, _root_.one_mul, Category.assoc]
  · intro U f g hp hs
    apply CartesianMonoidalCategory.hom_ext _ _ _ hs
    apply (cancel_mono i).mp
    simpa only [comp_mul, ← Category.assoc, hs, mul_left_inj] using hp
  · intro U b c hc
    let d := b / (c ≫ a)
    have hd : d ≫ h = toUnit U ≫ (1 : 𝟙_ (Over S) ⟶ Y) := by
      rw [div_comp, Category.assoc, hc, div_self', comp_one]
    let z := pullback.lift d (toUnit U) hd
    refine ⟨lift z c, ?_, lift_snd ..⟩
    simp only [comp_mul, ← Category.assoc, lift_fst, lift_snd]
    rw [show z ≫ kerIncl h = d from pullback.lift_fst .., div_mul_cancel]
private theorem flat_descends_fpqc : MorphismProperty.DescendsAlong @Flat
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.descendsAlong_flat (Q := RingHom.Flat) <|
    .mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ H H' ↦ by
      have := RingHom.faithfullyFlat_algebraMap_iff.mp H
      have := RingHom.flat_algebraMap_iff.mp H'
      exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_tensorProduct R T S)
set_option backward.isDefEq.respectTransparency false in
private theorem flat_kernel_of_flat_test {T : Over S} (a : T ⟶ X) [Flat T.hom]
    [Surjective T.hom] [QuasiCompact T.hom] (hf : Flat (pullback.snd h.left (a ≫ h).left)) :
    Flat (kerScheme h).hom := by
  let sq := (translated_kernel h a).map (Over.forget S)
  let := flat_descends_fpqc.{u}
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (g := T.hom) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  change Flat ((Over.forget S).map (snd (kerScheme h) T))
  rw [← sq.isoPullback_hom_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso (C := Scheme) @Flat sq.isoPullback.hom _).mpr hf
section
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (A B : AbelianScheme (Spec (.of R)))
set_option backward.isDefEq.respectTransparency false in
/-- A finite surjective homomorphism between abelian schemes over a DVR is flat.
At a valuative stalk of the target its finite cover is torsion-free. Translation
transports this flatness to the kernel, and then to the self pullback. -/
theorem flat_finite_isogeny (f : A.group.X ⟶ B.group.X) [IsMonHom f]
    [AlgebraicGeometry.IsFinite f.left] [Surjective f.left] : Flat f.left := by
  have := A.smooth
  have := B.smooth
  have := A.proper
  have := B.proper
  have := A.connected
  have := B.connected
  have := integral_smooth_connected_group R A.group.X
  have := integral_smooth_connected_group R B.group.X
  let s := IsLocalRing.closedPoint R
  let o : Over.mk (𝟙 (Spec (.of R))) ⟶ B.group.X := 1
  have : Nonempty (B.group.X.hom.fiber s) := ⟨(B.group.X.hom.fiberHomeo s).symm
    ⟨o.left s, congrArg (fun g : Spec (.of R) ⟶ Spec (.of R) ↦ g s) o.w⟩⟩
  obtain ⟨v, hv⟩ := (dense_valuation_stalks_in_closed_fiber R B.group.X.hom).nonempty
  obtain ⟨x, hx⟩ := f.left.surjective (B.group.X.hom.fiberι s v)
  have : ValuationRing (B.group.X.left.presheaf.stalk (f.left x)) := hx ▸ hv
  obtain ⟨_, hfl⟩ := finite_flat_over_stalk f.left (f.left x) ⊤ (by trivial)
  let j := A.group.X.left.fromSpecStalk x
  let T := Over.mk (j ≫ A.group.X.hom)
  let a : T ⟶ A.group.X := Over.homMk j
  have : Flat j := flat_fromSpecStalk x
  have : Flat T.hom := Flat.comp j A.group.X.hom
  have hcl : T.hom (IsLocalRing.closedPoint (A.group.X.left.presheaf.stalk x)) = s := by
    change A.group.X.hom (A.group.X.left.fromSpecStalk x _) = _
    rw [Scheme.fromSpecStalk_closedPoint]
    have E := congrArg (fun k : A.group.X.left ⟶ Spec (.of R) ↦ k x) f.w.symm
    change A.group.X.hom x = B.group.X.hom (f.left x) at E
    rw [E, hx]
    exact (B.group.X.hom.fiberHomeo s v).prop
  have : Surjective T.hom := ⟨fun z ↦ by
    have hz : z ⤳ T.hom (IsLocalRing.closedPoint (A.group.X.left.presheaf.stalk x)) := by
      rw [hcl]
      exact IsLocalRing.specializes_closedPoint z
    obtain ⟨w, _, hw⟩ := Flat.generalizingMap T.hom hz
    exact ⟨w, hw⟩⟩
  have : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (_ : Spec _ ⟶ Spec _))
  have hk := flat_kernel_of_flat_test f a (by
    change Flat (pullback.snd f.left (A.group.X.left.fromSpecStalk x ≫ f.left))
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← pullbackLeftPullbackSndIso_inv_snd_snd,
      MorphismProperty.cancel_left_of_respectsIso (P := @Flat)]
    exact MorphismProperty.pullback_snd (P := @Flat) _ _ hfl)
  have sq := (translated_kernel f (𝟙 A.group.X)).map (Over.forget _)
  simp only [Category.id_comp] at sq
  change IsPullback _ (pullback.snd (kerScheme f).hom A.group.X.hom) f.left f.left at sq
  have : Flat (pullback.snd f.left f.left) := by
    rw [← sq.isoPullback_inv_snd]
    have : Flat ((Over.forget _).map (snd (kerScheme f) A.group.X)) :=
      inferInstanceAs (Flat (pullback.snd (kerScheme f).hom A.group.X.hom))
    infer_instance
  exact Mazur__identity_tangent_surjective_of_flat_five_torsion.flat_of_flat_self_pullback f.left
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
include K in
set_option backward.isDefEq.respectTransparency false in
/-- Positive multiplication on an abelian scheme over a characteristic-zero
DVR is finite faithfully flat, including when the residue characteristic divides n. -/
theorem power_finite_flat_dvr (n : ℕ) (hn : 0 < n) :
    AlgebraicGeometry.IsFinite (multiplication A n).left ∧ Flat (multiplication A n).left ∧
      Surjective (multiplication A n).left := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := Over.pullback i
  let G := Submission.Lib.GeometricDivisors.baseChange i A
  let f := multiplication A n
  have := A.smooth
  have := A.proper
  have := A.connected
  have := G.smooth
  have := G.proper
  have := G.connected
  have := integral_smooth_connected_group K G.group.X
  have := generic_point_schematically_dense R K
  have hf : IsProper (f.left ≫ A.group.X.hom) := f.w.symm ▸ A.proper
  have := IsProper.of_comp f.left A.group.X.hom
  have he : F.map f = (𝟙 G.group.X : G.group.X ⟶ G.group.X)^n :=
    (F.homMonoidHom.map_pow (𝟙 A.group.X : A.group.X ⟶ A.group.X) n).trans (congrArg (·^n) (F.map_id _))
  have hs : Surjective (F.map f).left := he ▸
    Submission.Lib.GroupSchemePower.surjective_power_of_irreducible G.group.X n (Nat.cast_ne_zero.mpr hn.ne')
  have : Surjective f.left := surjective_of_dense_base_change i f
  obtain ⟨h₀, _⟩ := finite_flat_torsion_of_surjective R A n
  let T := (Submission.Lib.AbelianSchemeTorsion.subgroup n A).X
  have sq := (translated_fiber A n (𝟙 A.group.X)).map (Over.forget _)
  simp only [Category.id_comp] at sq
  change IsPullback _ (pullback.snd T.hom A.group.X.hom) f.left f.left at sq
  have : AlgebraicGeometry.IsFinite (pullback.snd f.left f.left) := by
    rw [← sq.isoPullback_inv_snd]
    have : AlgebraicGeometry.IsFinite ((Over.forget _).map (snd T A.group.X)) :=
      inferInstanceAs (AlgebraicGeometry.IsFinite (pullback.snd T.hom A.group.X.hom))
    infer_instance
  have hfin := finite_of_surjective_base_change f.left f.left
  have : IsMonHom f := by
    have := A.commutative
    let v := (𝟙 A.group : A.group ⟶ A.group)^n
    have ev : v.hom.hom = f := by simp [v, f, multiplication]
    exact ev ▸ v.hom.isMonHom_hom
  exact ⟨hfin, flat_finite_isogeny R A A f, inferInstance⟩
end
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
