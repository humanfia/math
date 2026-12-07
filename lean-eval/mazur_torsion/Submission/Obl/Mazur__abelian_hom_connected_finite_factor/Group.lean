import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Submission.Lib.PointedAlbanese
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
universe u
set_option backward.isDefEq.respectTransparency false
/-- A proper surjection whose direct image of the structure sheaf is the structure sheaf. -/
structure SteinMap {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  proper : IsProper f
  surj : Surjective f
  sections : IsoOnSections f
variable {X Y Z P : Scheme.{u}}
theorem steinMap_toNormalization (f : X ⟶ Y) [IsProper f] : SteinMap f.toNormalization where
  proper := by
    have : IsProper (f.toNormalization ≫ f.fromNormalization) := by simpa
    exact IsProper.of_comp _ f.fromNormalization
  surj := inferInstance
  sections := isoOnSections_toNormalization _
theorem SteinMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SteinMap f) (hg : SteinMap g) :
    SteinMap (f ≫ g) := by
  obtain ⟨_, _, h⟩ := hf
  obtain ⟨_, _, h'⟩ := hg
  exact ⟨inferInstance, inferInstance, h.comp h'⟩
theorem SteinMap.baseChange {f : X ⟶ Z} {g : Y ⟶ Z} {a : P ⟶ X} {b : P ⟶ Y}
    (hp : IsPullback a b f g) [Flat g] (hf : SteinMap f) : SteinMap b := by
  obtain ⟨h, h', hs⟩ := hf
  exact ⟨MorphismProperty.of_isPullback hp h, MorphismProperty.of_isPullback hp h',
    hs.of_isPullback hp⟩
variable {S : Scheme.{u}} {A B D E : Over S}
theorem SteinMap.tensor [Subsingleton S] [IsIntegral S] {f : A ⟶ B} {g : D ⟶ E}
    (hf : SteinMap f.left) (hg : SteinMap g.left) : SteinMap (f ⊗ₘ g).left := by
  have h₁ : IsPullback (pullback.fst A.hom D.hom) (f ▷ D).left f.left
      (pullback.fst B.hom D.hom) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback B.hom D.hom)
    · simpa using IsPullback.of_hasPullback A.hom D.hom
    · simp
  have h₂ : IsPullback (pullback.snd B.hom D.hom) (B ◁ g).left g.left
      (pullback.snd B.hom E.hom) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback B.hom E.hom).flip
    · simpa using (IsPullback.of_hasPullback B.hom D.hom).flip
    · simp
  rw [tensorHom_def, Over.comp_left]
  exact (hf.baseChange h₁).comp (hg.baseChange h₂)
theorem SteinMap.epi_over {f : A ⟶ B} (hf : SteinMap f.left) : Epi f := by
  have := hf.surj
  have := hf.sections.epi
  exact Over.epi_of_epi_left f
theorem SteinMap.lift_over {q : A ⟶ D} (hq : SteinMap q.left) (a : A ⟶ E)
    (b : D ⟶ B) (m : E ⟶ B) [IsIntegralHom m.left] (w : a ≫ m = q ≫ b) :
    ∃ s : D ⟶ E, q ≫ s = a ∧ s ≫ m = b := by
  have := hq.proper
  obtain ⟨s, hs, hs'⟩ := hq.sections.lift a.left b.left m.left congr(($w).left)
  have hw : s ≫ E.hom = D.hom := by rw [← Over.w m, ← Category.assoc, hs', Over.w]
  exact ⟨Over.homMk s hw, Over.OverMorphism.ext hs, Over.OverMorphism.ext hs'⟩
/-- The group operations descend through a Stein factorization of a group homomorphism. -/
theorem exists_grpObj_of_steinMap [Subsingleton S] [IsIntegral S]
    [GrpObj A] [GrpObj B] [IsCommMonObj A] (q : A ⟶ D) (m : D ⟶ B)
    (hq : SteinMap q.left) [IsIntegralHom m.left] [IsMonHom (q ≫ m)] :
    ∃ _ : GrpObj D, IsCommMonObj D ∧ IsMonHom q ∧ IsMonHom m := by
  have h₂ := hq.tensor hq
  have := hq.epi_over
  have := h₂.epi_over
  have := (h₂.tensor hq).epi_over
  have hu : SteinMap (Over.Hom.left (𝟙 (𝟙_ (Over S)))) :=
    ⟨inferInstance, inferInstance, fun _ ↦ inferInstance⟩
  have el : Epi (𝟙_ _ ◁ q) := by simpa using (hu.tensor hq).epi_over
  have er : Epi (q ▷ 𝟙_ _) := by simpa using (hq.tensor hu).epi_over
  obtain ⟨op, hop, hopm⟩ := h₂.lift_over (μ[A] ≫ q) ((m ⊗ₘ m) ≫ μ[B]) m (by
    simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc] using IsMonHom.mul_hom (q ≫ m))
  obtain ⟨iv, hiv, -⟩ := hq.lift_over (ι[A] ≫ q) (m ≫ ι[B]) m (by
    simpa only [Category.assoc] using GrpObj.inv_hom (q ≫ m))
  have hmul (T : Over S) (a b : T ⟶ A) :
      lift (a ≫ q) (b ≫ q) ≫ op = lift a b ≫ μ[A] ≫ q := by
    rw [← lift_map_assoc, hop]
  let grp : GrpObj D := {
    one := η[A] ≫ q
    mul := op
    inv := iv
    one_mul := by
      apply (cancel_epi (𝟙_ _ ◁ q)).mp
      rw [← id_tensorHom, tensorHom_comp_whiskerRight_assoc, Category.id_comp,
        ← whiskerRight_comp_tensorHom_assoc, hop, MonObj.one_mul_assoc, id_tensorHom,
        leftUnitor_naturality]
    mul_one := by
      apply (cancel_epi (q ▷ 𝟙_ _)).mp
      rw [← tensorHom_id, tensorHom_comp_whiskerLeft_assoc, Category.id_comp,
        ← whiskerLeft_comp_tensorHom_assoc, hop, MonObj.mul_one_assoc, tensorHom_id,
        rightUnitor_naturality]
    mul_assoc := by
      apply (cancel_epi ((q ⊗ₘ q) ⊗ₘ q)).mp
      rw [tensorHom_comp_whiskerRight_assoc, hop, ← whiskerRight_comp_tensorHom_assoc, hop,
        MonObj.mul_assoc_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
        hop, ← whiskerLeft_comp_tensorHom_assoc, hop]
    left_inv := by
      apply (cancel_epi q).mp
      rw [comp_lift_assoc, hiv, Category.comp_id]
      simpa using hmul A ι[A] (𝟙 A)
    right_inv := by
      apply (cancel_epi q).mp
      rw [comp_lift_assoc, hiv, Category.comp_id]
      simpa using hmul A (𝟙 A) ι[A] }
  let := grp
  refine ⟨grp, ⟨?_⟩, ⟨rfl, hop.symm⟩, ⟨?_, hopm⟩⟩
  · change (β_ D D).hom ≫ op = op
    apply (cancel_epi (q ⊗ₘ q)).mp
    rw [BraidedCategory.braiding_naturality_assoc, hop, IsCommMonObj.mul_comm_assoc]
  · change (η[A] ≫ q) ≫ m = η[B]
    rw [Category.assoc, IsMonHom.one_hom]
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
