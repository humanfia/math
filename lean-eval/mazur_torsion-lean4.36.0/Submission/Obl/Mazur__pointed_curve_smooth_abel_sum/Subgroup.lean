import Submission.Lib.AbelianRigidity
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.GenericFiber
import Mathlib.AlgebraicGeometry.Group.Smooth
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open TopologicalSpace AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}
/-- A morphism from a reduced scheme factors through a closed immersion as
soon as its set-theoretic image is contained there. -/
theorem lift_of_range {D H G : Over S} (j : H ⟶ G) [IsClosedImmersion j.left] (f : D ⟶ G)
    [IsReduced D.left] (h : Set.range f.left ⊆ Set.range j.left) : ∃ g : D ⟶ H, g ≫ j = f := by
  let p := pullback.fst f.left j.left
  have : Surjective p := by
    constructor
    rwa [← Set.range_eq_univ, Scheme.Pullback.range_fst, Set.preimage_eq_univ_iff]
  have := isIso_of_isClosedImmersion_of_surjective p
  let g := inv p ≫ pullback.snd f.left j.left
  have hg : g ≫ j.left = f.left := by
    simp [g, ← pullback.condition, p]
  exact ⟨Over.homMk g (by rw [← j.w, ← Category.assoc, hg, f.w]), Over.OverMorphism.ext hg⟩
variable {G H : Over S} [GrpObj G]
noncomputable def shearIso (G : Over S) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := lift (fst _ _ * snd _ _) (snd _ _)
  inv := lift (fst _ _ / snd _ _) (snd _ _)
  hom_inv_id := by ext1 <;> simp [GrpObj.comp_div]
  inv_hom_id := by ext1 <;> simp [comp_mul]
/-- If a closed subvariety is stable under the shear (x,y) ↦ (xy,y),
its square is also stable under the inverse shear by Noetherianity. -/
private theorem lift_inverse [NoetherianSpace (G ⊗ G).left] [IsReduced H.left]
    (j : H ⟶ G) [IsClosedImmersion j.left]
    (e : 𝟙_ _ ⟶ H) (he : e ≫ j = η[G]) (m : H ⊗ H ⟶ H)
    (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[G]) : ∃ v : H ⟶ H, v ≫ j = j⁻¹ := by
  let a := j ⊗ₘ j
  let t := shearIso G
  let s := lift m (snd H H)
  have hst : s ≫ a = a ≫ t.hom := by
    ext1 <;> simp [s, a, t, shearIso, hm, mul_eq_mul, comp_mul]
  have ha : IsClosedImmersion a.left := by
    rw [show a = j ⊗ₘ j from rfl, Over.tensorHom_left]
    exact MorphismProperty.pullbackMap ‹IsClosedImmersion j.left› ‹IsClosedImmersion j.left›
      j.w.symm j.w.symm
  let Z := Set.range a.left
  have hZ : Z ⊆ t.inv.left '' Z := by
    rintro _ ⟨x, rfl⟩
    refine ⟨a.left (s.left x), ⟨_, rfl⟩, ?_⟩
    change ((s ≫ a) ≫ t.inv).left x = a.left x
    rw [hst, Category.assoc, t.hom_inv_id, Category.comp_id]
  have hZ' := Submission.Obl.Mazur__abelian_five_torsion_finite_flat.image_eq_of_closed_subset_image
    t.inv.left.continuous a.left.isClosedMap.isClosed_range hZ
  let k := lift (toUnit H ≫ e) (𝟙 H)
  have hfirst : k ≫ a ≫ t.inv ≫ fst G G = j⁻¹ := by
    simp [k, a, t, shearIso, GrpObj.comp_div, he, one_eq_one]
  apply lift_of_range j
  rintro _ ⟨x, rfl⟩
  have hy : t.inv.left (a.left (k.left x)) ∈ Z := hZ'.le ⟨_, ⟨_, rfl⟩, rfl⟩
  obtain ⟨w, hw⟩ := hy
  refine ⟨(fst H H).left w, ?_⟩
  rw [← hfirst]
  change (fst H H ≫ j).left w = (fst G G).left (t.inv.left (a.left (k.left x)))
  rw [← hw, ← Scheme.Hom.comp_apply, ← Over.comp_left]
  simp [a]
/-- The multiplication, unit and inverse identities descend along a monomorphism. -/
private theorem subgroupStructure (j : H ⟶ G) [Mono j] [IsCommMonObj G]
    (e : 𝟙_ _ ⟶ H) (he : e ≫ j = η[G]) (m : H ⊗ H ⟶ H)
    (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[G]) (v : H ⟶ H) (hv : v ≫ j = j⁻¹) :
    ∃ _ : GrpObj H, IsCommMonObj H ∧ IsMonHom j := by
  have hh {T : Over S} (x y : T ⟶ H) :
      lift x y ≫ m ≫ j = (x ≫ j) * (y ≫ j) := by simp [hm, mul_eq_mul, comp_mul]
  let grp : GrpObj H := {
    one := e
    mul := m
    inv := v
    one_mul := by
      apply (cancel_mono j).mp
      simp [hm, mul_eq_mul, comp_mul, Category.assoc, he, one_eq_one, leftUnitor_hom]
    mul_one := by
      apply (cancel_mono j).mp
      simp [hm, mul_eq_mul, comp_mul, Category.assoc, he, one_eq_one, rightUnitor_hom]
    mul_assoc := by
      apply (cancel_mono j).mp
      simp [hm, mul_eq_mul, comp_mul, Category.assoc, _root_.mul_assoc]
    left_inv := by
      apply (cancel_mono j).mp
      simp [Category.assoc, hh, hv, he, one_eq_one]
    right_inv := by
      apply (cancel_mono j).mp
      simp [Category.assoc, hh, hv, he, one_eq_one] }
  let := grp
  refine ⟨grp, ⟨?_⟩, ⟨he, hm⟩⟩
  apply (cancel_mono j).mp
  change ((β_ H H).hom ≫ m) ≫ j = m ≫ j
  simp [hm, mul_eq_mul, comp_mul, mul_comm]
variable {K : Type u} [Field K] {A : AbelianScheme (Spec (.of K))} {Y : Over (Spec (.of K))}
/-- A geometrically integral closed subsemigroup of an abelian variety which
contains the identity inherits an abelian variety structure. -/
theorem abelianSubvariety (j : Y ⟶ A.group.X) [IsClosedImmersion j.left]
    [GeometricallyIntegral Y.hom] (e : 𝟙_ _ ⟶ Y) (he : e ≫ j = η[A.group.X])
    (m : Y ⊗ Y ⟶ Y) (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[A.group.X]) :
    ∃ (B : AbelianScheme (Spec (.of K))) (i : B.group.X ≅ Y),
      IsMonHom (i.hom ≫ j) ∧ e ≫ i.inv = η[B.group.X] := by
  have := A.proper
  have := A.commutative
  have : IsProper (A.group.X ⊗ A.group.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (A.group.X ⊗ A.group.X).hom
  have : CompactSpace (A.group.X ⊗ A.group.X).left := HasAffineProperty.iff_of_isAffine.mp
    (inferInstance : QuasiCompact (A.group.X ⊗ A.group.X).hom)
  have : IsNoetherian (A.group.X ⊗ A.group.X).left := ⟨⟩
  have := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  obtain ⟨v, hv⟩ := lift_inverse j e he m hm
  have : Mono j := Over.mono_of_mono_left _
  obtain ⟨grp, comm, mon⟩ := subgroupStructure j e he m hm v hv
  let _ : GrpObj (Over.mk Y.hom) := grp
  have : IsProper Y.hom := by rw [← j.w]; infer_instance
  let B : AbelianScheme (Spec (.of K)) := {
    group := ⟨Y⟩
    smooth := smooth_of_grpObj Y.hom
    proper := ‹IsProper Y.hom›
    connected := ⟨fun _ _ _ _ _ _ h => by
      have := GeometricallyIntegral.geometrically_isIntegral (f := Y.hom) _ _ _ h
      infer_instance⟩
    commutative := comm }
  refine ⟨B, Iso.refl _, ?_, ?_⟩
  · change IsMonHom (𝟙 Y ≫ j)
    rwa [Category.id_comp]
  · change e ≫ 𝟙 Y = η[Y]
    rw [Category.comp_id]
    exact (cancel_mono j).mp (he.trans (IsMonHom.one_hom j).symm)
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
