import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SplitTorus
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ConnectedSmoothImage
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusCharacters
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} {L : Type u} [AddCommGroup L]
/-- A presentation of the full identity component by a split torus. -/
structure TorusComponent (G : Grp (Over (Spec (.of k)))) (L : Type u) [AddCommGroup L] where
  inclusion : SplitTorus.scheme k L ⟶ G
  immersion : IsOpenImmersion inclusion.hom.hom.left
  range_eq : Set.range inclusion.hom.hom.left =
    connectedComponent (geomCenter (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X))
namespace TorusComponent
variable (T : TorusComponent G L)
attribute [local instance] TorusComponent.immersion
private theorem factor_monoid {C : Type*} [Category* C] [MonoidalCategory C]
    {U V W : C} [MonObj U] [MonObj V] [MonObj W]
    (f : U ⟶ V) (j : V ⟶ W) [Mono j] [IsMonHom j] [IsMonHom (f ≫ j)] : IsMonHom f where
  one_hom := (cancel_mono j).mp (by rw [Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom])
  mul_hom := (cancel_mono j).mp (by
    rw [Category.assoc, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      tensorHom_comp_tensorHom])
/-- Every group endomorphism preserves the torus on the level of schemes. -/
theorem exists_restriction (f : G ⟶ G) :
    ∃ a : SplitTorus.scheme k L ⟶ SplitTorus.scheme k L, a ≫ T.inclusion = T.inclusion ≫ f := by
  let j := T.inclusion.hom.hom
  let h := j ≫ f.hom.hom
  have hj (x) : j.left x ∈ connectedComponent (geomCenter (1 : 𝟙_ _ ⟶ G.X)) :=
    T.range_eq ▸ Set.mem_range_self x
  have hn : Set.range h.left ⊆ Set.range j.left := by
    rw [show Set.range j.left = _ from T.range_eq]
    rintro _ ⟨x,rfl⟩
    have e := f.hom.hom.left.continuous.mapsTo_connectedComponent (geomCenter (1 : 𝟙_ _ ⟶ G.X)) (hj x)
    change h.left x ∈ connectedComponent (geomCenter ((1 : 𝟙_ _ ⟶ G.X) ≫ f.hom.hom)) at e
    rwa [one_comp] at e
  have : IsOpenImmersion j.left := T.immersion
  have : Mono j := Over.mono_of_mono_left j
  let v := IsOpenImmersion.lift j.left h.left hn
  have hv : v ≫ j.left = h.left := IsOpenImmersion.lift_fac ..
  let a : (SplitTorus.scheme k L).X ⟶ (SplitTorus.scheme k L).X :=
    Over.homMk v (calc
      v ≫ _ = v ≫ (j.left ≫ G.X.hom) := congrArg (v ≫ ·) j.w.symm
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.X.hom) hv).trans h.w))
  have ha : a ≫ j = h := Over.OverMorphism.ext hv
  have : IsMonHom h := (T.inclusion ≫ f).hom.isMonHom_hom
  have : IsMonHom (a ≫ j) := ha ▸ this
  have : IsMonHom j := T.inclusion.hom.isMonHom_hom
  have := factor_monoid a j
  exact ⟨Grp.homMk a, Grp.hom_ext _ _ ha⟩
/-- The action on the integral character lattice determined by the marked torus. -/
def onCharacters (f : G ⟶ G) : L →+ L :=
  SplitTorus.character k (T.exists_restriction f).choose
theorem onCharacters_spec (f : G ⟶ G) :
    SplitTorus.map k (T.onCharacters f) ≫ T.inclusion = T.inclusion ≫ f := by
  rw [onCharacters, SplitTorus.map_character]
  exact (T.exists_restriction f).choose_spec
theorem onCharacters_unique (f : G ⟶ G) (a : L →+ L)
    (h : (SplitTorus.map k a).hom.hom ≫ T.inclusion.hom.hom = T.inclusion.hom.hom ≫ f.hom.hom) :
    T.onCharacters f = a := by
  have : Mono T.inclusion.hom.hom := Over.mono_of_mono_left _
  have eq : SplitTorus.map k (T.onCharacters f) = SplitTorus.map k a :=
    Grp.hom_ext _ _ ((cancel_mono T.inclusion.hom.hom).mp
      ((congrArg (fun m ↦ m.hom.hom) (T.onCharacters_spec f)).trans h.symm))
  exact (SplitTorus.character_map k _).symm.trans ((congrArg (SplitTorus.character k) eq).trans (SplitTorus.character_map k _))
theorem onCharacters_id : T.onCharacters (𝟙 G) = AddMonoidHom.id L :=
  T.onCharacters_unique _ _ (by rw [SplitTorus.map_id]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
theorem onCharacters_comp (a b : G ⟶ G) :
    T.onCharacters (a ≫ b) = (T.onCharacters a).comp (T.onCharacters b) := by
  apply T.onCharacters_unique
  exact congrArg (fun m ↦ m.hom.hom)
    (show SplitTorus.map k ((T.onCharacters a).comp (T.onCharacters b)) ≫ T.inclusion = T.inclusion ≫ (a ≫ b) by
      rw [SplitTorus.map_comp, Category.assoc, T.onCharacters_spec, ← Category.assoc, T.onCharacters_spec, Category.assoc])
theorem onCharacters_zero (a : G ⟶ G) (ha : a.hom.hom = 1) :
    T.onCharacters a = 0 := T.onCharacters_unique _ _ (by rw [SplitTorus.map_zero, ha, one_comp, comp_one])
theorem onCharacters_add (a b c : G ⟶ G) (h : c.hom.hom = a.hom.hom * b.hom.hom) :
    T.onCharacters c = T.onCharacters a + T.onCharacters b := by
  apply T.onCharacters_unique
  rw [SplitTorus.map_add, mul_comp, h, comp_mul]
  exact congrArg₂ (· * ·) (congrArg (fun m ↦ m.hom.hom) (T.onCharacters_spec a))
    (congrArg (fun m ↦ m.hom.hom) (T.onCharacters_spec b))
set_option backward.isDefEq.respectTransparency true
private def selfTest (k : Type u) [Field k] : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
private theorem eqid : (selfTest k).hom = 𝟙 _ := by
  have e : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  exact (congrArg Spec.map e).trans (Spec.map_id _)
private def makeIso {S : Scheme.{u}} (g : S ⟶ S) (he : g = 𝟙 S) : Over.mk (𝟙 S) ≅ Over.mk g :=
  Over.isoMk (Iso.refl S) ((Category.id_comp g).trans he)
private def selfSpecIso : Over.mk (𝟙 (Spec (.of k))) ≅ selfTest k := makeIso _ (eqid (k := k))
private def sectionPoints :
    (Multiplicative L →* kˣ) ≃* (𝟙_ (Over (Spec (.of k))) ⟶ (SplitTorus.scheme k L).X) :=
  (SplitTorus.points k L k).trans (((yonedaGrpObj (SplitTorus.scheme k L).X).mapIso (selfSpecIso (k := k)).op).groupIsoToMulEquiv)
private theorem sectionPoints_map (a : L →+ L) (b : Multiplicative L →* kˣ) :
    sectionPoints (L := L) (k := k) b ≫ (SplitTorus.map k a).hom.hom = sectionPoints (L := L) (k := k) (b.comp a.toMultiplicative) := by
  change ((selfSpecIso (k := k)).hom ≫ _) ≫ _ = (selfSpecIso (k := k)).hom ≫ _
  exact (Category.assoc ..).trans (congrArg ((selfSpecIso (k := k)).hom ≫ ·) (SplitTorus.points_map k a b))
variable [IsAlgClosed k]
private def pointMap : (𝟙_ (Over (Spec (.of k))) ⟶ (SplitTorus.scheme k L).X) →* identityComponentPoints G.X :=
  (IsMonHom.monoidHom T.inclusion.hom.hom _).codRestrict _ fun x ↦ show geomCenter (x ≫ T.inclusion.hom.hom) ∈ connectedComponent (geomCenter (1 : 𝟙_ _ ⟶ G.X)) from T.range_eq ▸ Set.mem_range_self (geomCenter x)
private theorem pointMap_bijective : Function.Bijective T.pointMap := by
  have : Mono T.inclusion.hom.hom := Over.mono_of_mono_left _
  refine ⟨fun x y h ↦ (cancel_mono T.inclusion.hom.hom).mp (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨x,h⟩ := lift_of_geometric_center_in_image T.inclusion.hom.hom y.val (T.range_eq.symm ▸ y.prop)
  exact ⟨x,Subtype.ext h⟩
/-- The identity-component points are the unit-valued characters of the integral lattice. -/
def pointsEquiv : (Multiplicative L →* kˣ) ≃* identityComponentPoints G.X :=
  (sectionPoints (L := L) (k := k)).trans (MulEquiv.ofBijective T.pointMap T.pointMap_bijective)
theorem pointsEquiv_map [IsCommMonObj G.X] (f : G ⟶ G) (b : Multiplicative L →* kˣ) :
    T.pointsEquiv (b.comp (T.onCharacters f).toMultiplicative) = identityComponentMap f.hom.hom (T.pointsEquiv b) := by
  apply Subtype.ext
  change sectionPoints (L := L) (k := k) (b.comp (T.onCharacters f).toMultiplicative) ≫ T.inclusion.hom.hom =
    (sectionPoints (L := L) (k := k) b ≫ T.inclusion.hom.hom) ≫ f.hom.hom
  rw [← sectionPoints_map, Category.assoc, Category.assoc,
    show (SplitTorus.map k (T.onCharacters f)).hom.hom ≫ T.inclusion.hom.hom = _ from
      congrArg (fun m ↦ m.hom.hom) (T.onCharacters_spec f)]
  rfl
end TorusComponent
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
