import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ResidueTranscendence
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
open AlgebraicGeometry CategoryTheory IsLocalRing Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
/-- Scalars viewed as global functions on a scheme over an affine base. -/
def scalars {R : Type u} [CommRing R] (X : Over (Spec (.of R))) : CommRingCat.of R ⟶ Γ(X.left,⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop
theorem scalars_comp {R S : Type u} [CommRing R] [CommRing S]
    (X : Over (Spec (.of R))) (Y : Over (Spec (.of S))) (f : R →+* S)
    (j : Y.left ⟶ X.left) (h : j ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom f)) :
    scalars X ≫ j.appTop = CommRingCat.ofHom f ≫ scalars Y := by
  dsimp only [scalars]
  rw [Category.assoc,← Scheme.Hom.comp_appTop,h,Scheme.Hom.comp_appTop,
    ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
/-- Transcendence degree of a point over its ground field. -/
def degree {K : Type u} [Field K] (X : Over (Spec (.of K))) (x : X.left) : Cardinal.{u} :=
  letI := ((scalars X ≫ X.left.Γevaluation x).hom).toAlgebra
  Algebra.trdeg K (X.left.residueField x)
private theorem germ_residue_over {R S : Type u} [CommRing R] [CommRing S]
    (X : Over (Spec (.of R))) (Y : Over (Spec (.of S))) (f : R →+* S)
    (j : Y.left ⟶ X.left) (h : j ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom f)) (y : Y.left) :
    (scalars X ≫ X.left.presheaf.germ ⊤ (j y) trivial) ≫ j.stalkMap y ≫ Y.left.residue y =
      CommRingCat.ofHom f ≫ scalars Y ≫ Y.left.Γevaluation y := by
  rw [Category.assoc,Scheme.Hom.germ_stalkMap_assoc]
  change scalars X ≫ j.appTop ≫ Y.left.Γevaluation y = _
  rw [← Category.assoc,scalars_comp X Y f j h,Category.assoc]
/-- On a valuation-ring scheme the transcendence degree of a point in the closed fiber
is bounded by that of any generization in the generic fiber. -/
theorem degree_le_of_specializes {R K k : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k]
    (π : R →+* k) (X : Over (Spec (.of R))) (G : Over (Spec (.of K))) (S : Over (Spec (.of k)))
    (i : G.left ⟶ X.left) (j : S.left ⟶ X.left) [SurjectiveOnStalks j]
    (hgen : i ≫ X.hom = G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (hspec : j ≫ X.hom = S.hom ≫ Spec.map (CommRingCat.ofHom π))
    (x : G.left) (y : S.left) (h : i x ⤳ j y) : degree S y ≤ degree G x := by
  let σ := scalars X ≫ X.left.presheaf.germ ⊤ (j y) trivial
  let ig := X.left.presheaf.stalkSpecializes h ≫ i.stalkMap x ≫ G.left.residue x
  let rs := j.stalkMap y ≫ S.left.residue y
  let := σ.hom.toAlgebra
  let := (scalars S ≫ S.left.Γevaluation y).hom.toAlgebra
  let := (scalars G ≫ G.left.Γevaluation x).hom.toAlgebra
  apply ResidueTranscendence.trdeg_le ig.hom rs.hom π
  · intro a ha
    by_contra hn
    have u : IsUnit (j.stalkMap y a) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn
    have ua : IsUnit a := IsUnit.of_map (j.stalkMap y).hom a u
    exact (ua.map ig.hom).ne_zero ha
  · exact (IsLocalRing.residue_surjective (R := S.left.presheaf.stalk y)).comp (j.stalkMap_surjective y)
  · have cat : σ ≫ ig = CommRingCat.ofHom (algebraMap R K) ≫ scalars G ≫ G.left.Γevaluation x := by
      change (scalars X ≫ X.left.presheaf.germ ⊤ (j y) trivial) ≫ X.left.presheaf.stalkSpecializes h ≫ _ =
      CommRingCat.ofHom (algebraMap R K) ≫ scalars G ≫ G.left.Γevaluation x
      rw [Category.assoc,X.left.presheaf.germ_stalkSpecializes_assoc,← Category.assoc]
      exact germ_residue_over X G _ i hgen x
    exact congrArg CommRingCat.Hom.hom cat
  · exact congrArg CommRingCat.Hom.hom (germ_residue_over X S π j hspec y)
private def inducedMap {k : Type u} [Field k] {X Y : Over (Spec (.of k))} (j : X ⟶ Y) (x : X.left) :
    letI := (scalars Y ≫ Y.left.Γevaluation (j.left x)).hom.toAlgebra
    letI := (scalars X ≫ X.left.Γevaluation x).hom.toAlgebra
    Y.left.residueField (j.left x) →ₐ[k] X.left.residueField x := by
  let := (scalars Y ≫ Y.left.Γevaluation (j.left x)).hom.toAlgebra
  let := (scalars X ≫ X.left.Γevaluation x).hom.toAlgebra
  refine { __ := (j.left.residueFieldMap x).hom, commutes' := fun a ↦ ?_ }
  have he : (scalars Y ≫ Y.left.Γevaluation (j.left x)) ≫ j.left.residueFieldMap x = scalars X ≫ X.left.Γevaluation x := by
    rw [Category.assoc,Scheme.Γevaluation_naturality]
    simp only [scalars,Category.assoc,← Scheme.Hom.comp_appTop_assoc,j.w]
  exact congrArg (fun z : CommRingCat.of k ⟶ X.left.residueField x ↦ z a) he
/-- A morphism over a field induces an inclusion of residue fields of corresponding points. -/
theorem degree_image_le {k : Type u} [Field k] {X Y : Over (Spec (.of k))} (j : X ⟶ Y) (x : X.left) :
    degree Y (j.left x) ≤ degree X x := by
  let := (scalars Y ≫ Y.left.Γevaluation (j.left x)).hom.toAlgebra
  let := (scalars X ≫ X.left.Γevaluation x).hom.toAlgebra
  exact trdeg_le_of_injective (inducedMap j x) (inducedMap j x).injective
theorem degree_image_eq {k : Type u} [Field k] {X Y : Over (Spec (.of k))} (j : X ⟶ Y)
    [SurjectiveOnStalks j.left] (x : X.left) : degree Y (j.left x) = degree X x := by
  let := (scalars Y ≫ Y.left.Γevaluation (j.left x)).hom.toAlgebra
  let := (scalars X ≫ X.left.Γevaluation x).hom.toAlgebra
  refine le_antisymm (degree_image_le j x) (trdeg_le_of_surjective (inducedMap j x) ?_)
  intro a
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R := X.left.presheaf.stalk x) a
  obtain ⟨c,hc⟩ := j.left.stalkMap_surjective x b
  refine ⟨Y.left.residue _ c,?_⟩
  change j.left.residueFieldMap x (Y.left.residue (j.left x) c) = a
  have he := congrArg (fun z : Y.left.presheaf.stalk (j.left x) ⟶ X.left.residueField x ↦ z c)
    (Scheme.residue_residueFieldMap j.left x)
  exact he.trans ((congrArg (X.left.residue x) hc).trans hb)
/-- For an affine scheme the geometric definition is the transcendence degree of the
usual residue field of the prime ideal. -/
theorem degree_spec {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (x : Spec (.of A)) :
    degree (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) x = Algebra.trdeg k x.asIdeal.ResidueField := by
  let X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  let : Algebra k ((Spec (.of A)).residueField x) := (scalars X ≫ X.left.Γevaluation x).hom.toAlgebra
  let e : x.asIdeal.ResidueField ≃+* (Spec (.of A)).residueField x := (Scheme.Spec.residueFieldIso (.of A) x).symm.commRingCatIsoToRingEquiv
  apply Eq.symm
  apply (AlgEquiv.ofRingEquiv (R := k) (f := e) ?_).trdeg_eq
  intro a
  rw [IsScalarTower.algebraMap_apply k A x.asIdeal.ResidueField]
  have eq : (CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom (algebraMap A x.asIdeal.ResidueField)) ≫
      (Scheme.Spec.residueFieldIso (.of A) x).inv = scalars X ≫ X.left.Γevaluation x := by
    rw [Category.assoc,Scheme.Spec.algebraMap_residueFieldIso_inv (.of A) x]
    change CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (.of A)).Γevaluation x = _
    rw [← Category.assoc,Scheme.ΓSpecIso_inv_naturality,Category.assoc]
    rfl
  exact congrArg (fun z : CommRingCat.of k ⟶ (Spec (.of A)).residueField x ↦ z a) eq
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.FiberTranscendence
