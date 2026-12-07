import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Submission.Lib.PointedAlbanese
import Mathlib.AlgebraicGeometry.Properties
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open AlgebraicGeometry CategoryTheory Limits MonObj
universe u
set_option backward.isDefEq.respectTransparency false
/-- Disjoint nonempty opens covering a scheme give a nontrivial product of rings
of global sections. -/
theorem preconnected_of_globalSections_domain (X : Scheme.{u}) [IsDomain Γ(X, ⊤)] :
    PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_contra! h
  let U : X.Opens := ⟨s, hs.2⟩
  let V : X.Opens := ⟨sᶜ, hs.1.isOpen_compl⟩
  have : Nonempty U := Set.nonempty_coe_sort.mpr h.1
  have : Nonempty V := Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr h.2)
  have disj : U ⊓ V = ⊥ := SetLike.ext' (Set.inter_compl_self s)
  have cover : U ⊔ V = ⊤ := SetLike.ext' (Set.union_compl_self s)
  let e : Γ(X, U ⊔ V) ≅ CommRingCat.of (Γ(X, U) × Γ(X, V)) := (X.sheaf.isProductOfDisjoint U V disj).conePointUniqueUpToIso
    (CommRingCat.prodFanIsLimit _ _)
  have : IsDomain Γ(X, U ⊔ V) := cover ▸ inferInstance
  have : IsDomain (Γ(X, U) × Γ(X, V)) := e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact false_of_nontrivial_of_product_domain Γ(X, U) Γ(X, V)
variable {X Y : Scheme.{u}}
theorem connectedSpace_flat_field_fiber (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [Surjective f] (hf : IsoOnSections f) {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y)
    [Flat x] : ConnectedSpace ↥(pullback f x) := by
  let p := pullback.snd f x
  have h := (hf.of_isPullback (.of_hasPullback f x)) (⊤ : (Spec (.of K)).Opens)
  let e : Γ(pullback f x, ⊤) ≅ .of K := (asIso p.appTop).symm ≪≫ Scheme.ΓSpecIso _
  have := e.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have := preconnected_of_globalSections_domain (pullback f x)
  exact { toNonempty := ⟨(p.surjective (IsLocalRing.closedPoint K)).choose⟩ }
theorem exists_flat_field_point (X : Scheme.{u}) [Nonempty X] [IsReduced X] :
    ∃ (K : Type u) (_ : Field K) (x : Spec (.of K) ⟶ X), Flat x := by
  let C := irreducibleComponent (Nonempty.some (inferInstance : Nonempty X))
  have hC : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents _
  let y := hC.1.genericPoint
  have hy : IsField (X.presheaf.stalk y) := isField_stalk_of_closure_mem_irreducibleComponents _ _
    (by rwa [hC.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)])
  let K : Type u := X.presheaf.stalk y
  let _ : Field K := hy.toField
  let g := X.fromSpecStalk y
  refine ⟨K, ‹Field K›, g, Flat.of_stalkMap g fun z ↦ ?_⟩
  have hz : g z = y := by
    have : Subsingleton ↥(Spec (X.presheaf.stalk y)) := inferInstanceAs (Subsingleton ↥(Spec (.of K)))
    have : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rw [this, Scheme.fromSpecStalk_closedPoint]
  let := (show IsField (X.presheaf.stalk (g z)) from hz.symm ▸ hy).toField
  algebraize [(g.stalkMap z).hom]
  exact inferInstanceAs (Module.Flat _ _)
section Translation
variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [HasPullbacks C]
    {A B W : C} [GrpObj A] [GrpObj B] (q : A ⟶ B) [IsMonHom q]
/-- Translation between the fibers at the images of two generalized points. -/
private noncomputable def translateFiber (a b : W ⟶ A) :
    pullback q (a ≫ q) ⟶ pullback q (b ≫ q) := by
  let p := pullback.fst q (a ≫ q)
  let t := pullback.snd q (a ≫ q)
  refine pullback.lift ((p / (t ≫ a)) * (t ≫ b)) t ?_
  simp only [MonObj.mul_comp, GrpObj.div_comp, Category.assoc, p, t, pullback.condition,
    div_self', _root_.one_mul]
private theorem translateFiber_comp (a b : W ⟶ A) :
    translateFiber q a b ≫ translateFiber q b a = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [translateFiber, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv, div_eq_mul_inv,
      _root_.mul_assoc]
  · simp [translateFiber]
noncomputable def translateFiberIso (a b : W ⟶ A) : pullback q (a ≫ q) ≅ pullback q (b ≫ q) :=
  ⟨translateFiber q a b, translateFiber q b a, translateFiber_comp _ _ _, translateFiber_comp _ _ _⟩
end Translation
private theorem common_field_point {X Y S : Scheme.{u}} [Subsingleton S]
    (f : X ⟶ S) (g : Y ⟶ S) [Nonempty X] [Nonempty Y] :
    ∃ (K : Type u) (_ : Field K) (a : Spec (.of K) ⟶ X) (b : Spec (.of K) ⟶ Y),
      a ≫ f = b ≫ g := by
  let P := pullback f g
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g)
    (Nonempty.some ‹Nonempty X›) (Nonempty.some ‹Nonempty Y›) (Subsingleton.elim _ _)
  let s := P.fromSpecResidueField z
  exact ⟨P.residueField z, inferInstance, s ≫ pullback.fst f g, s ≫ pullback.snd f g, by
    simp [pullback.condition]⟩
/-- A Stein map of group schemes to a reduced group over a field has geometrically
connected fibers. After extending the field, translation identifies each fiber with one
over a generic point, where flat base change computes its global functions. -/
theorem geometricallyConnected_of_group_sections {S : Scheme.{u}} [Subsingleton S]
    {A D : Over S} [GrpObj A] [GrpObj D] (q : A ⟶ D) [IsMonHom q]
    [IsReduced D.left] [QuasiCompact q.left] [QuasiSeparated q.left] [Surjective q.left]
    (hq : IsoOnSections q.left) : GeometricallyConnected q.left := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x ↦ ?_⟩
  have : Nonempty D.left := ⟨x (IsLocalRing.closedPoint K)⟩
  obtain ⟨F, _, z, hz⟩ := exists_flat_field_point D.left
  let P := pullback q.left x
  let G := pullback q.left z
  let p := pullback.fst q.left x
  let g := pullback.fst q.left z
  let t := pullback.snd q.left x
  let r := pullback.snd q.left z
  have : Nonempty P := ⟨(t.surjective (IsLocalRing.closedPoint K)).choose⟩
  have : Nonempty G := ⟨(r.surjective (IsLocalRing.closedPoint F)).choose⟩
  obtain ⟨L, _, a, b, he⟩ := common_field_point (p ≫ A.hom) (g ≫ A.hom)
  let W := Over.mk (a ≫ p ≫ A.hom)
  let c : W ⟶ A := Over.homMk (a ≫ p) (by simp [W])
  let d : W ⟶ A := Over.homMk (b ≫ g) (by simpa [W] using he.symm)
  let e : pullback q.left (c.left ≫ q.left) ≅ pullback q.left (d.left ≫ q.left) :=
    (PreservesPullback.iso (Over.forget S) q (c ≫ q)).symm ≪≫
    (Over.forget S).mapIso (translateFiberIso q c d) ≪≫
    PreservesPullback.iso (Over.forget S) q (d ≫ q)
  have hc : c.left ≫ q.left = (a ≫ t) ≫ x := by simp [c, p, t, pullback.condition]
  have hd : d.left ≫ q.left = (b ≫ r) ≫ z := by simp [d, g, r, pullback.condition]
  have : ConnectedSpace ↥(pullback q.left (d.left ≫ q.left)) := by
    rw [hd]
    exact connectedSpace_flat_field_fiber q.left hq _
  have h := e.hom.homeomorph.connectedSpace_iff.mpr this
  rw [hc, ← (pullbackLeftPullbackSndIso q.left x (a ≫ t)).hom.homeomorph.connectedSpace_iff] at h
  exact (pullback.fst t (a ≫ t)).surjective.connectedSpace (pullback.fst t (a ≫ t)).continuous
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
