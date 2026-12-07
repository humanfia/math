import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IntegralChain
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GoodFieldAction
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Dimension
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj InfinitesimalIndices
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianHomExtension Submission.Lib.GroupHomExtension
open Submission.Lib.GeometricDivisors Submission.Lib.PrimaryHeckeDescent Submission.Lib.PrimeEisensteinQuotient
open scoped CategoryTheory.Obj
universe u
noncomputable section
attribute [local instance] AbelianScheme.commutative primeLocalRing_dvr
/-- The two numerical invariants of an isogeny are invariant under compatible
isomorphisms of its source and target. -/
theorem index_kernel_of_square {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
    (f : A →* B) (g : C →* D) (i : A ≃* C) (j : B ≃* D) (h : ∀ x, j (f x) = g (i x)) :
    f.range.index = g.range.index ∧ Nat.card f.ker = Nat.card g.ker := by
  have eq : f.range.map j.toMonoidHom = g.range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(h x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := i.surjective x
      exact ⟨f x,⟨x,rfl⟩,h x⟩
  let k : f.ker ≃ g.ker := {
    toFun := fun x ↦ ⟨i x.val, (h x.val).symm.trans ((congrArg j x.prop).trans j.map_one)⟩
    invFun := fun y ↦ ⟨i.symm y.val, j.injective (by
      rw [h, i.apply_symm_apply, show g y.val = 1 from y.prop, j.map_one])⟩
    left_inv := fun _ ↦ Subtype.ext (i.symm_apply_apply _)
    right_inv := fun _ ↦ Subtype.ext (i.apply_symm_apply _) }
  exact ⟨(f.range.index_map_equiv j).symm.trans (congrArg Subgroup.index eq), Nat.card_congr k⟩
/-- A marked isomorphism of isogenies preserves indices and kernel sizes on points. -/
theorem points_index_kernel {S : Scheme.{u}} {A B C D : Grp (Over S)}
    (f : A ⟶ B) (g : C ⟶ D) (i : A ≅ C) (j : B ≅ D) (sq : f ≫ j.hom = i.hom ≫ g) (T : Over S) :
    let a := IsMonHom.monoidHom f.hom.hom T
    let b := IsMonHom.monoidHom g.hom.hom T
    a.range.index = b.range.index ∧ Nat.card a.ker = Nat.card b.ker := by
  apply index_kernel_of_square _ _ (groupPointIso i T) (groupPointIso j T)
  intro x
  exact (Category.assoc x _ _).trans ((congrArg (x ≫ ·)
    (congrArg (fun q : A ⟶ D ↦ q.hom.hom) sq)).trans (Category.assoc x _ _).symm)
/-- The composite of the marked lifts induces the marked composite of the rational isogenies. -/
theorem chainMap_generic {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (A : ℕ → AbelianScheme (Spec (.of K))) (u : ∀ i, (A i).group ⟶ (A (i+1)).group)
    (J : ℕ → AbelianScheme (Spec (.of R))) (e : ∀ i, modelIso K (J i) (A i))
    (v : ∀ i, IntegralIsogeny (A i) (A (i+1)) (u i) (J i) (J (i+1)) (e i) (e (i+1))) (m : ℕ) :
    (generic K).mapGrp.map (chainMap J (fun i ↦ (v i).map) m) ≫ (e m).hom =
      (e 0).hom ≫ chainMap A u m := by
  let F := (generic (R := R) K).mapGrp
  induction m with
  | zero => change F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _; simp
  | succ m ih =>
    change F.map (_ ≫ (v m).map) ≫ (e (m+1)).hom = _ ≫ _ ≫ u m
    have he : F.map (v m).map ≫ (e (m+1)).hom = (e m).hom ≫ u m :=
      Grp.hom_ext _ _ (v m).comm
    rw [F.map_comp, Category.assoc, he, ← Category.assoc, ih, Category.assoc]
section Dimension
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  (G : AbelianScheme (Spec (.of R))) (A : AbelianScheme (Spec (.of K))) (e : modelIso K G A)
include e in
/-- Smooth relative dimension on the generic abelian variety determines the dimension
of its marked integral model. The connected-source argument is from o035/x0178, RelativeDimension. -/
theorem dimension_of_mark (d : ℕ) [SmoothOfRelativeDimension d A.group.X.hom] :
    SmoothOfRelativeDimension d G.group.X.hom := by
  have := G.smooth
  have := G.connected
  have := GeometricallyConnected.connectedSpace (f := G.group.X.hom) G.group.X.hom.isOpenMap
  obtain ⟨n,hn⟩ := Mazur__abelian_hom_connected_finite_factor.exists_smooth_relative_dimension G.group.X.hom
  let f := ((generic K).obj G.group.X).hom
  have : Nonempty ↥(pullback (C := Scheme.{u}) G.group.X.hom (test R K).hom) := by
    obtain ⟨x,_⟩ := (pullback.snd G.group.X.hom (test R K).hom).surjective (IsLocalRing.closedPoint K)
    exact ⟨x⟩
  have : Nonempty ↥((generic K).obj G.group.X).left := ‹Nonempty ↥(pullback (C := Scheme.{u}) G.group.X.hom (test R K).hom)›
  have hn' : SmoothOfRelativeDimension n f := inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd _ _))
  let j : ((generic K).obj G.group.X).left ≅ A.group.X.left := (Grp.forget _ ⋙ Over.forget _).mapIso e
  have eq : j.hom ≫ A.group.X.hom = f := e.hom.hom.hom.w
  have hd : SmoothOfRelativeDimension d f := by
    rw [← eq]
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d j.hom A.group.X.hom
  exact (Mazur__abelian_hom_connected_finite_factor.smooth_dimension_unique f hn' hd) ▸ hn
end Dimension
section Models
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (G H : AbelianScheme (Spec (.of R)))
omit [IsDiscreteValuationRing R] in
/-- The generic-fiber functor is faithful on homomorphisms between marked good models. -/
theorem model_generic_injective :
    Function.Injective (fun f : G.group.X ⟶ H.group.X ↦ (generic K).map f) := by
  let t := (test R K).hom
  have := G.smooth
  have := H.proper
  have : IsSchemeTheoreticallyDominant t := generic_point_schematically_dense R K
  have : QuasiCompact t := inferInstanceAs (QuasiCompact (Spec.map _))
  exact base_change_hom_injective t
/-- Every generic isomorphism of good abelian schemes extends across the valuation ring. -/
theorem exists_model_iso (e : (generic K).mapGrp.obj G.group ≅ (generic K).mapGrp.obj H.group) :
    ∃ j : G.group ≅ H.group, (generic K).map j.hom.hom.hom = e.hom.hom.hom := by
  let a : (generic K).obj G.group.X ⟶ (generic K).obj H.group.X := e.hom.hom.hom
  let b : (generic K).obj H.group.X ⟶ (generic K).obj G.group.X := e.inv.hom.hom
  have : IsMonHom a := e.hom.hom.isMonHom_hom
  have : IsMonHom b := e.inv.hom.isMonHom_hom
  obtain ⟨f,hf,he⟩ := extend_abelian_hom_over_dvr R K G H a
  obtain ⟨g,hg,ge⟩ := extend_abelian_hom_over_dvr R K H G b
  let F := (generic (R := R) K).mapGrp
  let u : G.group ⟶ H.group := Grp.homMk f
  let v : H.group ⟶ G.group := Grp.homMk g
  have hu : F.map u = e.hom := Grp.hom_ext _ _ he
  have hv : F.map v = e.inv := Grp.hom_ext _ _ ge
  have reflect {U W : AbelianScheme (Spec (.of R))} {a b : U.group ⟶ W.group}
      (eq : F.map a = F.map b) : a = b :=
    Grp.hom_ext _ _ (model_generic_injective (K := K) U W (congrArg (fun t ↦ t.hom.hom) eq))
  exact ⟨⟨u,v, reflect (by rw [F.map_comp,hu,hv,e.hom_inv_id,F.map_id]),
    reflect (by rw [F.map_comp,hv,hu,e.inv_hom_id,F.map_id])⟩,he⟩
variable {G H} in
private def jetsIso (j : G.group ≅ H.group) :
    jets G.group.X R ≃* jets H.group.X R where
  toFun := mapJets R j.hom.hom.hom
  invFun := mapJets R j.inv.hom.hom
  left_inv x := Subtype.ext ((Category.assoc x.val _ _).trans ((congrArg (x.val ≫ ·)
    (congrArg (fun f : G.group ⟶ G.group ↦ f.hom.hom) j.hom_inv_id)).trans (Category.comp_id _)))
  right_inv x := Subtype.ext ((Category.assoc x.val _ _).trans ((congrArg (x.val ≫ ·)
    (congrArg (fun f : H.group ⟶ H.group ↦ f.hom.hom) j.inv_hom_id)).trans (Category.comp_id _)))
  map_mul' := (mapJets R j.hom.hom.hom).map_mul
end Models
variable {p ℓ : ℕ} [Fact ℓ.Prime] {M : Model p} (D : FieldFactor M) (P : PrimaryIsogeny D ℓ)
  (G H : AbelianScheme (Spec (.of (primeLocalRing ℓ))))
  (e : GoodFieldAction.ModelMark D G) (z : GoodFieldAction.ModelMark D H)
  (f : G.group ⟶ H.group)
  {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
set_option backward.isDefEq.respectTransparency false in
/-- The determinant bound holds also for a composite whose marked integral endpoints
are two different models of the rational field factor. -/
theorem index_dvd_of_primary_realization
    (hf : (generic ℚ).mapGrp.map f ≫ z.hom = e.hom ≫ P.h)
    (d : ℕ) [SmoothOfRelativeDimension d G.group.X.hom]
    (hL : Module.finrank ℤ L = d) (c : M.T →+* Module.End ℤ L)
    (hk : ∀ t, D.character t = 0 → c t = 0) (hi : Function.Injective (c P.t)) :
    (mapJets (primeLocalRing ℓ) f.hom.hom).range.index ∣ (c P.t).range.cardQuot := by
  let R := primeLocalRing ℓ
  let F := generic (R := R) ℚ
  obtain ⟨j,hj⟩ := exists_model_iso H G (z ≪≫ e.symm)
  let v := GoodFieldAction.integralEnd D G e P.t
  have hv := GoodFieldAction.integralEnd_generic D G e P.t P.h P.realizes
  have eq : (f ≫ j.hom).hom.hom = v := by
    apply model_generic_injective (K := ℚ) G G
    change F.map (f.hom.hom ≫ j.hom.hom.hom) = F.map v
    rw [F.map_comp, hj, hv]
    have h : F.mapGrp.map f ≫ (z.hom ≫ e.inv) = e.hom ≫ P.h ≫ e.inv := by
      rw [← Category.assoc, hf, Category.assoc]
    exact congrArg (fun m ↦ m.hom.hom) h
  have u : (mapJets R f.hom.hom).range.index =
      (mapJets R (f ≫ j.hom).hom.hom).range.index := by
    let s := jetsIso j
    exact (index_kernel_of_square (mapJets R f.hom.hom) (mapJets R (f ≫ j.hom).hom.hom)
      (MulEquiv.refl _) s (fun x ↦ Subtype.ext (Category.assoc x.val _ _))).1
  have : IsMonHom v := eq ▸ (f ≫ j.hom).hom.isMonHom_hom
  have ej : f ≫ j.hom = Grp.homMk v := Grp.hom_ext _ _ eq
  rw [u, ej]
  exact GoodFieldAction.primary_index_dvd D ℓ G e P d hL c hk hi
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
