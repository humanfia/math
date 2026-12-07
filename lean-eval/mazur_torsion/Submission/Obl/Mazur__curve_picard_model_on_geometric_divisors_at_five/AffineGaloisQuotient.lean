import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GaloisAlgebra
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped TensorProduct
universe u
noncomputable section
variable {X Y Z W : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
theorem exists_desc_morphism (ht : A.LocallyTransitive) [EffectiveEpi q]
    (f : Y ⟶ Z) (he : ∀ g, A.hom g ≫ f = f) : ∃ h, q ≫ h = f := by
  have eq {B : Scheme.{u}} (i j : B ⟶ Y) (w : i ≫ q = j ≫ q) : i ≫ f = j ≫ f := by
    choose g U hx hU using ht i j w
    have cov : IsOpenCover U := .mk (top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩))
    apply (B.openCoverOfIsOpenCover U cov).hom_ext
    intro x
    change (U x).ι ≫ i ≫ f = (U x).ι ≫ j ≫ f
    simpa only [Category.assoc, he] using hU x =≫ f
  exact ⟨EffectiveEpi.desc q f eq, EffectiveEpi.fac ..⟩
theorem exists_desc_function (ht : A.LocallyTransitive) [EffectiveEpi q]
    (s : Γ(Y,⊤)) (hs : ∀ g, (A.hom g).appTop s = s) : ∃ r : Γ(X,⊤), q.appTop r = s := by
  let e (T : Scheme.{u}) := AffineSpace.toSpecMvPolyIntEquiv PUnit.{u+1} (X := T)
  let f := (e Y).symm fun _ => s
  obtain ⟨h,hh⟩ := A.exists_desc_morphism ht f fun g => (e Y).injective (funext fun i => by
    change (A.hom g).appTop (e Y f i) = _
    simp [f, hs])
  exact ⟨e X h PUnit.unit, show e Y (q ≫ h) PUnit.unit = _ by rw [hh]; simp [f]⟩
def ringAction : letI := q.appTop.hom.toAlgebra; G →* (Γ(Y,⊤) →ₐ[Γ(X,⊤)] Γ(Y,⊤)) :=
  letI := q.appTop.hom.toAlgebra
  { toFun g := {
      (A.hom g).appTop.hom with
      commutes' r := congr($(congrArg Scheme.Hom.appTop (A.over g)) r) }
    map_one' := AlgHom.ext fun x => by change (A.hom 1).appTop x = x; rw [A.one]; rfl
    map_mul' g k := AlgHom.ext fun x => by
      change (A.hom (g * k)).appTop x = _
      rw [A.mul]; rfl }
variable [Fintype G] [IsAffine X] [IsAffine Y] (torsor : A.FiniteTorsor)
    (s : W ⟶ Y) [IsAffine W] (D : DeckAction (s ≫ q) G)
    (equiv : ∀ g, D.hom g ≫ s = s ≫ A.hom g)
include torsor equiv in
theorem exists_affine_quotient : ∃ (P : Scheme.{u}) (_ : IsAffine P) (t : P ⟶ X) (v : W ⟶ P),
    IsPullback s v q t ∧ ∀ g, D.hom g ≫ v = v := by
  let R := Γ(X,⊤)
  let B := Γ(Y,⊤)
  let C := Γ(W,⊤)
  let := q.appTop.hom.toAlgebra
  let := s.appTop.hom.toAlgebra
  let := (s ≫ q).appTop.hom.toAlgebra
  have : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' rfl
  let σ := A.ringAction
  let τ := D.ringAction
  let E := GaloisAlgebra.fixed τ
  have := torsor.surjective
  have := torsor.finite
  have := torsor.etale
  obtain ⟨n,a,b,delta⟩ := torsor.splitting
  have he (g : G) (x : B) : τ g (algebraMap B C x) = algebraMap B C (σ g x) :=
    congr($(congrArg Scheme.Hom.appTop (equiv g)) x)
  let e := AlgEquiv.ofBijective (GaloisAlgebra.map τ) (GaloisAlgebra.bijective σ τ he a b delta
    fun z => A.exists_desc_function torsor.transitive z.val z.property)
  let inc := CommRingCat.ofHom E.val.toRingHom
  have push : IsPushout q.appTop (CommRingCat.ofHom (algebraMap R E)) s.appTop inc := by
    apply (CommRingCat.isPushout_tensorProduct R B E).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e.toCommRingCatIso (by simp; rfl) (by simp)
    · apply CommRingCat.hom_ext
      ext x
      change e (x ⊗ₜ[R] 1) = algebraMap B C x
      exact (GaloisAlgebra.map_tmul τ x 1).trans (mul_one _)
    · apply CommRingCat.hom_ext
      ext x
      change e (1 ⊗ₜ[R] x) = x.val
      exact (GaloisAlgebra.map_tmul τ 1 x).trans (by rw [map_one, one_mul])
  let t := Spec.algebraMap R E ≫ X.isoSpec.inv
  let v := W.isoSpec.hom ≫ Spec.map inc
  have pb := isPullback_SpecMap_of_isPushout _ _ _ _ push
  have sq : IsPullback s v q t := pb.of_iso W.isoSpec.symm Y.isoSpec.symm (Iso.refl _) X.isoSpec.symm
    (Scheme.isoSpec_inv_naturality s) (by simp [v]) (Scheme.isoSpec_inv_naturality q) (by simp [t])
  refine ⟨Spec (.of E),inferInstance,t,v,sq,fun g => ?_⟩
  change D.hom g ≫ W.isoSpec.hom ≫ Spec.map inc = _
  rw [← Scheme.isoSpec_hom_naturality_assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => x.property g
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
