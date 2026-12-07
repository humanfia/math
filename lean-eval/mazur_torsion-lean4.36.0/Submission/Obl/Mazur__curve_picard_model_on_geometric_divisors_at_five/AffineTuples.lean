import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleSpace
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtalePencil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace AffineTuples
open AlgebraicGeometry CategoryTheory Limits TupleSpace
open scoped Polynomial
universe u
noncomputable section
variable {R B : Type u} [CommRing R] [CommRing B] {X Y : Scheme.{u}}
def functions (f : X ⟶ Spec (.of R)) : R →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
theorem functions_injective : Function.Injective (functions (R := R) (X := X)) := fun _ _ h =>
  ext_to_Spec (CommRingCat.hom_ext h)
theorem functions_specMap (f : X ⟶ Spec (.of B)) (g : R →+* B) :
    functions (f ≫ Spec.map (CommRingCat.ofHom g)) = (functions f).comp g := by
  unfold functions
  change ((_ ≫ (Spec.map _).appTop) ≫ _).hom = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl
def ofFunctions (g : R →+* Γ(X,⊤)) : X ⟶ Spec (.of R) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g)
theorem functions_ofFunctions (g : R →+* Γ(X,⊤)) : functions (ofFunctions g) = g := by
  rw [ofFunctions,functions_specMap]
  ext a
  change X.toSpecΓ.appTop ((Scheme.ΓSpecIso _).inv (g a)) = g a
  rw [Scheme.toSpecΓ_appTop]
  exact congr($((Scheme.ΓSpecIso Γ(X,⊤)).inv_hom_id) (g a))
abbrev line (R : Type u) [CommRing R] := Over.mk (EtalePencil.polyBase R)
abbrev space (R : Type u) [CommRing R] (n : ℕ) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))))
variable (R) (n : ℕ)
def variableMap (i : Fin n) : R[X] →+* MvPolynomial (Fin n) R :=
  (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) R)).toRingHom
def project (i : Fin n) : space R n ⟶ line R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (variableMap R n i))) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval_C _)))
def fromSpace : space R n ⟶ tuple (line R) n := assemble (project R n)
def polynomialMap {T : Over (Spec (.of R))} (v : Fin n → (T ⟶ line R)) :
    T ⟶ space R n :=
  let g := MvPolynomial.eval₂Hom (functions T.hom) (fun i ↦ functions (v i).left Polynomial.X)
  Over.homMk (ofFunctions g) (by
    apply functions_injective
    change functions (ofFunctions g ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)))) = _
    rw [functions_specMap,functions_ofFunctions]
    exact RingHom.ext fun r ↦ MvPolynomial.eval₂Hom_C ..)
theorem polynomialMap_project {T : Over (Spec (.of R))} (v : Fin n → (T ⟶ line R)) (i : Fin n) :
    polynomialMap R n v ≫ project R n i = v i := by
  apply Over.OverMorphism.ext
  apply functions_injective
  change functions (ofFunctions _ ≫ Spec.map (CommRingCat.ofHom (variableMap R n i))) = _
  rw [functions_specMap,functions_ofFunctions]
  apply Polynomial.ringHom_ext
  · intro r
    change MvPolynomial.eval₂ _ _ (Polynomial.aeval _ (Polynomial.C r)) = _
    rw [Polynomial.aeval_C,show algebraMap R (MvPolynomial (Fin n) R) r = MvPolynomial.C r from rfl,MvPolynomial.eval₂_C]
    exact RingHom.congr_fun ((congrArg functions (v i).w).symm.trans (functions_specMap _ _)) r
  · change MvPolynomial.eval₂ _ _ (Polynomial.aeval _ Polynomial.X) = _
    rw [Polynomial.aeval_X,MvPolynomial.eval₂_X]
theorem hom_ext {T : Over (Spec (.of R))} (f g : T ⟶ space R n)
    (h : ∀ i, f ≫ project R n i = g ≫ project R n i) : f = g := by
  apply Over.OverMorphism.ext
  apply functions_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    have he := congrArg functions (f.w.trans g.w.symm)
    change functions (f.left ≫ Spec.map _) = functions (g.left ≫ Spec.map _) at he
    rw [functions_specMap,functions_specMap] at he
    exact RingHom.congr_fun he r
  · intro i
    have he := congrArg (fun k : T ⟶ line R ↦ functions k.left) (h i)
    change functions (f.left ≫ Spec.map _) = functions (g.left ≫ Spec.map _) at he
    rw [functions_specMap,functions_specMap] at he
    simpa only [RingHom.comp_apply,variableMap,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_X]
      using RingHom.congr_fun he Polynomial.X
def iso : space R n ≅ tuple (line R) n where
  hom := fromSpace R n
  inv := polynomialMap R n (coord (line R) n)
  hom_inv_id := by apply hom_ext; intro i; simp [Category.assoc,polynomialMap_project,fromSpace]
  inv_hom_id := by apply TupleSpace.ext; intro i; simp [Category.assoc,fromSpace,polynomialMap_project]
end
end AffineTuples
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
