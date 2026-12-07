import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GaloisCover
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace GeometricSampling
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
variable {S : Scheme.{u}} {V W : Over S}
def fiberLift {k : Type u} [Field k] {t : Spec (.of k) ⟶ S} (f : Over.mk t ⟶ V) :
    Spec (.of k) ⟶ pullback V.hom t :=
  pullback.lift f.left (𝟙 _) (by rw [Category.id_comp]; exact f.w)
@[reassoc (attr := simp)]
theorem fiberLift_fst {k : Type u} [Field k] {t : Spec (.of k) ⟶ S} (f : Over.mk t ⟶ V) :
    fiberLift f ≫ pullback.fst V.hom t = f.left := pullback.lift_fst ..
@[reassoc (attr := simp)]
theorem fiberLift_snd {k : Type u} [Field k] {t : Spec (.of k) ⟶ S} (f : Over.mk t ⟶ V) :
    fiberLift f ≫ pullback.snd V.hom t = 𝟙 _ := pullback.lift_snd ..
theorem fiberLift_natural {k : Type u} [Field k] {t : Spec (.of k) ⟶ S} (x : Over.mk t ⟶ V)
    (f : V ⟶ W) : fiberLift x ≫ ((Over.pullback t).map f).left = fiberLift (x ≫ f) := by
  apply pullback.hom_ext <;> simp [fiberLift]
/-- Every specified family of nonempty opens contains all lifts of a
single finite étale multisection. -/
def Samples (V : Over S) : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)]
    (t : ∀ i, Spec (.of (K i)) ⟶ S) (U : ∀ i, (pullback V.hom (t i)).Opens), (∀ i, (U i).1.Nonempty) →
    ∃ (B : Over S) (_ : IsFinite B.hom) (_ : Etale B.hom) (_ : Surjective B.hom) (v : B ⟶ V),
      ∀ (i : ι) (b : Over.mk (t i) ⟶ B), fiberLift (b ≫ v) (IsLocalRing.closedPoint (K i)) ∈ U i
variable {R : CommRingCat.{u}}
abbrev polynomial (R : CommRingCat.{u}) (n : ℕ) := CommRingCat.of (MvPolynomial (Fin n) R)
abbrev coeff (R : CommRingCat.{u}) (n : ℕ) : R ⟶ polynomial R n := CommRingCat.ofHom MvPolynomial.C
abbrev affine (R : CommRingCat.{u}) (n : ℕ) : Over (Spec R) := Over.mk (Spec.map (coeff R n))
def phi {D : CommRingCat.{u}} (r : R ⟶ D) (n : ℕ) : polynomial R n ⟶ polynomial D n :=
  CommRingCat.ofHom (MvPolynomial.map r.hom)
theorem polynomial_pushout {D : CommRingCat.{u}} (r : R ⟶ D) (n : ℕ) :
    IsPushout (coeff R n) r (phi r n) (coeff D n) := by
  apply IsPushout.mk'
  · exact CommRingCat.hom_ext (MvPolynomial.map_comp_C r.hom)
  · intro T f g eq c
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext' (congrArg CommRingCat.Hom.hom c)
    intro i
    have h := congr($(eq) (MvPolynomial.X i))
    change f.hom ((MvPolynomial.map r.hom) (MvPolynomial.X i)) = g.hom ((MvPolynomial.map r.hom) (MvPolynomial.X i)) at h
    rw [MvPolynomial.map_X] at h
    exact h
  · intro T a b w
    let l := MvPolynomial.eval₂Hom b.hom (fun i => a (MvPolynomial.X i))
    refine ⟨CommRingCat.ofHom l, CommRingCat.hom_ext (MvPolynomial.ringHom_ext' ?_ ?_),
      CommRingCat.hom_ext (MvPolynomial.eval₂Hom_comp_C ..)⟩
    · apply RingHom.ext
      intro c
      change l ((MvPolynomial.map r.hom) (MvPolynomial.C c)) = a (MvPolynomial.C c)
      rw [MvPolynomial.map_C, show l (MvPolynomial.C (r c)) = b (r c) from MvPolynomial.eval₂Hom_C ..]
      exact congr($(w.symm) c)
    · intro i
      change l ((MvPolynomial.map r.hom) (MvPolynomial.X i)) = a (MvPolynomial.X i)
      simp [l]
theorem polynomial_square {D : CommRingCat.{u}} (t : Spec D ⟶ Spec R) (n : ℕ) :
    IsPullback (Spec.map (phi (Spec.homEquiv t) n)) (Spec.map (coeff D n)) (affine R n).hom t := by
  change IsPullback _ _ (Spec.map (coeff R n)) t
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (polynomial_pushout (Spec.homEquiv t) n)
  simpa only [show Spec.map (Spec.homEquiv t) = t from Spec.homEquiv.symm_apply_apply t] using sq
end
end GeometricSampling
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
