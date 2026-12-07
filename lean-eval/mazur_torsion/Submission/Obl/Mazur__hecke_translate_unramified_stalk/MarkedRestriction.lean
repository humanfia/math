import Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfImage
import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.HopfPresentation
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory CartesianMonoidalCategory Opposite
open Bialgebra Coalgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k]
abbrev affine (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
/-- Evaluation of a global section along a morphism from an affine scheme. -/
def evaluation {R : Type u} [CommRing R] {X : Scheme.{u}} (u : Spec (.of R) ⟶ X) : Γ(X, ⊤) →+* R :=
  (u.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
structure CharacterTests {A : Type u} [CommRing A] [HopfAlgebra k A]
    {X : Over (Spec (.of k))} (u : affine k A ⟶ X) : Prop where
  primitive : ∀ z, IsPrimitiveElem k (evaluation u.left z) → evaluation u.left z = 0
  groupLike : ∀ z, IsGroupLikeElem k (evaluation u.left z) → evaluation u.left z = 1
/-- A nontrivial homomorphism extending to the ambient scheme supplies
a finite Hopf algebra of functions whose image consists of restrictions. -/
theorem coordinates_of_extension (A : CommHopfAlgCat.{u} k)
    {X : Over (Spec (.of k))} (u : affine k A ⟶ X)
    (G : Grp (Over (Spec (.of k)))) [IsCommMonObj G.X] [IsFinite G.X.hom]
    (φ : (hopfSpec (.of k)).obj (op A) ⟶ G) (v : X ⟶ G.X) (he : u ≫ v = φ.hom.hom)
    (hn : φ.hom.hom ≠ 1) :
    ∃ B : CommHopfAlgCat.{u} k, IsCocomm k B ∧ Module.Finite k B ∧ ∃ ψ : B →ₐc[k] A,
      (∀ b, ∃ z, evaluation u.left z = ψ b) ∧
        ¬ ∀ b, ψ b = algebraMap k A (counit (R := k) b) := by
  obtain ⟨B, _, _, _, ⟨e⟩⟩ :=
    Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.exists_hopf_model (.of k) G
  have : (hopfSpec (.of k)).Full := hopfSpec.instFull (R := .of k)
  let f := (hopfSpec (.of k)).preimage (φ ≫ e.inv)
  let ψ := f.unop.hom
  let r := CommRingCat.ofHom ψ.toAlgHom.toRingHom
  let v' := v ≫ e.inv.hom.hom
  have hs : Spec.map r = (φ.hom.hom ≫ e.inv.hom.hom).left :=
    congrArg (fun h ↦ h.hom.hom.left) ((hopfSpec (.of k)).map_preimage (φ ≫ e.inv))
  have h : u.left ≫ v'.left = Spec.map r := by
    rw [hs]
    change (u ≫ v ≫ e.inv.hom.hom).left = _
    rw [← Category.assoc, he]
  have hres : ((Scheme.ΓSpecIso (.of B)).inv ≫ v'.left.appTop) ≫
      u.left.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom = r := by
    rw [Category.assoc, ← Category.assoc v'.left.appTop, ← Scheme.Hom.comp_appTop, h]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ (Scheme.ΓSpecIso _).hom) (Scheme.ΓSpecIso_inv_naturality r).symm
  have extends_ψ (b : B) : ∃ z, evaluation u.left z = ψ b :=
    ⟨((Scheme.ΓSpecIso (.of B)).inv ≫ v'.left.appTop) b, congrArg (fun g ↦ g b) hres⟩
  refine ⟨B, inferInstanceAs (IsCocomm (CommRingCat.of k) B),
    inferInstanceAs (Module.Finite (CommRingCat.of k) B), ψ, extends_ψ, ?_⟩
  intro ht
  apply hn
  apply (cancel_mono e.inv.hom.hom).mp
  rw [one_comp]
  apply Over.OverMorphism.ext
  rw [← hs]
  let ε := CommRingCat.ofHom (counitAlgHom k B).toRingHom
  let unitMap := CommRingCat.ofHom (algebraMap k A)
  have hr : r = ε ≫ unitMap := CommRingCat.hom_ext (RingHom.ext ht)
  rw [hr, Spec.map_comp]
  rfl
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
