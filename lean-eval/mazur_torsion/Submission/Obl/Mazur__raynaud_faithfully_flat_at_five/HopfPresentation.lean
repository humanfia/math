import Mathlib
import Mathlib.AlgebraicGeometry.Group.Affine
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory Opposite
universe u
private lemma cocomm_of_comm_spec (R : CommRingCat.{u}) (A : CommHopfAlgCat R)
    [IsCommMonObj ((hopfSpec R).obj (op A)).X] : Coalgebra.IsCocomm R A := by
  let X := op (CommAlgCat.of R A)
  let F := algSpec R
  have hcomm : (β_ X X).hom ≫ μ[X] = μ[X] := by
    apply F.map_injective
    rw [F.map_comp, ← cancel_epi (Functor.LaxMonoidal.μ F X X), Functor.LaxBraided.braided_assoc]
    exact IsCommMonObj.mul_comm ((hopfSpec R).obj (op A)).X
  constructor
  ext x
  exact congrArg (fun f : X ⊗ X ⟶ X ↦ f.unop.hom x) hcomm
set_option backward.isDefEq.respectTransparency false in
/-- Choose a Hopf algebra presentation of a finite flat commutative group scheme,
retaining cocommutativity and the finiteness and flatness of its coordinates. -/
theorem exists_hopf_model (R : CommRingCat.{u}) (G : Grp (Over (Spec R)))
    [IsCommMonObj G.X] [IsFinite G.X.hom] [Flat G.X.hom] :
    ∃ A : CommHopfAlgCat.{u} R, Coalgebra.IsCocomm R A ∧ Module.Finite R A ∧ Module.Flat R A ∧
      Nonempty ((hopfSpec R).obj (op A) ≅ G) := by
  have h := (essImage_hopfSpec (R := R) (G := G)).mpr (isAffine_of_isAffineHom G.X.hom)
  obtain ⟨A, ⟨e⟩⟩ := h
  let t := (Grp.forget (Over (Spec R))).mapIso e
  have : IsCommMonObj ((hopfSpec R).obj A).X := by
    constructor
    apply (cancel_mono t.hom).mp
    change (β_ _ _).hom ≫ μ ≫ e.hom.hom.hom = μ ≫ e.hom.hom.hom
    rw [IsMonHom.mul_hom e.hom.hom.hom, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm G.X]
  have w : Spec.map (CommRingCat.ofHom (algebraMap R A.unop)) = t.hom.left ≫ G.X.hom := t.hom.w.symm
  refine ⟨A.unop, cocomm_of_comm_spec R A.unop, ?_, ?_, ⟨e⟩⟩
  · apply RingHom.finite_algebraMap.mp
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R A.unop))).mp
    rw [w]
    infer_instance
  · apply RingHom.flat_algebraMap_iff.mp
    apply (Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap R A.unop))).mp
    rw [w]
    infer_instance
private theorem injective_of_dominant_spec {B A : CommRingCat.{u}} (f : B ⟶ A)
    [IsSchemeTheoreticallyDominant (Spec.map f)] : Function.Injective f.hom := by
  have heq : f = (Scheme.ΓSpecIso B).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso A).hom := by simp
  rw [heq]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).injective.comp
    (((Spec.map f).app_injective ⊤).comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).injective)
set_option backward.isDefEq.respectTransparency false in
/-- It suffices to check flatness of injective maps of the coordinate Hopf
algebras. Full faithfulness of Hopf Spec transports the particular group map. -/
theorem flat_of_hopf_model (R : CommRingCat.{u}) (G H : Grp (Over (Spec R))) (u : G ⟶ H)
    [IsCommMonObj G.X] [IsCommMonObj H.X]
    [IsFinite G.X.hom] [Flat G.X.hom] [IsFinite H.X.hom] [Flat H.X.hom]
    [IsSchemeTheoreticallyDominant u.hom.hom.left]
    (flat_hopf : ∀ (B A : CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R B]
      [Coalgebra.IsCocomm R A] [Module.Finite R B] [Module.Flat R B] [Module.Finite R A]
      [Module.Flat R A] (φ : BialgHom R B A), Function.Injective φ → φ.toAlgHom.toRingHom.Flat) :
    Flat u.hom.hom.left := by
  obtain ⟨A, _, _, _, ⟨a⟩⟩ := exists_hopf_model R G
  obtain ⟨B, _, _, _, ⟨b⟩⟩ := exists_hopf_model R H
  let f := (hopfSpec R).preimage (a.hom ≫ u ≫ b.inv)
  let φ := f.unop.hom
  let g := Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom)
  let F := Grp.forget (Over (Spec R)) ⋙ Over.forget (Spec R)
  have heq : g = (F.mapIso a).hom ≫ F.map u ≫ (F.mapIso b).inv :=
    congrArg F.map ((hopfSpec R).map_preimage _)
  have : IsSchemeTheoreticallyDominant (F.map u) := ‹IsSchemeTheoreticallyDominant u.hom.hom.left›
  have : IsSchemeTheoreticallyDominant g := by rw [heq]; infer_instance
  have hφ : Function.Injective φ := injective_of_dominant_spec (CommRingCat.ofHom φ.toAlgHom.toRingHom)
  have hg : Flat g := Flat.SpecMap_iff.mpr (flat_hopf B A φ hφ)
  rw [heq, MorphismProperty.cancel_left_of_respectsIso (@Flat.{u}) _ _,
    MorphismProperty.cancel_right_of_respectsIso (@Flat.{u}) _ _] at hg
  exact hg
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
