import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.ModelLifting
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.Dominant
import Submission.Lib.DominantDivisorFamily
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese
universe u
set_option backward.isDefEq.respectTransparency false
noncomputable section
theorem geometricallyIntegral_tensor {S : Scheme.{u}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom]
    [GeometricallyIntegral X.hom] [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral (X ⊗ Y).hom := by
  have := geometricallyReduced_tensor X Y
  have : GeometricallyIrreducible (X ⊗ Y).hom := by
    rw [Over.tensorObj_hom]
    apply GeometricallyIrreducible.comp
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
/-- Any tuple of geometric points occurs on the generic fiber of a smooth proper
integral parameter scheme over the original base. -/
theorem exists_integral_tuple {S : Scheme.{u}} {K : Type u} [Field K] (i : Spec (.of K) ⟶ S)
    (C : Over S) [Smooth C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom] (n : ℕ) :
    ∃ (W : Over S) (_ : Smooth W.hom) (_ : IsProper W.hom) (_ : GeometricallyIntegral W.hom)
      (p : Fin n → (W ⟶ C)), ∀ z : Fin n → Points ((Over.pullback i).obj C),
        ∃ w : Points ((Over.pullback i).obj W), ∀ j, w ≫ (Over.pullback i).map (p j) = z j := by
  let F := Over.pullback i
  induction n with
  | zero =>
    have ht : GeometricallyIntegral (𝟙 S) := by
      constructor
      intro L _ f Z fst snd h
      have := h.isIso_snd_of_isIso
      exact IsIntegral.of_isIso (inv snd)
    refine ⟨𝟙_ _, inferInstanceAs (Smooth (𝟙 S)), inferInstanceAs (IsProper (𝟙 S)), ht,
      Fin.elim0, fun _ ↦ ⟨toUnit _ ≫ Functor.LaxMonoidal.ε F, fun j ↦ j.elim0⟩⟩
  | succ n ih =>
    obtain ⟨W, hs, hp, hg, p, h⟩ := ih
    have hsm : Smooth (W ⊗ C).hom := by rw [Over.tensorObj_hom]; infer_instance
    have hpr : IsProper (W ⊗ C).hom := by rw [Over.tensorObj_hom]; infer_instance
    let t : Fin (n+1) → (W ⊗ C ⟶ C) := Fin.cases (snd W C) (fun j : Fin n ↦ fst W C ≫ p j)
    refine ⟨W ⊗ C, hsm, hpr, geometricallyIntegral_tensor W C, t, fun z ↦ ?_⟩
    obtain ⟨w, hw⟩ := h fun j ↦ z j.succ
    refine ⟨lift w (z 0) ≫ Functor.LaxMonoidal.μ F W C, Fin.cases ?_ (fun j ↦ ?_)⟩
    · change (lift w (z 0) ≫ Functor.LaxMonoidal.μ F W C) ≫ F.map (snd W C) = _
      simp only [Category.assoc, Functor.Monoidal.μ_snd]
      exact lift_snd ..
    · change (lift w (z 0) ≫ Functor.LaxMonoidal.μ F W C) ≫ F.map (fst W C ≫ p j) = _
      simp [Functor.map_comp, ← hw j, F]
/-- A surjection on algebraic-closure-valued points is dominant on the underlying schemes. -/
theorem dominant_of_onto_points {K : Type u} [Field K] {X Y : Over (Spec (.of K))}
    [LocallyOfFiniteType Y.hom] (q : X ⟶ Y) (hq : Function.Surjective (fun z : Points X ↦ z ≫ q)) :
    IsDominant q.left := by
  constructor
  intro y
  rw [mem_closure_iff]
  intro U hU hy
  obtain ⟨z, hz⟩ := Mazur__abelian_hom_of_geometric_divisor_relations.geometric_point_in_open
    (Y := Y) (⟨U, hU⟩ : Y.left.Opens) ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := hq z
  exact ⟨_, hz, ⟨_, rfl⟩⟩
/-- A bounded Abel sum that covers the generic subgroup makes its finite normalization
geometrically integral over the full base. -/
theorem FiniteModel.geometricallyIntegral_of_sum {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (A : AbelianScheme (Spec (.of R))) (P : AbelianScheme (Spec (.of K)))
    (m : P.group.X ⟶ (baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) A).group.X)
    [IsMonHom m] (M : FiniteModel (Spec.map (CommRingCat.ofHom (algebraMap R K))) m)
    {C : Over (Spec (.of R))} [Smooth C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (a : C ⟶ A.group.X)
    (b : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj C ⟶ P.group.X)
    (h : b ≫ m = (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map a)
    (n : ℕ) (hs : Function.Surjective (fun z : Points _ ↦ z ≫ Lib.AbelSum.sumMap P b n)) :
    GeometricallyIntegral M.N.hom := by
  classical
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := Over.pullback i
  have := P.smooth
  have := P.commutative
  have := A.proper
  have := A.commutative
  have := (baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) A).commutative
  have : IsCommMonObj (F.obj A.group.X) := (baseChange i A).commutative
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := fraction_away_uniformizer (K := K) hr
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization r
  obtain ⟨W, hsm, hpr, hgi, p, hp⟩ := exists_integral_tuple i C n
  let k := Pi.lift fun j ↦ F.map (p j)
  let s := k ≫ Lib.AbelSum.sumMap P b n
  let t := ∏ j, p j ≫ a
  have hst : s ≫ m = F.map t := by
    let x : (piObj (fun _ : Fin n ↦ F.obj C) ⟶ P.group.X) →* (F.obj W ⟶ P.group.X) :=
      ((yonedaGrp.obj P.group).map k.op).hom
    let v := IsMonHom.monoidHom m (F.obj W)
    change v (x (∏ j : Fin n, Pi.π (fun _ : Fin n ↦ F.obj C) j ≫ b)) =
      F.homMonoidHom (∏ j, p j ≫ a)
    rw [map_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    change (k ≫ Pi.π _ j ≫ b) ≫ m = F.map (p j ≫ a)
    simp only [k, Pi.lift_comp_π_assoc, Category.assoc, h, Functor.map_comp]
    rfl
  have honto : Function.Surjective (fun z : Points (F.obj W) ↦ z ≫ s) := by
    intro y
    obtain ⟨z, rfl⟩ := hs y
    obtain ⟨w, hw⟩ := hp fun j ↦ z ≫ Pi.π (fun _ : Fin n ↦ F.obj C) j
    have hwk : w ≫ k = z := by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, show k ≫ Pi.π _ j = F.map (p j) from Pi.lift_comp_π ..]
      exact hw j
    exact ⟨w, by change w ≫ k ≫ _ = _; rw [← Category.assoc, hwk]⟩
  have := dominant_of_onto_points s honto
  have := normalization_iso_of_geometricallyReduced (K := K) W.hom
  obtain ⟨q, -, hq⟩ := M.lift s t hst
  have hqdom : IsDominant (F.map q).left := by
    rw [show F.map q = s ≫ M.generic.hom from hq, Over.comp_left]
    infer_instance
  exact M.geometricallyIntegral_of_cover q
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
