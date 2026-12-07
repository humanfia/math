import Mathlib
import Submission.Lib.PrimeChartGenericFiber
import Submission.Obl.Mazur__proper_generic_graph_model_at_five
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.Dominant
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
/-! Adapted from o034/x0137, commit 4a24677, SubgroupImage.lean.
Recovering a closed abelian subvariety from its geometric points. -/
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
universe u v
/-- A subobject closed under the three operations of a commutative group
object inherits a commutative group structure. -/
theorem grpObj_of_operations {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D]
    {G H : D} [GrpObj G] [IsCommMonObj G] (m : H ⟶ G) [Mono m]
    (e : 𝟙_ D ⟶ H) (o : H ⊗ H ⟶ H) (v : H ⟶ H)
    (he : e ≫ m = η[G]) (ho : o ≫ m = (fst H H ≫ m) * (snd H H ≫ m))
    (hv : v ≫ m = m⁻¹) :
    ∃ _ : GrpObj H, IsCommMonObj H ∧ IsMonHom m := by
  have unit_comp {W : D} (f : W ⟶ 𝟙_ D) : f ≫ η[G] = 1 := by
    rw [isTerminalTensorUnit.hom_ext f (toUnit W)]
    rfl
  let g : GrpObj H := {
    one := e
    mul := o
    inv := v
    one_mul := by
      apply (cancel_mono m).mp
      simp [Category.assoc, ho, comp_mul, he, unit_comp, leftUnitor_hom]
    mul_one := by
      apply (cancel_mono m).mp
      simp [Category.assoc, ho, comp_mul, he, unit_comp, rightUnitor_hom]
    mul_assoc := by
      apply (cancel_mono m).mp
      simp [Category.assoc, ho, comp_mul, _root_.mul_assoc]
    left_inv := by
      apply (cancel_mono m).mp
      simp [Category.assoc, ho, comp_mul, hv, he, unit_comp]
    right_inv := by
      apply (cancel_mono m).mp
      simp [Category.assoc, ho, comp_mul, hv, he, unit_comp] }
  let := g
  refine ⟨g, ⟨?_⟩, ⟨he, ?_⟩⟩
  · change (β_ H H).hom ≫ o = o
    apply (cancel_mono m).mp
    simp [Category.assoc, ho, comp_mul, _root_.mul_comm]
  · change o ≫ m = (m ⊗ₘ m) ≫ μ[G]
    rw [ho, MonObj.mul_eq_mul, comp_mul]
    simp
variable {k : Type u} [Field k] {X Y Z : Over (Spec (.of k))}
/-- A map from a reduced variety factors through a closed subscheme when its
values on geometric points factor through it. -/
theorem factor_closed_of_geometric_points (m : Y ⟶ Z) [IsClosedImmersion m.left]
    (f : X ⟶ Z) [IsReduced X.left] [LocallyOfFiniteType X.hom]
    (h : ∀ x : Points X, ∃ y : Points Y, y ≫ m = x ≫ f) :
    ∃ g : X ⟶ Y, g ≫ m = f := by
  let P := pullback m.left f.left
  let t : P ⟶ X.left := pullback.snd _ _
  have : IsClosedImmersion t := inferInstanceAs (IsClosedImmersion (pullback.snd _ _))
  have : Surjective t := by
    constructor
    intro x
    by_contra hx
    let U : X.left.Opens := ⟨(Set.range t)ᶜ, t.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    obtain ⟨w, hw⟩ := Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations.geometric_point_in_open
      U (show (U : Set X.left).Nonempty from ⟨x, hx⟩)
    obtain ⟨y, hy⟩ := h w
    let l := pullback.lift y.left w.left (congrArg Over.Hom.left hy)
    exact hw ⟨l (IsLocalRing.closedPoint (AlgebraicClosure k)),
      congr($(pullback.lift_snd y.left w.left (congrArg Over.Hom.left hy)) (IsLocalRing.closedPoint _))⟩
  have := isIso_of_isClosedImmersion_of_surjective t
  let g := inv t ≫ pullback.fst m.left f.left
  have hg : g ≫ m.left = f.left := by simp [g, pullback.condition, t]
  exact ⟨Over.homMk g (by rw [← m.w, ← Category.assoc, hg, f.w]), Over.OverMorphism.ext hg⟩
/-- A closed, geometrically integral subvariety of an abelian variety whose
geometric points form a subgroup is a smooth commutative group variety. -/
theorem grpObj_closed_of_points {D : Over (Spec (.of k))} (A : AbelianScheme (Spec (.of k)))
    (m : D ⟶ A.group.X) [IsClosedImmersion m.left] [GeometricallyIntegral D.hom]
    (H : Subgroup (Points A.group.X)) (hH : Set.range (fun z : Points D ↦ z ≫ m) = H) :
    ∃ _ : GrpObj D, IsCommMonObj D ∧ IsMonHom m ∧ Smooth D.hom := by
  have := A.proper
  have := A.commutative
  have : IsProper D.hom := m.w ▸ inferInstanceAs (IsProper (m.left ≫ A.group.X.hom))
  have : IsIntegral D.left := GeometricallyIntegral.isIntegral_of_subsingleton D.hom
  have := LocallyOfFiniteType.isLocallyNoetherian D.hom
  have : LocallyOfFiniteType (𝟙_ (Over (Spec (.of k)))).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 _))
  have : IsReduced (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec (.of k)))
  have : IsReduced (D ⊗ D).left := inferInstanceAs (IsReduced (pullback D.hom D.hom))
  have : LocallyOfFiniteType (D ⊗ D).hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst D.hom D.hom ≫ D.hom))
  have inc (z : Points D) : z ≫ m ∈ H := by
    change z ≫ m ∈ (H : Set _)
    rw [← hH]
    exact ⟨z, rfl⟩
  have surj {z : Points A.group.X} (hz : z ∈ H) : ∃ y : Points D, y ≫ m = z := by
    change z ∈ Set.range _
    rwa [hH]
  obtain ⟨e, he⟩ := factor_closed_of_geometric_points m η[A.group.X] (by
    intro x
    apply surj
    rw [isTerminalTensorUnit.hom_ext x (toUnit _)]
    exact H.one_mem)
  obtain ⟨v, hv⟩ := factor_closed_of_geometric_points m m⁻¹ (by
    intro x
    apply surj
    rw [comp_inv]
    exact H.inv_mem (inc x))
  obtain ⟨o, ho⟩ := factor_closed_of_geometric_points m ((fst D D ≫ m) * (snd D D ≫ m)) (by
    intro x
    apply surj
    rw [comp_mul, ← Category.assoc, ← Category.assoc]
    exact H.mul_mem (inc _) (inc _))
  have : Mono m := Over.mono_of_mono_left m
  obtain ⟨g, hc, hm⟩ := grpObj_of_operations m e o v he ho hv
  let _ : GrpObj (Over.mk D.hom) := g
  exact ⟨g, hc, hm, smooth_of_grpObj D.hom⟩
/-- A proper family in an abelian variety whose geometric values form a
subgroup has an abelian variety as its scheme-theoretic image. Every geometric
point of the image lifts to the parameter variety. -/
theorem exists_abelian_image_of_proper_family (A : AbelianScheme (Spec (.of k)))
    {V : Over (Spec (.of k))} [IsProper V.hom] [GeometricallyIntegral V.hom]
    (q : V ⟶ A.group.X) (H : Subgroup (Points A.group.X))
    (hH : Set.range (fun w : Points V ↦ w ≫ q) = H) :
    ∃ (B : AbelianScheme (Spec (.of k))) (m : B.group.X ⟶ A.group.X) (v : V ⟶ B.group.X),
      IsMonHom m ∧ IsClosedImmersion m.left ∧ v ≫ m = q ∧
      Function.Surjective (fun z : Points V ↦ z ≫ v) ∧ Set.range (fun z : Points B.group.X ↦ z ≫ m) = H := by
  have := A.proper
  have : IsProper (q.left ≫ A.group.X.hom) := q.w ▸ ‹IsProper V.hom›
  have : IsProper q.left := IsProper.of_comp _ A.group.X.hom
  let D : Over (Spec (.of k)) := Over.mk (q.left.imageι ≫ A.group.X.hom)
  let m : D ⟶ A.group.X := Over.homMk q.left.imageι
  let v : V ⟶ D := Over.homMk q.left.toImage (q.left.toImage_imageι_assoc _ |>.trans q.w)
  have hv : v ≫ m = q := Over.OverMorphism.ext q.left.toImage_imageι
  have : IsClosedImmersion m.left := inferInstanceAs (IsClosedImmersion q.left.imageι)
  have : IsProper D.hom := inferInstanceAs (IsProper (q.left.imageι ≫ A.group.X.hom))
  have : IsProper (v.left ≫ D.hom) := v.w ▸ ‹IsProper V.hom›
  have : IsProper v.left := IsProper.of_comp _ D.hom
  have : IsSchemeTheoreticallyDominant v.left :=
    Submission.Obl.Mazur__proper_generic_graph_model_at_five.schematicallyDominant_toImage q.left
  have : Surjective v.left := surjective_of_isDominant_of_isClosed_range _ v.left.isClosedMap.isClosed_range
  have hsurj := Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective v (geometricPoint k)
  have hd : GeometricallyIntegral D.hom := Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense v
  have hD : Set.range (fun z : Points D ↦ z ≫ m) = H := by
    rw [← hH]
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj z
      exact ⟨x, (Category.assoc x v m |>.trans (congrArg (x ≫ ·) hv)).symm⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x ≫ v, (Category.assoc x v m).trans (congrArg (x ≫ ·) hv)⟩
  obtain ⟨g, hc, hm, hs⟩ := grpObj_closed_of_points A m H hD
  have hconn : GeometricallyConnected D.hom := by
    constructor
    intro L _ y Z l r H
    have := hd.geometrically_isIntegral y l r H
    infer_instance
  let B : AbelianScheme (Spec (.of k)) := ⟨⟨D⟩, hs, ‹_›, hconn, hc⟩
  exact ⟨B, m, v, hm, ‹_›, hv, hsurj, hD⟩
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
