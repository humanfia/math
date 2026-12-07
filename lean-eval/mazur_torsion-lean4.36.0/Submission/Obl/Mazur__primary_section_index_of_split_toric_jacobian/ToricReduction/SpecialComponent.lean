-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, SpecialComponent.
import Submission.Lib.AbelianTorsionPoints
import Submission.Lib.AbelianQuotientPoints.PointFiniteness
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory IsLocalRing
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B : Over (Spec (.of k))}
/-- A geometric point in the image of a locally finite type morphism lifts
over the same algebraically closed field. -/
theorem lift_of_geometric_center_in_image (f : A ⟶ B) [LocallyOfFiniteType f.left]
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ B)
    (hy : y.left (closedPoint k) ∈ Set.range f.left) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ A, x ≫ f = y := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := y.left) a (closedPoint k) ha
  let π := pullback.snd f.left y.left
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have : Surjective π := ⟨fun z ↦ ⟨w, Subsingleton.elim _ z⟩⟩
  let g : Over.mk π ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk π
  have : Surjective g.left := inferInstanceAs (Surjective π)
  have : LocallyOfFiniteType g.left := inferInstanceAs (LocallyOfFiniteType (pullback.snd f.left y.left))
  obtain ⟨v, hv⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective g
    (𝟙 _) (𝟙 (Over.mk (𝟙 (Spec (.of k)))))
  have hπ : v.left ≫ π = 𝟙 _ := congrArg Over.Hom.left hv
  have he : (v.left ≫ pullback.fst f.left y.left) ≫ f.left = y.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hπ, Category.id_comp]
  refine ⟨Over.homMk (v.left ≫ pullback.fst f.left y.left) ?_, Over.OverMorphism.ext he⟩
  rw [← f.w, ← Category.assoc, he, y.w]
abbrev geomCenter {X : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) := x.left (closedPoint k)
private theorem closed_point_section (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    ∃ s : 𝟙_ (Over (Spec (.of k))) ⟶ X, geomCenter s = x :=
  ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp ..), pointOfClosedPoint_apply ..⟩
omit [IsAlgClosed k] in
theorem translate_point_comp [GrpObj B] (a b : 𝟙_ (Over (Spec (.of k))) ⟶ B) :
    a ≫ (GrpObj.mulRight b).hom = a*b := by
  change a ≫ lift (𝟙 B) (toUnit B ≫ b) ≫ μ[B] = _
  rw [comp_lift_assoc]
  simp only [Category.comp_id, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  rfl
/-- An open subset of a finite-type group whose geometric points form a
subgroup is also closed. Translation at a closed boundary point would
produce an intersection with a disjoint coset. -/
theorem isClopen_of_open_subgroup_points [GrpObj B] [LocallyOfFiniteType B.hom]
    (U : Set B.left) (hU : IsOpen U) (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ B))
    (hH : ∀ b, geomCenter b ∈ U ↔ b ∈ H) : IsClopen U := by
  have := LocallyOfFiniteType.jacobsonSpace B.hom
  suffices hcl : closure U ⊆ U from ⟨closure_eq_iff_isClosed.mp (le_antisymm hcl subset_closure), hU⟩
  by_contra hn
  have hne : (closure U \ U).Nonempty := Set.not_subset.mp hn
  obtain ⟨z, ⟨hz, hz'⟩, hzc⟩ := nonempty_inter_closedPoints hne (isClosed_closure.sdiff hU).isLocallyClosed
  obtain ⟨b, hb⟩ := closed_point_section B z hzc
  let τ := (GrpObj.mulRight b⁻¹).hom
  have hW : IsOpen (τ.left ⁻¹' U) := hU.preimage τ.left.continuous
  have hzW : z ∈ τ.left ⁻¹' U := by
    rw [← hb]
    change geomCenter (b ≫ τ) ∈ U
    rw [translate_point_comp, mul_inv_cancel]
    exact (hH _).mpr H.one_mem
  have hmeet := mem_closure_iff.mp hz (τ.left ⁻¹' U) hW hzW
  obtain ⟨t, ⟨htW, htU⟩, htc⟩ := nonempty_inter_closedPoints hmeet (hW.inter hU).isLocallyClosed
  obtain ⟨a, ha⟩ := closed_point_section B t htc
  have haH := (hH a).mp (ha.symm ▸ htU)
  have hbH := (hH (a ≫ τ)).mp (show τ.left (geomCenter a) ∈ U by rwa [ha])
  rw [translate_point_comp] at hbH
  have h : (a*b⁻¹)⁻¹*a = b := by group
  exact hz' (hb ▸ (hH _).mpr (h ▸ H.mul_mem (H.inv_mem hbH) haH))
/-- A smooth homomorphism with target locally of finite type over an
algebraically closed field has open and closed image. -/
theorem isClopen_range_of_smooth_groupHom [GrpObj A] [GrpObj B] [LocallyOfFiniteType B.hom]
    (f : A ⟶ B) [IsMonHom f] [Smooth f.left] : IsClopen (Set.range f.left) := by
  apply isClopen_of_open_subgroup_points (Set.range f.left) f.left.isOpenMap.isOpen_range
    (IsMonHom.monoidHom f (𝟙_ _)).range
  intro b
  exact ⟨lift_of_geometric_center_in_image f b, fun ⟨a,ha⟩ => ⟨geomCenter a, congrArg geomCenter ha⟩⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
