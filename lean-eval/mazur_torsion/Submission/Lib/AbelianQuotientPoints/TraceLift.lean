import Submission.Lib.HeckeChartTrace.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Finite
namespace Submission.Lib.AbelianQuotientPoints
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.HeckeChartTrace
universe u
private theorem finite_extension_lift {X Y : Scheme.{u}} (h : X ⟶ Y)
    [Surjective h] [LocallyOfFiniteType h] {F : Type u} [Field F] (b : Spec (.of F) ⟶ Y) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (a : Spec (.of E) ⟶ X), a ≫ h = Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ b := by
  let W := pullback h b
  let π := pullback.snd h b
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace π
  have : Nonempty W := π.surjective.nonempty
  obtain ⟨w, _, hw⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := W))
    isClosed_univ.isLocallyClosed
  have := isClosed_singleton_iff_isClosedImmersion.mp hw
  let L := W.residueField w
  let ψ := Spec.preimage (W.fromSpecResidueField w ≫ π)
  let : Algebra F L := ψ.hom.toAlgebra
  have hfin : IsFinite (W.fromSpecResidueField w ≫ π) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : Module.Finite F L := by
    change ψ.hom.Finite
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  refine ⟨L, inferInstance, inferInstance, this, W.fromSpecResidueField w ≫ pullback.fst h b, ?_⟩
  change _ = Spec.map ψ ≫ b
  rw [Category.assoc, pullback.condition, Spec.map_preimage, Category.assoc]
/-- For any point of the target over a characteristic-zero field, a positive
power lies in the image over the same field. -/
theorem exists_pow_lift {S : Scheme.{u}} {A B : Over S}
    [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
    (h : A ⟶ B) [IsMonHom h] [Surjective h.left] [LocallyOfFiniteType h.left]
    {F : Type u} [Field F] [CharZero F] (s : Spec (.of F) ⟶ S) (b : Over.mk s ⟶ B) :
    ∃ (n : ℕ) (_ : 0 < n) (a : Over.mk s ⟶ A), a ≫ h = b ^ n := by
  classical
  obtain ⟨E, _, _, _, x, hx⟩ := finite_extension_lift h.left b.left
  let L := AlgebraicClosure F
  let I := E →ₐ[F] L
  have : Fintype I := Fintype.ofFinite I
  have : Nonempty I := ⟨IsAlgClosed.lift⟩
  let point (i : I) : geometricDomain s L ⟶ A := Over.homMk
    (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ x) (by
      rw [Category.assoc, ← h.w, ← Category.assoc x, hx, Category.assoc, b.w,
        ← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun v ↦ Spec.map v ≫ s)
        (CommRingCat.hom_ext (RingHom.ext i.commutes)))
  have equivariant (σ : L ≃ₐ[F] L) :
      ∃ perm : Equiv.Perm I, ∀ i, conjugation s σ ≫ point i = point (perm i) := by
    refine ⟨AlgEquiv.arrowCongr AlgEquiv.refl σ, fun i ↦ Over.OverMorphism.ext ?_⟩
    change Spec.map _ ≫ Spec.map _ ≫ x = Spec.map _ ≫ x
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  obtain ⟨a, ha, _⟩ := existsUnique_trace s A point equivariant
  have im (i : I) : point i ≫ h = extensionMap s L ≫ b := by
    apply Over.OverMorphism.ext
    change (Spec.map _ ≫ x) ≫ h.left = Spec.map _ ≫ b.left
    rw [Category.assoc, hx, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun v ↦ Spec.map v ≫ b.left)
      (CommRingCat.hom_ext (RingHom.ext i.commutes))
  refine ⟨Fintype.card I, Fintype.card_pos, a, ?_⟩
  have ⟨_, _, unique⟩ := existsUnique_trace s B (fun _ : I ↦ extensionMap s L ≫ b)
    (fun σ ↦ ⟨Equiv.refl _, fun i ↦ by
      apply Over.OverMorphism.ext
      change Spec.map _ ≫ Spec.map _ ≫ b.left = Spec.map _ ≫ b.left
      rw [← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun v ↦ Spec.map v ≫ b.left)
        (CommRingCat.hom_ext (RingHom.ext σ.commutes))⟩)
  apply (unique _ ?_).trans (unique _ ?_).symm
  · rw [← Category.assoc, ha]
    let post : (geometricDomain s L ⟶ A) →* (geometricDomain s L ⟶ B) :=
      IsMonHom.monoidHom h _
    change post (∏ i, point i) = _
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ im i)
  · simp only [comp_pow, Finset.prod_const, Finset.card_univ]
end Submission.Lib.AbelianQuotientPoints
