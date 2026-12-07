import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
namespace Submission.Lib.AbelianQuotientPoints
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {k : Type u} [Field k]
/-- Over any field, a rational point is determined by its image point in the scheme. -/
theorem rationalPoint_injective (X : Over (Spec (.of k))) :
    Function.Injective (fun s : Over.mk (𝟙 (Spec (.of k))) ⟶ X ↦
      s.left (IsLocalRing.closedPoint k)) := by
  intro s t e
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ e
  have := isClosedImmersion_of_comp_eq_id X.hom t.left t.w
  have : Subsingleton (Over.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have : IsReduced (Over.mk (𝟙 (Spec (.of k)))).left := inferInstanceAs (IsReduced (Spec (.of k)))
  let π := pullback.fst s.left t.left
  have : Surjective π := ⟨fun x ↦ ⟨z, Subsingleton.elim _ x⟩⟩
  have : IsIso π := isIso_of_isClosedImmersion_of_surjective π
  have hst := pullback.condition (f := s.left) (g := t.left)
  have h : π = pullback.snd s.left t.left := by
    calc
      π = π ≫ (s.left ≫ X.hom) := (Category.comp_id π).symm.trans
        (congrArg (π ≫ ·) s.w.symm)
      _ = pullback.snd s.left t.left ≫ t.left ≫ X.hom := by
        dsimp only [π]
        rw [← Category.assoc, hst, Category.assoc]
      _ = _ := (congrArg (pullback.snd s.left t.left ≫ ·) t.w).trans (Category.comp_id _)
  exact Over.OverMorphism.ext ((cancel_epi π).mp (hst.trans (congrArg (· ≫ t.left) h.symm)))
/-- A quasi-compact locally quasi-finite morphism has finite fibers on rational points.
In particular, if the target has finitely many rational points, so does the source. -/
theorem finite_rationalPoints_of_quasiFinite {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    [LocallyQuasiFinite f.left] [QuasiCompact f.left]
    [Finite (Over.mk (𝟙 (Spec (.of k))) ⟶ Y)] :
    Finite (Over.mk (𝟙 (Spec (.of k))) ⟶ X) := by
  let pt := IsLocalRing.closedPoint k
  let target := Set.range (fun s : Over.mk (𝟙 (Spec (.of k))) ⟶ Y ↦ s.left pt)
  have hf : (f.left ⁻¹' target).Finite := f.left.finite_preimage (Set.finite_range _)
  have := hf.to_subtype
  apply Finite.of_injective (β := ↥(f.left ⁻¹' target))
    (fun s ↦ ⟨s.left pt, s ≫ f, rfl⟩)
  intro s t e
  exact rationalPoint_injective X (congrArg Subtype.val e)
end Submission.Lib.AbelianQuotientPoints
