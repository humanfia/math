import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K]
/-- A rational point of a scheme over a field is determined by its image point. -/
theorem section_point_injective (X : Over (Spec (.of K))) :
    Function.Injective (fun s : Over.mk (𝟙 (Spec (.of K))) ⟶ X =>
      s.left (IsLocalRing.closedPoint K)) := by
  intro s t h
  apply Over.OverMorphism.ext
  let source := Spec (.of K)
  let e := Scheme.SpecToEquivOfField K X.left
  have factor (r : Over.mk (𝟙 source) ⟶ X) :
      Spec.map (e r.left).2 ≫ X.left.fromSpecResidueField (e r.left).1 ≫ X.hom = 𝟙 source := by
    rw [← Category.assoc]
    change e.symm (e r.left) ≫ X.hom = _
    rw [e.symm_apply_apply]
    exact r.w
  have hs := factor s
  have ht := factor t
  apply e.injective
  change (e s.left).1 = (e t.left).1 at h
  generalize e s.left = s' at h hs ⊢
  generalize e t.left = t' at h ht ⊢
  obtain ⟨x, i⟩ := s'
  obtain ⟨y, j⟩ := t'
  change x = y at h
  subst y
  let b := Spec.preimage (X.left.fromSpecResidueField x ≫ X.hom)
  have splits (k : X.left.residueField x ⟶ .of K)
      (hk : Spec.map k ≫ X.left.fromSpecResidueField x ≫ X.hom = 𝟙 source) :
      b ≫ k = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    simpa [b, Spec.map_comp] using hk
  have hbi := splits i hs
  have hbj := splits j ht
  have hiMono : Mono i := ConcreteCategory.mono_of_injective _ i.hom.injective
  have hib : i ≫ b = 𝟙 _ := (cancel_mono i).mp (by simp [hbi])
  have hij : i = j := by calc
    i = i ≫ b ≫ j := by rw [hbj, Category.comp_id]
    _ = j := by rw [← Category.assoc, hib, Category.id_comp]
  cases hij
  rfl
/-- In particular, a finite isogeny to a group with finitely many rational points
has source with finitely many rational points. -/
theorem finite_sections_of_quasiFinite {X Y : Over (Spec (.of K))} (f : X ⟶ Y)
    [QuasiCompact f.left] [LocallyQuasiFinite f.left]
    [Finite (Over.mk (𝟙 (Spec (.of K))) ⟶ Y)] :
    Finite (Over.mk (𝟙 (Spec (.of K))) ⟶ X) := by
  let y : (Over.mk (𝟙 (Spec (.of K))) ⟶ Y) → Y.left :=
    fun s => s.left (IsLocalRing.closedPoint K)
  have h : (f.left ⁻¹' Set.range y).Finite :=
    (Set.finite_range y).preimage' (fun b _ => f.left.finite_preimage_singleton b)
  have := h.to_subtype
  let lift (s : Over.mk (𝟙 (Spec (.of K))) ⟶ X) : f.left ⁻¹' Set.range y :=
    ⟨s.left (IsLocalRing.closedPoint K), ⟨s ≫ f, rfl⟩⟩
  exact Finite.of_injective lift fun s t eq => section_point_injective X (congrArg Subtype.val eq)
/-- Sections over a field-valued base point are sections of the pulled-back scheme. -/
noncomputable def fiberSectionEquiv {S : Scheme.{u}} (g : Spec (.of K) ⟶ S) (X : Over S) :
    (Over.mk g ⟶ X) ≃ (Over.mk (𝟙 (Spec (.of K))) ⟶ (Over.pullback g).obj X) := by
  let e : (Over.map g).obj (Over.mk (𝟙 _)) ≅ Over.mk g :=
    Over.isoMk (Iso.refl _) (by simp)
  exact (e.homCongr (Iso.refl X)).symm.trans ((Over.mapPullbackAdj g).homEquiv _ X)
/-- Finiteness of rational points survives replacing a quotient by a model
whose generic fiber has a finite map to the original quotient. -/
theorem finite_points_of_finite_generic_map {S : Scheme.{u}} (g : Spec (.of K) ⟶ S)
    (A : Over S) {B : Over (Spec (.of K))} (f : (Over.pullback g).obj A ⟶ B)
    [IsFinite f.left] [Finite (Over.mk (𝟙 (Spec (.of K))) ⟶ B)] :
    Finite (Over.mk g ⟶ A) := by
  have := finite_sections_of_quasiFinite f
  exact Finite.of_equiv _ (fiberSectionEquiv g A).symm
end Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
