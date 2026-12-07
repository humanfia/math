import Submission.Lib.CurvePicardDiagonal.UniversalClass
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal Submission.Lib.GeometricDivisors
noncomputable section
universe u
namespace PicardBaseChange
variable {S B : Scheme.{u}} (i : B ⟶ S) (C : Over S)
abbrev fiberIso (T : Over B) :
    (((Over.pullback i).obj C) ⊗ T).left ≅ (C ⊗ (Over.map i).obj T).left :=
  pullbackLeftPullbackSndIso C.hom i T.hom
abbrev points (T : Over B) : (T ⟶ (Over.pullback i).obj C) ≃ ((Over.map i).obj T ⟶ C) :=
  ((Over.mapPullbackAdj i).homEquiv T C).symm
theorem fiberIso_natural {T U : Over B} (g : T ⟶ U) :
    (((Over.pullback i).obj C) ◁ g).left ≫ (fiberIso i C U).hom =
      (fiberIso i C T).hom ≫ (C ◁ (Over.map i).map g).left := by
  apply pullback.hom_ext <;> simp [fiberIso, Over.whiskerLeft_left, pullback.map]
theorem fiberIso_mark (c : Over.mk (𝟙 _) ⟶ C) (T : Over B) :
    (RelativePicard.mark (pullSection i c) T).left ≫ (fiberIso i C T).hom =
      (RelativePicard.mark c ((Over.map i).obj T)).left := by
  apply pullback.hom_ext
  · simp [fiberIso, RelativePicard.mark, pullSection]
  · simp [fiberIso, RelativePicard.mark]
theorem fiberIso_point {k : Type u} [Field k] (t : Spec (.of k) ⟶ B)
    (x : Over.mk t ⟶ (Over.pullback i).obj C) :
    (fiberPointEquiv _ t x).val ≫ (fiberIso i C (Over.mk t)).hom =
      (fiberPointEquiv C (t ≫ i) (points i C _ x)).val := by
  apply pullback.hom_ext <;> simp [fiberPointEquiv, fiberIso]
  rfl
variable [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
local instance pbIntegral : GeometricallyIntegral ((Over.pullback i).obj C).hom :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom i))
local instance pbSmooth : SmoothOfRelativeDimension 1 ((Over.pullback i).obj C).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom i))
local instance pbProper : IsProper ((Over.pullback i).obj C).hom :=
  inferInstanceAs (IsProper (pullback.snd C.hom i))
variable [IsIntegral S] [IsLocallyNoetherian S] (c : Over.mk (𝟙 _) ⟶ C)
variable {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ B)
include c in
theorem pull_single (x : Over.mk t ⟶ (Over.pullback i).obj C) :
    Picard.pull (fiberIso i C (Over.mk t)).hom (fiberClass C (t ≫ i)
      (.ofAdd (Finsupp.single (points i C _ x) 1))) =
    fiberClass ((Over.pullback i).obj C) t (.ofAdd (Finsupp.single x 1)) := by
  let X := (Over.pullback i).obj C
  let Z := pullback X.hom t
  let y := points i C (Over.mk t) x
  let p := (fiberPointEquiv X t x).val
  let q := (fiberPointEquiv C (t ≫ i) y).val
  let e := fiberIso i C (Over.mk t)
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : IsIntegral (C ⊗ C).left := inferInstanceAs (IsIntegral (pullback C.hom C.hom))
  have : IsIntegral Z := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := X.hom)) _ _
  have : Smooth (pullback.snd X.hom t) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom t)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom t)
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (pullback.snd X.hom t) p
    (fiberPointEquiv X t x).property
  have : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id (pullback.snd C.hom (t ≫ i)) q
    (fiberPointEquiv C (t ≫ i) y).property
  obtain ⟨E, hE⟩ := exists_diagonalEquations c
  let h := pointClass_of_equations C E hE
  rw [← h k (t ≫ i) y, ← Picard.pull_comp_apply]
  let hd := dvr_curve_point (pullback.snd X.hom t)
  change Picard.pull _ E.lineClass = CurveDivisors.lineClass hd
    (.ofAdd ((Finsupp.domCongr (M := ℤ) (pointsEquiv X t)) (Finsupp.single x 1)))
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  apply pull_eq_pointClass (Z := Z) E _ _ hE p _ _ rfl hd
  rw [Scheme.IdealSheafData.comap_comp, ker_diagonal_on_fiber]
  change q.ker.comap e.hom = p.ker
  apply ker_comap_of_isPullback (g := 𝟙 _)
  apply IsPullback.of_vert_isIso
  exact ⟨(fiberIso_point i C t x).trans (Category.id_comp _).symm⟩
include c in
theorem pull_divisor (D : (Over.mk t ⟶ (Over.pullback i).obj C) →₀ ℤ) :
    Picard.pull (fiberIso i C (Over.mk t)).hom (fiberClass C (t ≫ i)
      (.ofAdd (Finsupp.domCongr (points i C _) D))) =
    fiberClass ((Over.pullback i).obj C) t (.ofAdd D) := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, ofAdd_zero, map_one, map_one]
    exact (map_one _).symm
  | add d e hd he => simp only [map_add, ofAdd_add, map_mul, hd, he]
  | single x n =>
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      ← Finsupp.smul_single_one (points i C _ x) n, ← Finsupp.smul_single_one x n]
    simp only [ofAdd_zsmul, map_zpow, pull_single i C c t x]
private theorem degree_reindex {α β : Type u} (e : α ≃ β) (D : α →₀ ℤ) :
    (Finsupp.liftAddHom fun _ : β => AddMonoidHom.id ℤ) ((Finsupp.domCongr e) D) =
    (Finsupp.liftAddHom fun _ : α => AddMonoidHom.id ℤ) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add d f hd hf => simp only [map_add, hd, hf]
  | single x n => rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
include c in
theorem pull_degreeZero_iff (l : Picard.Group (C ⊗ (Over.map i).obj (Over.mk t)).left) :
    Picard.pull (fiberIso i C (Over.mk t)).hom l ∈ degreeZeroClasses ((Over.pullback i).obj C) t ↔
    l ∈ degreeZeroClasses C (t ≫ i) := by
  let e := fiberIso i C (Over.mk t)
  let q := Finsupp.domCongr (M := ℤ) (points i C (Over.mk t))
  have hi : Function.Injective (Picard.pull e.hom) := by
    apply Function.LeftInverse.injective (g := Picard.pull e.inv)
    intro z
    rw [← Picard.pull_comp_apply, e.inv_hom_id, Picard.pull_id_apply]
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨.ofAdd (q d.toAdd), ?_, hi ((pull_divisor i C c t d.toAdd).trans he)⟩
    exact (degree_reindex (points i C _) d.toAdd).trans hd
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, ha⟩ := q.surjective d.toAdd
    refine ⟨.ofAdd a, ?_, ?_⟩
    · exact (degree_reindex (points i C _) a).symm.trans
        ((congrArg (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ) ha).trans hd)
    · exact (pull_divisor i C c t a).symm.trans (congrArg
        (fun D => Picard.pull e.hom (fiberClass C (t ≫ i) (.ofAdd D))) ha)
end PicardBaseChange
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
