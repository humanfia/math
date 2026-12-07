import Submission.Lib.PrimeChartNormalization
import Submission.Obl.Mazur__prime_level_chart_albanese.CurveStalk
import Submission.Obl.Mazur__prime_level_chart_albanese.Descent
namespace Submission.Obl.Mazur__prime_level_chart_albanese
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
noncomputable section
abbrev genericPointMap : Spec (.of ℚ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ))
private theorem genericPointMap_dominant : IsSchemeTheoreticallyDominant genericPointMap := by
  have : IsDominant genericPointMap := ⟨by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    change RingHom.ker (algebraMap BaseRing ℚ) ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective BaseRing ℚ)]
    exact bot_le⟩
  exact .of_isDominant _
private theorem dominant_of_open_nonempty {U C : Scheme} [Nonempty U] [IrreducibleSpace C]
    (i : U ⟶ C) [IsOpenImmersion i] : IsDominant i :=
  ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
/-- Every map from the affine chart to an abelian scheme extends uniquely to
a smooth proper compactification, assuming the Néron extension property on it. -/
theorem restriction_from_compactification {p : ℕ} {C : Over base} (i : chart p ⟶ C)
    [IsOpenImmersion i.left] [SmoothOfRelativeDimension 1 C.hom]
    [GeometricallyIntegral C.hom] (B : AbelianScheme base)
    (hN : Function.Surjective (fun g : C ⟶ B.group.X ↦ (Over.pullback genericPointMap).map g)) :
    Function.Bijective (fun g : C ⟶ B.group.X ↦ i ≫ g) := by
  let j := genericPointMap
  let F := Over.pullback j
  have : IsProper B.group.X.hom := B.proper
  have : IsSchemeTheoreticallyDominant j := genericPointMap_dominant
  have : QuasiCompact j := inferInstanceAs (QuasiCompact (Spec.map _))
  have := Submission.Lib.PrimeChartNormalization.baseRing_noetherian
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have : Nonempty (chart p).left := ⟨(infinity p).left (IsLocalRing.closedPoint BaseRing)⟩
  have := dominant_of_open_nonempty i.left
  have : Flat (chart p).hom := by rw [← i.w]; infer_instance
  have : IsIntegral (F.obj C).left :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback C.hom j)
  have : IsOpenImmersion (F.map i).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) j i inferInstance
  let c := (infinity p).left
  let s : Spec (.of ℚ) ⟶ (F.obj (chart p)).left :=
    pullback.lift (j ≫ c) (𝟙 _) (by simp [c])
  have : Nonempty (F.obj (chart p)).left := ⟨s (IsLocalRing.closedPoint ℚ)⟩
  have := dominant_of_open_nonempty (F.map i).left
  have : SmoothOfRelativeDimension 1 (F.obj C).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd C.hom j))
  exact restrict_bijective_of_generic_extension j i
    (fun x _ ↦ valuationRing_stalk_of_smooth_curve (F.obj C).hom x) hN
/-- Reduction to a smooth compactification, the relative Jacobian of a proper
curve, and the Néron mapping property for abelian schemes over the base DVR. -/
theorem prime_level_chart_albanese_of_compactification (p : ℕ)
    (hC : ∃ (C : Over base) (i : chart p ⟶ C), IsOpenImmersion i.left ∧
      SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧ GeometricallyIntegral C.hom)
    (hJ : ∀ (C : Over base), SmoothOfRelativeDimension 1 C.hom → IsProper C.hom →
      GeometricallyIntegral C.hom → ∀ c : Over.mk (𝟙 base) ⟶ C,
        ∃ (J : AbelianScheme base) (a : C ⟶ J.group.X), IsAlbanese c J a)
    (hN : ∀ (C : Over base), SmoothOfRelativeDimension 1 C.hom → IsProper C.hom →
      GeometricallyIntegral C.hom → ∀ B : AbelianScheme base,
        Function.Surjective (fun g : C ⟶ B.group.X ↦ (Over.pullback genericPointMap).map g)) :
    ∃ (J : AbelianScheme base) (a : chart p ⟶ J.group.X), IsAlbanese (infinity p) J a := by
  obtain ⟨C, i, hi, hs, hp, hI⟩ := hC
  obtain ⟨J, a, ha⟩ := hJ C hs hp hI (infinity p ≫ i)
  exact ⟨J, i ≫ a, isAlbanese_of_restriction _ _ ha
    (fun B ↦ restriction_from_compactification i B (hN C hs hp hI B))⟩
end
end Submission.Obl.Mazur__prime_level_chart_albanese
