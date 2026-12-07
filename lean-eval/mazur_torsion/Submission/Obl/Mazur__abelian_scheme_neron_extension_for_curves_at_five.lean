import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimeChartNormalization
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Diagonal
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Descent
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.GroupHomExtension
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private theorem openPart_value {S : Scheme.{u}} {U X B : Over S}
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left] (r : U ⟶ B) (z : U.left) :
    ∃ hz : j.left z ∈ (openPart j r).domain, (openPart j r).hom ⟨_, hz⟩ = r.left z := by
  refine ⟨Set.mem_range_self z, ?_⟩
  have he : (⟨j.left z, Set.mem_range_self z⟩ : j.left.opensRange) =
      j.left.isoOpensRange.hom z :=
    Subtype.ext (congrArg (fun f : U.left ⟶ X.left => f z) j.left.isoOpensRange_hom_ι).symm
  rw [he]
  exact congrArg (fun f : U.left ⟶ B.left => f z) (j.left.isoOpensRange.hom_inv_id_assoc r.left)
/-- A generic-fiber map from a smooth scheme with geometrically integral fibers
to a proper group scheme over a DVR extends over the base. -/
theorem extend_over_dvr (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (X B : Over (Spec (.of R))) [Smooth X.hom] [GeometricallyIntegral X.hom]
    [GrpObj B] [IsProper B.hom] :
    Function.Surjective (fun f : X ⟶ B => (Over.pullback (specAlg (A := R) (B := K))).map f) := by
  let i := specAlg (A := R) (B := K)
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  have : B.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from B.hom]
    infer_instance
  intro q
  let j₀ := genericIncl i X
  let r₀ := genericValue i q
  have : IsOpenImmersion j₀.left := inferInstanceAs (IsOpenImmersion (pullback.fst X.hom i))
  have : IsDominant j₀.left := inferInstanceAs (IsDominant (pullback.fst X.hom i))
  let m := openPart j₀ r₀
  have : m.IsOver X.hom B.hom := openPart_isOver j₀ r₀
  let G := m.toRationalMap.domain
  let U := overOpen X G
  let j := openIncl X G
  let r : U ⟶ B := regMap m
  obtain ⟨t, ht, hr⟩ := factor_regMap j₀ r₀
  have hg (y : X.left) (hy : X.hom y ∈ Set.range i) : y ∈ G := by
    apply m.le_domain_toRationalMap
    change y ∈ Set.range (pullback.fst X.hom i)
    rw [Scheme.Pullback.range_fst]
    exact hy
  have hv (y : X.left) (h : ValuationRing (X.left.presheaf.stalk y)) : y ∈ G :=
    Submission.Lib.SmoothCurveExtension.mem_domain_of_valuationRing X.hom B.hom m y
  let jj := j ⊗ₘ j
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion G.ι)
  have : IsOpenImmersion jj.left := by dsimp only [jj]; rw [Over.tensorHom_left]; infer_instance
  have : Nonempty U.left := m.toRationalMap.dense_domain.nonempty.to_subtype
  have : Nonempty (U ⊗ U).left := Nonempty.map (diag U).left ‹Nonempty U.left›
  have : IsDominant jj.left := ⟨jj.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let p := openPart jj (difference r)
  have : p.IsOver (X ⊗ X).hom B.hom := openPart_isOver jj (difference r)
  obtain ⟨k, hk, hd⟩ := factor_regMap jj (difference r)
  obtain ⟨D, w, hw, hw₀, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := B.left) (x := η[B].left (IsLocalRing.closedPoint R)) (U := ⊤) trivial
  have hwAll : Set.range η[B].left ⊆ Set.range w :=
    local_range_subset (L := R) η[B].left w.opensRange hw₀
  apply descend_difference i q G r t ht hr p.toRationalMap.domain (regMap p) k hk hd
  apply diagonal_extension (K := K) G hg hv p w
  intro x hx
  let z : U.left := ⟨x, hx⟩
  have en : jj.left ((diag U).left z) = (diag X).left x :=
    congrArg (fun f : U ⟶ X ⊗ X => f.left z) (diag_naturality j)
  have ev : (difference r).left ((diag U).left z) = (1 : U ⟶ B).left z :=
    congrArg (fun f : U ⟶ B => f.left z) (difference_diag r)
  rw [← en]
  obtain ⟨hz, he⟩ := openPart_value jj (difference r) ((diag U).left z)
  exact ⟨hz, he.trans ev ▸ hwAll ⟨U.hom z, rfl⟩⟩
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
theorem Submission.Mazur.abelian_scheme_neron_extension_for_curves_at_five : ∀ (X : CategoryTheory.Over Submission.Lib.ModularCuspChart.base), AlgebraicGeometry.SmoothOfRelativeDimension 1 X.hom → AlgebraicGeometry.IsProper X.hom → AlgebraicGeometry.GeometricallyIntegral X.hom → ∀ B : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base, Function.Surjective (fun f : Quiver.Hom X B.group.X => (CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map f) := by
  intro X hs _ hi B
  have := AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 X.hom
  have := B.proper
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  exact Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.extend_over_dvr
    Submission.Lib.ModularCuspChart.BaseRing ℚ X B.group.X
