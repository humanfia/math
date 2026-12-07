import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SectionGraph
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Diagonal
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
theorem extend_of_sections_integral (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    (X B : Over (Spec (.of R))) [Smooth X.hom] [QuasiCompact X.hom] [GeometricallyIntegral X.hom]
    [GrpObj B] [IsSeparated B.hom] [QuasiCompact B.hom] [LocallyOfFiniteType B.hom]
    (q : (Over.pullback (genericPointMap R K)).obj X ⟶ (Over.pullback (genericPointMap R K)).obj B)
    (hs : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ B,
      (Over.pullback (genericPointMap R K)).map s ≫ q = (Over.pullback (genericPointMap R K)).map b) :
    ∃ f : X ⟶ B, (Over.pullback (genericPointMap R K)).map f = q := by
  let i := genericPointMap R K
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  have : B.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from B.hom]; infer_instance
  let j₀ := genericIncl i X
  let r₀ := genericValue i q
  have : IsOpenImmersion j₀.left := inferInstanceAs (IsOpenImmersion (pullback.fst X.hom i))
  have : IsDominant j₀.left := inferInstanceAs (IsDominant (pullback.fst X.hom i))
  let m := openPart j₀ r₀
  let G := m.toRationalMap.domain
  let U := overOpen X G
  let j := openIncl X G
  have := openPart_isOver j₀ r₀
  let r : U ⟶ B := regMap m
  obtain ⟨t, ht, hr⟩ := factor_regMap j₀ r₀
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion G.ι)
  let jj := j ⊗ₘ j
  have : IsOpenImmersion jj.left := by dsimp only [jj]; rw [Over.tensorHom_left]; infer_instance
  have : Nonempty U.left := m.toRationalMap.dense_domain.nonempty.to_subtype
  have : Nonempty (U ⊗ U).left := Nonempty.map (Mazur__abelian_scheme_neron_extension_for_curves_at_five.diag U).left inferInstance
  have : IsDominant jj.left := ⟨jj.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let p := openPart jj (difference r)
  have := openPart_isOver jj (difference r)
  obtain ⟨k, hk, hd⟩ := factor_regMap jj (difference r)
  apply descend_difference i q G r t ht hr _ (regMap p) k hk hd
  obtain ⟨D, w, _, h₁, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := B.left) (x := η[B].left (IsLocalRing.closedPoint R)) (U := ⊤) trivial
  apply diagonal_extension (K := K) G _ _ p w
  · intro x hx
    let z : U.left := ⟨x, hx⟩
    let y := (Mazur__abelian_scheme_neron_extension_for_curves_at_five.diag U).left z
    have he : jj.left y = (Mazur__abelian_scheme_neron_extension_for_curves_at_five.diag X).left x :=
      congrArg (fun f : U ⟶ X ⊗ X => f.left z) (diag_naturality j)
    let y' := jj.left.isoOpensRange.hom y
    have hy' : y'.val = (Mazur__abelian_scheme_neron_extension_for_curves_at_five.diag X).left x :=
      (congrArg (fun f : (U ⊗ U).left ⟶ _ => f y) jj.left.isoOpensRange_hom_ι).trans he
    rw [← hy']
    refine ⟨y'.property, ?_⟩
    have e : p.hom y' = (1 : U ⟶ B).left z :=
      (congrArg (fun f : (U ⊗ U).left ⟶ B.left => f y)
        (jj.left.isoOpensRange.hom_inv_id_assoc (difference r).left)).trans
        (congrArg (fun f : U ⟶ B => f.left z) (difference_diag r))
    have hval := local_range_subset (L := R) η[B].left w.opensRange h₁
      (show (1 : U ⟶ B).left z ∈ Set.range η[B].left from ⟨U.hom z, rfl⟩)
    exact e ▸ hval
  · intro y hy
    apply m.le_domain_toRationalMap
    change y ∈ Set.range (pullback.fst X.hom i)
    rwa [Scheme.Pullback.range_fst]
  · exact fun x _ ↦ mem_domain_of_section_values R K X B q hs x
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
