import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ValuativeGraph
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SmoothSections
import Submission.Obl.Mazur__proper_generic_graph_model_at_five
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Descent
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsAdicComplete (maximalIdeal R) R]
    [IsAlgClosed (ResidueField R)]
/-- If the generic values on integral sections extend, the graph has a center above
every point, hence the generic map is regular at every valuation stalk. -/
theorem mem_domain_of_section_values (X B : Over (Spec (.of R))) [Smooth X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
    [IsSeparated B.hom] (q : (Over.pullback (genericPointMap R K)).obj X ⟶
      (Over.pullback (genericPointMap R K)).obj B)
    (hs : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ B,
      (Over.pullback (genericPointMap R K)).map s ≫ q = (Over.pullback (genericPointMap R K)).map b)
    (x : X.left) [ValuationRing (X.left.presheaf.stalk x)] :
    let i := genericPointMap R K
    haveI : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
    haveI : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
    haveI : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
    haveI : IsOpenImmersion (genericIncl i X).left :=
      inferInstanceAs (IsOpenImmersion (pullback.fst X.hom i))
    haveI : IsDominant (genericIncl i X).left :=
      inferInstanceAs (IsDominant (pullback.fst X.hom i))
    x ∈ (openPart (genericIncl i X) (genericValue i q)).toRationalMap.domain := by
  dsimp only
  let i := genericPointMap R K
  let F := Over.pullback i
  let j := genericIncl i X
  let r := genericValue i q
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (pullback.fst X.hom i))
  have : IsDominant j.left := inferInstanceAs (IsDominant (pullback.fst X.hom i))
  have : Nonempty (genericSource i X).left := j.left.denseRange.nonempty
  have : IsIntegral (genericSource i X).left := isIntegral_of_isOpenImmersion j.left
  let h := pullback.lift j.left r.left (j.w.trans r.w.symm)
  let p := h.imageι ≫ pullback.fst X.hom B.hom
  let g := h.imageι ≫ pullback.snd X.hom B.hom
  have hfst : h ≫ pullback.fst X.hom B.hom = j.left := pullback.lift_fst ..
  have hsnd : h ≫ pullback.snd X.hom B.hom = r.left := pullback.lift_snd ..
  have : IsImmersion (h ≫ pullback.fst X.hom B.hom) := by rw [hfst]; infer_instance
  have := IsImmersion.of_comp h (pullback.fst X.hom B.hom)
  have : QuasiCompact (h ≫ pullback.fst X.hom B.hom) := by
    rw [hfst]; exact inferInstanceAs (QuasiCompact (pullback.fst X.hom i))
  have := QuasiCompact.of_comp h (pullback.fst X.hom B.hom)
  have := Obl.Mazur__proper_generic_graph_model_at_five.schematicallyDominant_toImage h
  have := IsSchemeTheoreticallyDominant.isReduced h.toImage
  have : IrreducibleSpace h.image := by
    rw [irreducibleSpace_def]
    change IsIrreducible (Set.univ : Set h.image)
    rw [← h.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ _).image h.toImage h.toImage.continuous.continuousOn).closure
  have := isIntegral_of_irreducibleSpace_of_isReduced h.image
  have hp : h.toImage ≫ p = j.left := (h.toImage_imageι_assoc _).trans hfst
  have hg : h.toImage ≫ g = r.left := (h.toImage_imageι_assoc _).trans hsnd
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : LocallyOfFinitePresentation p := by dsimp [p]; infer_instance
  have : QuasiCompact p := by dsimp [p]; infer_instance
  have hC : Topology.IsConstructible (Set.range p) := by
    simpa only [Set.image_univ] using p.isConstructible_image Topology.IsConstructible.univ
  have hfull : Set.range p = Set.univ := by
    apply constructible_eq_univ_of_sections R K X _ hC
    · rintro _ ⟨y, rfl⟩
      exact ⟨h.toImage y, congrArg (fun t : _ ⟶ X.left => t y) hp⟩
    · intro s
      obtain ⟨b, hb⟩ := hs s
      let d := pullback.lift s.left b.left (s.w.trans b.w.symm)
      let j' := pullback.fst (𝟙_ (Over (Spec (.of R)))).hom i
      have eq : (F.map s).left ≫ h = j' ≫ d := by
        apply pullback.hom_ext
        · rw [Category.assoc, hfst, Category.assoc, pullback.lift_fst]
          exact (base_change_square i s).w
        · rw [Category.assoc, hsnd, Category.assoc, pullback.lift_snd]
          change (F.map s).left ≫ q.left ≫ pullback.fst B.hom i = _
          rw [← Category.assoc, ← Over.comp_left, hb]
          exact (base_change_square i b).w
      have hsubset : Set.range j' ⊆ d ⁻¹' Set.range h.imageι := by
        rintro _ ⟨y, rfl⟩
        have he : ((F.map s).left ≫ h.toImage) ≫ h.imageι = j' ≫ d := by
          simpa only [Category.assoc, h.toImage_imageι] using eq
        exact ⟨_, congrArg (fun t : (F.obj (𝟙_ _)).left ⟶ pullback X.hom B.hom => t y) he⟩
      have : Flat (𝟙_ (Over (Spec (.of R)))).hom := inferInstanceAs (Flat (𝟙 _))
      have : IsDominant j' := inferInstanceAs (IsDominant (pullback.fst (𝟙_ (Over _)).hom i))
      have hclosed := h.imageι.isClosedEmbedding.isClosed_range.preimage d.continuous
      have hall := j'.denseRange.closure_range ▸ hclosed.closure_subset_iff.mpr hsubset
      obtain ⟨z, hz⟩ := hall (Set.mem_univ (closedPoint R))
      exact ⟨z, (congrArg (pullback.fst X.hom B.hom) hz).trans
        (congrArg (fun t : Spec (.of R) ⟶ X.left => t (closedPoint R))
          (show d ≫ pullback.fst X.hom B.hom = s.left from pullback.lift_fst ..))⟩
  obtain ⟨z, hz⟩ := Set.range_eq_univ.mp hfull x
  subst x
  have hw : g ≫ B.hom = p ≫ X.hom := by simpa [g, p] using congrArg (h.imageι ≫ ·) (pullback.condition (f := X.hom) (g := B.hom)).symm
  exact mem_domain_of_graph_center j r h.toImage p g hp hg hw z
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
