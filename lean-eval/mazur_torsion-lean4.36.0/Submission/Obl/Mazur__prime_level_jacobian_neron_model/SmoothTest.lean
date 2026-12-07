import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SectionExtension
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.PointedCharts
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory IsLocalRing
open Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem glue_over_cover {S T : Scheme.{u}} (i : T ⟶ S)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i] {X B : Over S} [Flat X.hom]
    [IsSeparated B.hom] {J : Type u} (U : J → Over S) (j : ∀ a, U a ⟶ X)
    (hj : ∀ a, IsOpenImmersion (j a).left) (hc : ∀ x : X.left, ∃ a y, (j a).left y = x)
    (q : (Over.pullback i).obj X ⟶ (Over.pullback i).obj B) (r : ∀ a, U a ⟶ B)
    (hr : ∀ a, (Over.pullback i).map (r a) = (Over.pullback i).map (j a) ≫ q) :
    ∃ f : X ⟶ B, ∀ a, j a ≫ f = r a := by
  let 𝒰 : X.left.OpenCover := Scheme.Cover.mkOfCovers J (fun a ↦ (U a).left) (fun a ↦ (j a).left) hc hj
  have hcomp (a b : J) : pullback.fst ((j a).left) ((j b).left) ≫ (r a).left =
      pullback.snd _ _ ≫ (r b).left := by
    let D : Over S := Over.mk (pullback.fst (j a).left (j b).left ≫ (U a).hom)
    let l : D ⟶ U a := Over.homMk (pullback.fst _ _)
    let t : D ⟶ U b := Over.homMk (pullback.snd _ _) (by
      dsimp [D]; rw [← (j a).w, ← (j b).w, pullback.condition_assoc])
    have : Flat (U a).hom := (j a).w ▸ inferInstanceAs (Flat ((j a).left ≫ X.hom))
    have : Flat D.hom := by dsimp [D]; infer_instance
    have eq : l ≫ j a = t ≫ j b := Over.OverMorphism.ext pullback.condition
    refine congrArg Over.Hom.left (show l ≫ r a = t ≫ r b from ?_)
    apply base_change_hom_injective i
    simp only [Functor.map_comp, hr]
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, eq]
  let f := 𝒰.glueMorphisms (fun a ↦ (r a).left) hcomp
  have hf (a : J) : (j a).left ≫ f = (r a).left := 𝒰.ι_glueMorphisms ..
  refine ⟨Over.homMk f (𝒰.hom_ext _ _ fun a ↦ ?_), fun a ↦ Over.OverMorphism.ext (hf a)⟩
  change (j a).left ≫ f ≫ B.hom = (j a).left ≫ X.hom
  rw [← Category.assoc, hf, (r a).w, (j a).w]
/-- For any smooth test scheme over a complete DVR with algebraically closed
residue field, a generic map to a separated finite-type group extends if its
restriction along every integral section extends. -/
theorem extend_of_sections (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAdicComplete (maximalIdeal R) R]
    [IsAlgClosed (ResidueField R)] (X B : Over (Spec (.of R))) [Smooth X.hom]
    [GrpObj B] [IsSeparated B.hom] [QuasiCompact B.hom] [LocallyOfFiniteType B.hom]
    (q : (Over.pullback (genericPointMap R K)).obj X ⟶ (Over.pullback (genericPointMap R K)).obj B)
    (hs : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ X, ∃ b : 𝟙_ (Over (Spec (.of R))) ⟶ B,
      (Over.pullback (genericPointMap R K)).map s ≫ q = (Over.pullback (genericPointMap R K)).map b) :
    ∃ f : X ⟶ B, (Over.pullback (genericPointMap R K)).map f = q := by
  classical
  let i := genericPointMap R K
  let F := Over.pullback i
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsOpenImmersion i := Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  choose V l hl hsm hqc hi hmem using integral_trait_chart R K X
  have hlocal (s : 𝟙_ (Over (Spec (.of R))) ⟶ X) : ∃ f : V s ⟶ B, F.map f = F.map (l s) ≫ q := by
    apply extend_of_sections_integral R K (V s) B
    intro t
    simpa only [Functor.map_comp, Category.assoc] using hs (t ≫ l s)
  choose v hv using hlocal
  let J := Option (𝟙_ (Over (Spec (.of R))) ⟶ X)
  let U : J → Over (Spec (.of R))
    | none => genericSource i X
    | some s => V s
  let j : ∀ a : J, U a ⟶ X
    | none => genericIncl i X
    | some s => l s
  let r : ∀ a : J, U a ⟶ B
    | none => genericValue i q
    | some s => v s
  have hj : ∀ a, IsOpenImmersion (j a).left
    | none => inferInstanceAs (IsOpenImmersion (pullback.fst X.hom i))
    | some s => hl s
  have top : (⨆ a, (j a).left.opensRange) = ⊤ := by
    apply opens_eq_top_of_sections R K X
    · exact le_iSup (fun a ↦ (j a).left.opensRange) none
    · intro s
      exact (le_iSup (fun a ↦ (j a).left.opensRange) (some s)) (hmem s)
  have cover (x : X.left) : ∃ a y, (j a).left y = x := by
    have hy : x ∈ ⨆ a, (j a).left.opensRange := top ▸ trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hy
  have hr : ∀ a, F.map (r a) = F.map (j a) ≫ q := by
    rintro (_ | s)
    · apply Over.OverMorphism.ext
      apply (cancel_mono (pullback.fst B.hom i)).mp
      rw [(base_change_square i (r none)).w, Over.comp_left, Category.assoc]
      suffices e : (F.map (j none)).left = pullback.fst (U none).hom i by rw [e]; rfl
      apply (cancel_mono (j none).left).mp
      exact (base_change_square i (j none)).w
    · exact hv s
  obtain ⟨f, hf⟩ := glue_over_cover i U j hj cover q r hr
  refine ⟨f, Over.OverMorphism.ext ((cancel_mono (pullback.fst B.hom i)).mp ?_)⟩
  exact (base_change_square i f).w.trans (congrArg Over.Hom.left (hf none))
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
