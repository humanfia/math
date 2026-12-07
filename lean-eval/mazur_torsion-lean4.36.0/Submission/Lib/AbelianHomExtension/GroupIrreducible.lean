-- Adapted from: here:o035
import Mathlib
namespace Submission.Lib.AbelianHomExtension
open TopologicalSpace AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory
open scoped CategoryTheory.Obj
universe u
private theorem irreducible_of_irreducible_neighborhoods {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsIrreducible U) :
    IrreducibleSpace X := by
  obtain ⟨U, -, hU, hUi⟩ := h (Nonempty.some inferInstance)
  have hopen : IsOpen (closure U) := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨W, hxW, hW, hWi⟩ := h x
    have hWU := (mem_closure_iff.mp hx) W hW hxW
    exact ⟨W, (subset_closure_inter_of_isPreirreducible_of_isOpen hWi.2 hU hWU).trans
      (closure_mono Set.inter_subset_right), hW, hxW⟩
  have hcl : IsClopen (closure U) := ⟨isClosed_closure, hopen⟩
  rw [irreducibleSpace_def]
  change IsIrreducible Set.univ
  rw [← hcl.eq_univ (closure_nonempty_iff.mpr hUi.1)]
  exact hUi.closure
private theorem section_of_closed_over_algClosed (K : Type u) [Field K] [IsAlgClosed K]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] (x : X.left) (hx : IsClosed {x}) :
    ∃ z : 𝟙_ (Over (Spec (.of K))) ⟶ X, z.left (IsLocalRing.closedPoint K) = x := by
  let t := X.left.fromSpecResidueField x
  have : IsClosedImmersion t := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hf : IsFinite (t ≫ X.hom) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (inferInstance : LocallyOfFiniteType (t ≫ X.hom))
  let φ := Spec.preimage (t ≫ X.hom)
  have hφ : Spec.map φ = t ≫ X.hom := Spec.map_preimage _
  have hfin := (IsFinite.SpecMap_iff φ).mp (hφ.symm ▸ hf)
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral φ.hom hfin.to_isIntegral
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbij
  have : IsIso (t ≫ X.hom) := hφ ▸ inferInstanceAs (IsIso (Spec.map φ))
  let z : 𝟙_ (Over (Spec (.of K))) ⟶ X := Over.homMk (inv (t ≫ X.hom) ≫ t) (Category.assoc .. |>.trans (IsIso.inv_hom_id _))
  refine ⟨z, ?_⟩
  exact X.left.fromSpecResidueField_apply x ((inv (t ≫ X.hom)) (IsLocalRing.closedPoint K))
/-- Every connected finite-type group scheme over an algebraically closed field is
irreducible. Translates of one irreducible open give such a neighborhood at each closed point. -/
theorem irreducible_group_over_algClosed (K : Type u) [Field K] [IsAlgClosed K]
    (G : Over (Spec (.of K))) [GrpObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] : IrreducibleSpace G.left := by
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := ⟨⟩
  let s := IsLocalRing.closedPoint K
  let e := (η[G] : 𝟙_ (Over (Spec (.of K))) ⟶ G).left s
  let Z := irreducibleComponent e
  have hZ := irreducibleComponent_mem_irreducibleComponents e
  obtain ⟨U, hU, hne, hUZ⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  have hUi : IsIrreducible U := ⟨hne, hZ.1.2.open_subset hU hUZ⟩
  obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  obtain ⟨z, hz⟩ := section_of_closed_over_algClosed K G u huc
  apply irreducible_of_irreducible_neighborhoods
  intro x
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (closure_nonempty_iff.mpr (Set.singleton_nonempty x)) isClosed_closure.isLocallyClosed
  obtain ⟨r, hr⟩ := section_of_closed_over_algClosed K G y hyc
  let a := GrpObj.mulRight (r⁻¹ * z)
  have haz : r ≫ a.hom = z := by
    change r ≫ lift (𝟙 G) (toUnit G ≫ (r⁻¹ * z)) ≫ μ[G] = z
    rw [comp_lift_assoc]
    simp only [Category.comp_id, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
    change r * (r⁻¹ * z) = z
    simp
  let w := a.hom.left.homeomorph
  have hw : w y = u := by
    rw [← hr, ← hz]
    exact congrArg (fun l : 𝟙_ (Over (Spec (.of K))) ⟶ G => l.left s) haz
  have hU' := hU.preimage w.continuous
  refine ⟨w ⁻¹' U, (specializes_iff_mem_closure.mpr hy).mem_open hU' ?_, hU', ?_⟩
  · change w y ∈ U
    rwa [hw]
  · simpa only [Homeomorph.image_eq_preimage_symm, Homeomorph.symm_symm] using hUi.image w.symm w.symm.continuous.continuousOn
end Submission.Lib.AbelianHomExtension
