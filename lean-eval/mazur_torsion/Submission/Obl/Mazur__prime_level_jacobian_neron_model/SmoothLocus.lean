import Submission.Obl.Mazur__prime_level_jacobian_neron_model.SmoothSections
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NeronMapping
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardDescent
import Submission.Lib.SplitToricReduction
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonObj CartesianMonoidalCategory MonoidalCategory
open Submission.Lib.GroupHomExtension Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R K : Type} [CommRing R] [IsDomain R]
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
/-- The group law on the smooth representing scheme is commutative by
schematic density on its square. -/
theorem model_of_representation (A : AbelianScheme (Spec (.of ℚ))) (X : Over (Spec (.of R)))
    [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    (e : (genericFiber K).obj X ≅ (genericFiber K).obj A.group.X)
    (h : ∀ (W : Over (Spec (.of R))), Smooth W.hom →
      ∀ a : (genericFiber K).obj W ⟶ (genericFiber K).obj A.group.X,
        ∃ b : W ⟶ X, (genericFiber K).map b ≫ e.hom = a) :
    Nonempty (Model R K A) := by
  let i := genericPointMap R K
  let F := Over.pullback i
  let D := (genericFiber K).mapGrp.obj A.group
  have : IsSchemeTheoreticallyDominant i := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  let := A.commutative
  have : IsCommMonObj D.X := Functor.isCommMonObj_obj (F := genericFiber K) (M := A.group.X)
  obtain ⟨law, mark, eq⟩ := group_of_mapping_property i (D := D) X e h
  let := law
  let t := mark.hom.hom.hom
  have : IsMonHom t := mark.hom.hom.isMonHom_hom
  have : Mono t := inferInstanceAs (Mono ((Grp.forget _).map mark.hom))
  have : Flat (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have hc : IsCommMonObj X := by
    constructor
    apply base_change_hom_injective i
    apply (cancel_mono t).mp
    change F.map ((β_ X X).hom ≫ μ[X]) ≫ t = F.map μ[X] ≫ t
    rw [MonObj.mul_eq_mul, comp_mul]
    simp only [braiding_hom_fst, braiding_hom_snd, Functor.map_mul, mul_comp]
    exact mul_comm _ _
  refine ⟨⟨Grp.mk X, inferInstance, inferInstance, inferInstance, hc, mark, ?_⟩⟩
  intro W hs q
  obtain ⟨b, hb⟩ := h W hs (q ≫ e.hom)
  exact ⟨b, (cancel_mono e.hom).mp hb⟩
/-- The smooth locus gives the full model if the generic group and all
sections land there and all smooth tests extend into the ambient scheme. -/
theorem model_of_smooth_locus [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    (A : AbelianScheme (Spec (.of ℚ))) (H : Over (Spec (.of R)))
    [LocallyOfFinitePresentation H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (e : (genericFiber K).obj H ≅ (genericFiber K).obj A.group.X)
    (h : ∀ (W : Over (Spec (.of R))), Smooth W.hom →
      ∀ a : (genericFiber K).obj W ⟶ (genericFiber K).obj H,
        ∃ b : W ⟶ H, (genericFiber K).map b = a)
    (sec : ∀ s : 𝟙_ (Over (Spec (.of R))) ⟶ H, s.left (closedPoint R) ∈ H.hom.smoothLocus) :
    Nonempty (Model R K A) := by
  let i := genericPointMap R K
  let F := Over.pullback i
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  let U := H.hom.smoothLocus
  let X : Over (Spec (.of R)) := Over.mk (U.ι ≫ H.hom)
  let j : X ⟶ H := Over.homMk U.ι
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (U.ι ≫ H.hom))
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (U.ι ≫ H.hom))
  have : Smooth X.hom := by
    change Smooth (U.ι ≫ H.hom)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.2
  have : Smooth (F.obj H).hom := by
    let := A.smooth
    have : Smooth ((genericFiber K).obj A.group.X).hom :=
      inferInstanceAs (Smooth (pullback.snd A.group.X.hom _))
    rw [← e.hom.w]
    exact inferInstanceAs (Smooth (e.hom.left ≫ ((genericFiber K).obj A.group.X).hom))
  let v := pullback.fst H.hom i
  have hv : Smooth (v ≫ H.hom) := by
    rw [pullback.condition]
    exact inferInstanceAs (Smooth ((F.obj H).hom ≫ i))
  have hgen : Set.range v ⊆ U := by
    rintro _ ⟨x, rfl⟩
    change x ∈ v ⁻¹ᵁ H.hom.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]; trivial
  have sq := (base_change_square i j).flip
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion (F.map j).left := MorphismProperty.of_isPullback sq ‹IsOpenImmersion j.left›
  have : IsIso (F.map j).left := by
    apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
    refine ⟨inferInstance, ⟨fun x ↦ ?_⟩⟩
    have hj : Set.range j.left = U := U.range_ι
    have hx : v x ∈ Set.range j.left := hj.symm ▸ hgen (Set.mem_range_self x)
    obtain ⟨z, hz⟩ := hx
    obtain ⟨b, _, hb⟩ := Scheme.exists_preimage_of_isPullback sq z x hz
    exact ⟨b, hb⟩
  have : IsIso ((Over.forget _).map (F.map j)) := ‹IsIso (F.map j).left›
  have : IsIso (F.map j) := isIso_of_reflects_iso _ (Over.forget _)
  let e' := asIso (F.map j) ≪≫ e
  apply model_of_representation A X e'
  intro W hs a
  obtain ⟨b, hb⟩ := h W hs (a ≫ e.inv)
  have top : b.left ⁻¹ᵁ U = ⊤ := by
    apply opens_eq_top_of_sections R K W
    · rintro _ ⟨x, rfl⟩
      change (pullback.fst W.hom i ≫ b.left) x ∈ U
      rw [← (base_change_square i b).w]
      exact hgen (Set.mem_range_self _)
    · intro s
      exact sec (s ≫ b)
  have hr : Set.range b.left ⊆ Set.range j.left := by
    rw [show Set.range j.left = U from U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ b.left ⁻¹ᵁ U from top ▸ trivial)
  let r := PicardDescent.lift j b hr
  have hrb : r ≫ j = b :=
    PicardDescent.lift_fac j b hr
  refine ⟨r, ?_⟩
  change F.map r ≫ F.map j ≫ e.hom = a
  rw [← Category.assoc, ← F.map_comp, hrb, show F.map b = a ≫ e.inv from hb]
  simp
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
