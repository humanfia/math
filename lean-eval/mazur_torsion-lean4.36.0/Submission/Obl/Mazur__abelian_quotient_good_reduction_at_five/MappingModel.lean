import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.QuotientGeometry
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.PointedAlbanese
universe u
/-- A map from a proper model to a separated flat model that is surjective on
a schematically dense generic fiber is surjective on the whole model. -/
theorem surjective_of_surjective_generic_map {S T : Scheme.{u}} (i : T ⟶ S)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    {X Y : Over S} [IsProper X.hom] [IsSeparated Y.hom] [Flat Y.hom] (f : X ⟶ Y)
    (h : Surjective ((Over.pullback i).map f).left) : Surjective f.left := by
  let p := pullback.fst Y.hom i
  have hp : IsSchemeTheoreticallyDominant p := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.fst Y.hom i))
  have hprop : IsProper (f.left ≫ Y.hom) := f.w ▸ ‹IsProper X.hom›
  have := IsProper.of_comp f.left Y.hom
  have hcl := f.left.isClosedMap.isClosed_range
  have hr : Set.range p ⊆ Set.range f.left := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := h.surj y
    exact ⟨pullback.fst X.hom i x, by
      exact congrArg (fun g : pullback X.hom i ⟶ Y.left ↦ g x)
        (pullback.lift_fst (pullback.fst X.hom i ≫ f.left) (pullback.snd X.hom i) _).symm⟩
  exact ⟨Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset (by
    rw [← p.denseRange.closure_range, ← hcl.closure_eq]
    exact closure_mono hr))⟩
/-- If the generic quotient morphism extends to a smooth separated
group model of its target, properness and geometric connectedness follow.
This applies in particular when the target has a Néron model. -/
theorem good_reduction_of_mapping_model {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (J : AbelianScheme (Spec (.of R))) (D : AbelianScheme (Spec (.of K)))
    (A : Grp (Over (Spec (.of R)))) [Smooth A.X.hom] [IsSeparated A.X.hom]
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj A ≅ D.group)
    (q : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj J.group ⟶ D.group)
    (hq : Surjective q.hom.hom.left) (p : J.group.X ⟶ A.X)
    (hp : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map p ≫ e.hom.hom.hom =
      q.hom.hom) :
    ∃ B : AbelianScheme (Spec (.of R)),
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj B.group ≅
        D.group) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsSchemeTheoreticallyDominant i := Submission.Lib.GroupHomExtension.generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have := J.proper
  have := J.connected
  have he : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map e.hom))
  have he' : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))
  have hgen : Surjective ((Over.pullback i).map p).left := by
    have hc : Surjective (((Over.pullback i).map p).left ≫ e.hom.hom.hom.left) := by
      change Surjective (((Over.pullback i).map p ≫ e.hom.hom.hom).left)
      rw [hp]
      exact hq
    constructor
    intro y
    obtain ⟨x, hx⟩ := hc.surj (e.hom.hom.hom.left y)
    exact ⟨x, e.hom.hom.hom.left.homeomorph.injective hx⟩
  have := surjective_of_surjective_generic_map i p hgen
  have hprop : IsProper (p.left ≫ A.X.hom) := p.w ▸ J.proper
  have := UniversallyClosed.of_comp_surjective p.left A.X.hom
  have : IsProper A.X.hom := {}
  have := D.commutative
  have : Flat (A.X ⊗ A.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  let g : (Over.pullback i).obj A.X ⟶ D.group.X := e.hom.hom.hom
  have : IsMonHom g := e.hom.hom.isMonHom_hom
  have : Mono g := inferInstanceAs (Mono e.hom.hom.hom)
  have comm : fst A.X A.X * snd A.X A.X = snd A.X A.X * fst A.X A.X := by
    apply Submission.Lib.GroupHomExtension.base_change_hom_injective i
    apply (cancel_mono g).mp
    simp only [Functor.map_mul, mul_comp, mul_comm]
  have : IsCommMonObj A.X := by
    apply (isCommMonObj_iff_isMulCommutative _).mpr
    intro W
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    simpa only [comp_mul, lift_fst, lift_snd] using congrArg ((lift a b) ≫ ·) comm
  exact ⟨⟨A, inferInstance, inferInstance, geometricallyConnected_of_surj p, inferInstance⟩, ⟨e⟩⟩
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
