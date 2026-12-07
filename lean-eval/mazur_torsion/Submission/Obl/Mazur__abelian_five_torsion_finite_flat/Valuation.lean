import Mathlib
namespace Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
variable {X Y : Scheme.{u}}
theorem flat_fromSpecStalk (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by simp)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  infer_instance
/-- A nonempty flat preimmersion into an integral scheme has integral source.
Its local rings agree with those of the target, and its image is stable under
generalization. -/
theorem integral_of_flat_preimmersion (i : Y ⟶ X) [IsIntegral X] [Flat i]
    [IsPreimmersion i] [Nonempty Y] : IsIntegral Y := by
  have stalk (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    let := (i.stalkMap y).hom.toAlgebra
    have hff : (i.stalkMap y).hom.FaithfullyFlat :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap i y)
        (i.toLRSHom.prop y)
    let e := RingEquiv.ofBijective (i.stalkMap y).hom
      ⟨hff.injective, i.stalkMap_surjective y⟩
    exact isReduced_of_injective e.symm e.symm.injective
  have := isReduced_of_isReduced_stalk Y
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨η, -, hη⟩ := Flat.generalizingMap i (genericPoint_specializes (i y))
  have h : IsGenericPoint η Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro z
    exact iff_of_true (i.isEmbedding.isInducing.specializes_iff.mp (hη ▸ genericPoint_specializes (i z))) trivial
  have : IrreducibleSpace Y := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible Set.univ
    rw [← h.def]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Y
set_option backward.isDefEq.respectTransparency false in
/-- An affine integral scheme dominant over a valuation ring is flat over it. -/
theorem flat_over_valuation {R : CommRingCat.{u}} [IsDomain R] [ValuationRing R]
    [IsIntegral X] [IsAffine X] (f : X ⟶ Spec R) [IsDominant f] : Flat f := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) X.isoSpec.inv]
  obtain ⟨φ, he⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  rw [← he, Flat.SpecMap_iff]
  have h : IsDominant (Spec.map φ) := he ▸ inferInstanceAs (IsDominant (X.isoSpec.inv ≫ f))
  have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mp h.denseRange
  have hi : Function.Injective φ.hom := (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp (hk.trans_eq (nilradical_eq_zero R)))
  let := φ.hom.toAlgebra
  change Module.Flat R Γ(X, ⊤)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr hi
set_option backward.isDefEq.respectTransparency false in
theorem finite_flat_over_stalk (f : X ⟶ Y) [IsIntegral X] [Surjective f] (y : Y)
    [IsDomain (Y.presheaf.stalk y)] [ValuationRing (Y.presheaf.stalk y)]
    (U : Y.Opens) (hy : y ∈ U) [IsFinite (f ∣_ U)] :
    let p := pullback.snd f (Y.fromSpecStalk y)
    IsFinite p ∧ Flat p := by
  let j := Y.fromSpecStalk y
  let p := pullback.snd f j
  let i := pullback.fst f j
  have hfin : IsFinite p := by
    have s := (isPullback_morphismRestrict f U).flip
    have : IsFinite (pullback.snd f U.ι) := by
      rw [← s.isoPullback_inv_snd]
      infer_instance
    let j' := U.fromSpecStalkOfMem y hy
    change IsFinite (pullback.snd f (Y.fromSpecStalk y))
    rw [← U.fromSpecStalkOfMem_ι y hy, ← pullbackLeftPullbackSndIso_inv_snd_snd]
    infer_instance
  have : Surjective p := inferInstanceAs (Surjective (pullback.snd f j))
  have : Nonempty (pullback f j : Scheme) := ⟨(p.surjective (IsLocalRing.closedPoint _)).choose⟩
  have : Flat j := flat_fromSpecStalk y
  have := integral_of_flat_preimmersion i
  have := isAffine_of_isAffineHom p
  exact ⟨hfin, flat_over_valuation p⟩
end Submission.Obl.Mazur__abelian_five_torsion_finite_flat
