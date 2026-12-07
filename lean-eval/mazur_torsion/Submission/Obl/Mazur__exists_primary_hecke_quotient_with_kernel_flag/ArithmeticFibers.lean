import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticDimension
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.ModularOverlap
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Connected
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.PrimeChartGenericFiber
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__prime_level_chart_compactification (integral_of_connected_smooth_curve)
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : ObjectProperty.IsClosedUnderIsomorphisms
    (AlgebraicGeometry.IsIntegral : ObjectProperty Scheme.{0}) where
  of_iso e _ := AlgebraicGeometry.IsIntegral.of_isIso e.hom
variable (p : ℕ) [Fact p.Prime]
theorem proper_fiber (S : Type) [CommRing S] : IsProper (fiber p S).hom := by
  have : IsProper (model p).hom := MarkedProjectiveLine.proper_structure p
  exact inferInstanceAs (IsProper (pullback.snd (model p).hom (scalarMap ℤ S)))
theorem integral_generic : GeometricallyIntegral (fiber p ℚ).hom := by
  let i := inclusion p 1
  let v := scalarMap ℤ ℚ
  let P := baseChange ℚ
  have := integral p
  have : IsProper (model p).hom := MarkedProjectiveLine.proper_structure p
  have : Nonempty (affine ℤ (chartOrder p 1)).left := inferInstanceAs (Nonempty (PrimeSpectrum (chartOrder p 1)))
  have := open_inclusion p 1
  have : IsDominant i.left := ⟨(IsOpenImmersion.isOpen_range i.left).dense (Set.range_nonempty _)⟩
  have : QuasiCompact (i.left ≫ (model p).hom) := by
    rw [i.w]
    exact inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact i.left := QuasiCompact.of_comp _ (model p).hom
  have : IsSchemeTheoreticallyDominant i.left := .of_isDominant _
  have : Flat v := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ (nonZeroDivisors ℤ)))
  let h := Submission.Lib.GroupHomExtension.base_change_square v i
  have : IsSchemeTheoreticallyDominant (P.map i).left := IsSchemeTheoreticallyDominant.of_isPullback h.flip
  have : QuasiCompact (P.map i).left := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  have : GeometricallyIntegral (P.obj (affine ℤ (chartOrder p 1))).hom :=
    geometricallyIntegral_generic (GenericOrderComparison.diskAlg p) (IntegralModularDisk.disk_injective p) ℚ
  exact geometricallyIntegral_of_dense (P.map i)
private theorem geometric_of_connected_curve {k : Type} [Field k] (C : Over (Spec (.of k)))
    [ConnectedSpace C.left] [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
    (s : Over.mk (𝟙 _) ⟶ C) : GeometricallyIntegral C.hom := by
  have := integral_of_connected_smooth_curve C.hom
  have hglob := Mazur__hecke_translate_unramified_stalk.isIso_field_appTop C.hom s.left s.w
  have hiso : IsoOnSections C.hom := by
    apply isoOnSections_of_basis
    intro U x hx
    have hu : U = ⊤ := top_unique fun y _ ↦ (Subsingleton.elim x y) ▸ hx
    exact ⟨⊤,hu.ge,by trivial,hglob⟩
  have : Surjective C.hom := ⟨fun y ↦ ⟨s.left y,congrArg (fun f : Spec (.of k) ⟶ _ ↦ f y) s.w⟩⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ i ↦ ?_⟩
  obtain ⟨φ,rfl⟩ := Spec.map_surjective i
  let := φ.hom.toAlgebra
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have := connectedSpace_flat_field_fiber C.hom hiso (Spec.map φ)
  exact integral_of_connected_smooth_curve (pullback.snd C.hom (Spec.map φ))
theorem integral_closed (r : ℕ) [Fact r.Prime] [SmoothOfRelativeDimension 1 (fiber p (ZMod r)).hom] :
    GeometricallyIntegral (fiber p (ZMod r)).hom := by
  have := connected p r
  have := proper_fiber p (ZMod r)
  exact geometric_of_connected_curve _ (sectionOver p (ZMod r))
omit [Fact p.Prime] in
private theorem integral_extension {k L : Type} [Field k] [Field L]
    (i : k →+* L) (h : GeometricallyIntegral (fiber p k).hom) : IsIntegral (fiber p L).left := by
  let v := Spec.map (CommRingCat.ofHom i)
  have : IsIntegral ((Over.pullback v).obj (fiber p k)).left :=
    pullback_of_geometrically h.geometrically_isIntegral L v
  exact AlgebraicGeometry.IsIntegral.of_isIso (iterated p v).hom.left
/-- The normalized modular curve has one smooth proper geometrically integral model
over the integers after inverting a single nonzero integer. -/
theorem good_model : ∃ d : ℤ, d ≠ 0 ∧ ∀ (S : Type) [CommRing S], IsUnit (d : S) →
    SmoothOfRelativeDimension 1 (fiber p S).hom ∧ IsProper (fiber p S).hom ∧ GeometricallyIntegral (fiber p S).hom := by
  obtain ⟨d,hd,hs⟩ := dimension_away p
  have hfield (K : Type) [Field K] (hu : IsUnit (d : K)) : IsIntegral (fiber p K).left := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hr | hz
    · let := Fact.mk hr
      let r := ringChar K
      let f := ZMod.castHom (dvd_refl r) K
      have hu' : IsUnit (d : ZMod r) := by
        apply isUnit_iff_ne_zero.mpr
        intro h
        exact hu.ne_zero (by simpa only [map_intCast,map_zero] using congrArg f h)
      have := hs (ZMod r) hu'
      exact integral_extension p f (integral_closed p r)
    · have : CharP K 0 := hz ▸ ringChar.charP K
      have := CharP.charP_to_charZero K
      exact integral_extension p (Rat.castHom K) (integral_generic p)
  refine ⟨d,hd,fun S _ hu ↦ ⟨hs S hu,proper_fiber p S,?_⟩⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ i ↦ ?_⟩
  obtain ⟨φ,rfl⟩ := Spec.map_surjective i
  have := hfield K (by simpa only [map_intCast] using hu.map φ.hom)
  exact AlgebraicGeometry.IsIntegral.of_isIso (iterated p (Spec.map φ)).inv.left
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
