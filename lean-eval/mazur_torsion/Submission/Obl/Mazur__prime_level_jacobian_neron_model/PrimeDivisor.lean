-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/PrimeDivisor.lean.
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Denominators
import Mathlib.RingTheory.Ideal.UFD
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.PrimeDivisor
open AlgebraicGeometry CategoryTheory TopologicalSpace Order IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Mazur__curve_picard_model_on_geometric_divisors_at_five
open Mazur__hecke_field_factor_rational_point_height
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {X : Scheme.{u}}
/-- The reduced closed subscheme supported on the closure of a point. -/
def ideal (z : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure {z})
theorem ideal_affine {U : X.Opens} (hU : IsAffineOpen U) (z : U) :
    (ideal z.val).ideal ⟨U,hU⟩ = (hU.primeIdealOf z).asIdeal := by
  change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure {z.val}) = _
  have he : hU.fromSpec ⁻¹' closure {z.val} = closure {hU.primeIdealOf z} := by
    rw [← hU.fromSpec_primeIdealOf z, ← Set.image_singleton]
    exact (hU.fromSpec.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image _).symm
  exact (congrArg PrimeSpectrum.vanishingIdeal he).trans
    ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton _))
theorem stalk_on_affine {U : X.Opens} (hU : IsAffineOpen U) (z x : U) :
    stalkIdeal (ideal z.val) x.val =
      (hU.primeIdealOf z).asIdeal.map (X.presheaf.germ U x.val x.prop).hom := by
  rw [stalkIdeal_fromSpec _ hU x.prop, SectionIdeal.affine_ideal _ ⟨U,hU⟩, ideal_affine]
theorem stalk_self (z : X) :
    stalkIdeal (ideal z) z = maximalIdeal (X.presheaf.stalk z) := by
  obtain ⟨U,hU,hz,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  let a : U := ⟨z,hz⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf a
  have := hU.isLocalization_stalk a
  exact (stalk_on_affine hU a a).trans
    (IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf a).asIdeal (X.presheaf.stalk z))
theorem stalk_off {z x : X} (h : ¬ z ⤳ x) : stalkIdeal (ideal z) x = ⊤ := by
  apply stalkIdeal_eq_top
  change x ∉ (Scheme.IdealSheafData.vanishingIdeal _).support
  simpa only [SetLike.mem_coe, ← SetLike.mem_coe,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_closure,
    ← specializes_iff_mem_closure] using h
variable [IsLocallyNoetherian X]
theorem generator_near (I : X.IdealSheafData) (x : X)
    (hx : (stalkIdeal I x).IsPrincipal) : HasGeneratorAt I x := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let a : U := ⟨x,hxU⟩
  let P := hU.primeIdealOf a
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf a
  have := hU.isLocalization_stalk a
  have := IsLocallyNoetherian.component_noetherian (X := X) ⟨U,hU⟩
  let J := specIdeal _ (I.comap hU.fromSpec)
  have hJ : (J.map (algebraMap Γ(X,U) (X.presheaf.stalk x))).IsPrincipal := by
    rwa [stalkIdeal_fromSpec I hU hxU] at hx
  obtain ⟨g,hg,r,hr⟩ := Denominators.spread_generator Γ(X,U) J J.fg_of_isNoetherianRing
    P.asIdeal.primeCompl (X.presheaf.stalk x) hJ
  change HasGeneratorAt I a.val
  rw [← hU.fromSpec_primeIdealOf a]
  exact hasGeneratorAt_of_openImmersion _ _ _ (hasGeneratorAt_spec _ hg hr P r.prop)
variable [IsIntegral X]
/-- On a locally factorial model every codimension-one point defines an
effective Cartier divisor, including points on a reducible closed fiber. -/
theorem isCartier (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (z : X) (hz : coheight z = 1) : CartierIdeal.IsCartier (ideal z) := by
  have generators (x : X) : ∃ d : X.presheaf.stalk x,
      IsLeftRegular d ∧ stalkIdeal (ideal z) x = Ideal.span {d} := by
    by_cases hs : z ⤳ x
    · obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
      let a : U := ⟨x,hx⟩
      let b : U := ⟨z,hs.mem_open U.isOpen hx⟩
      let P := (hU.primeIdealOf a).asIdeal
      let Q := (hU.primeIdealOf b).asIdeal
      let := TopCat.Presheaf.algebra_section_stalk X.presheaf a
      have := hU.isLocalization_stalk a
      let B := X.presheaf.stalk x
      let I := Q.map (algebraMap Γ(X,U) B)
      have hQP : Q ≤ P := by
        apply (PrimeSpectrum.le_iff_specializes (hU.primeIdealOf b) (hU.primeIdealOf a)).mpr
        apply hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
        simpa only [hU.fromSpec_primeIdealOf] using hs
      have hd : Disjoint (P.primeCompl : Set Γ(X,U)) Q := Set.disjoint_left.mpr
        fun _ hv hq ↦ hv (hQP hq)
      have : I.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl B Q
        (hU.primeIdealOf b).isPrime hd
      have hi : I.height = 1 := by
        rw [← IsLocalization.height_under P.primeCompl, IsLocalization.under_map_of_isPrime_disjoint
          P.primeCompl B (hU.primeIdealOf b).isPrime hd]
        exact (idealHeight_eq_coheight Γ(X,U) (hU.primeIdealOf b)).trans
          ((coheight_eq_of_isOpenImmersion (U := Spec Γ(X,U)) (X := X) (x := hU.primeIdealOf b) hU.fromSpec).symm.trans
            (by simpa only [hU.fromSpec_primeIdealOf] using hz))
      have := fac x
      obtain ⟨d,hd'⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hi
      have hn : d ≠ 0 := fun he ↦ I.ne_bot_of_height_eq_one hi (by simpa [he] using hd')
      exact ⟨d,(isRegular_iff_ne_zero.mpr hn).left,(stalk_on_affine hU b a).trans hd'⟩
    · exact ⟨1,isRegular_one.left, by rw [stalk_off hs]; simp⟩
  refine ⟨fun x ↦ generator_near _ x ?_,generators⟩
  obtain ⟨d,_,hd⟩ := generators x
  exact ⟨d,hd⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.PrimeDivisor
