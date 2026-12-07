-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/CartierOrders.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.PrimeDivisor
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.CartierOrders
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Filter Topology IsLocalRing
open Submission.Lib.CurvePicard
open Mazur__hecke_field_factor_rational_point_height
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
abbrev PrimePoint (X : Scheme.{u}) := {z : X // coheight z = 1}
theorem dvr (z : PrimePoint X) [UniqueFactorizationMonoid (X.presheaf.stalk z.val)] :
    IsDiscreteValuationRing (X.presheaf.stalk z.val) := by
  let B := X.presheaf.stalk z.val
  have h : (maximalIdeal B).height = 1 := by
    have e := (maximalIdeal_height_eq_ringKrullDim (R := B)).trans (ringKrullDim_stalk_eq_coheight z.val)
    exact_mod_cast e.trans (congrArg (fun a : ℕ∞ ↦ (a : WithBot ℕ∞)) z.prop)
  exact ((IsDiscreteValuationRing.TFAE B (isField_iff_maximalIdeal_eq.not.mpr
    ((maximalIdeal B).ne_bot_of_height_eq_one h))).out 5 1).mp
    (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h)
private abbrev den (A : Type u) [CommRing A] [Algebra A X.functionField] (f : X.functionField) :=
  Denominators.ideal A (fun _ : Unit ↦ f)
omit [IsLocallyNoetherian X] in
private theorem den_germ {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : U)
    (f : X.functionField) :
    (den Γ(X,U) f).map (X.presheaf.germ U x x.prop).hom = den (X.presheaf.stalk x.val) f := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  exact Denominators.localize Γ(X,U) (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal.primeCompl _
/-- At a factorial stalk, regularity can be tested at the codimension-one
points generalizing it. A prime factor of the common denominator in the
stalk contracts to a height-one prime in any affine neighborhood. -/
theorem regular_of_codim_one (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (f : X.functionField)
    (hf : ∀ z : PrimePoint X, z.val ⤳ x → f ∈ (algebraMap (X.presheaf.stalk z.val) X.functionField).range) :
    f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  classical
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty U := ⟨x,hx⟩
  let a : U := ⟨x,hx⟩
  let A := Γ(X,U)
  let B := X.presheaf.stalk x
  let P := hU.primeIdealOf a
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf a
  have := hU.isLocalization_stalk a
  let I := den A f
  have hloc : I.map (algebraMap A B) = den B f := den_germ hU a f
  obtain ⟨d,hd,heq⟩ := Denominators.generator B (fun _ : Unit ↦ f)
  change den B f = Ideal.span {d} at heq
  have hu : IsUnit d := by
    by_contra hn
    obtain ⟨v,hv,hvd⟩ := WfDvdMonoid.exists_irreducible_factor hn hd
    let J : Ideal B := Ideal.span {v}
    have : J.IsPrime := (Ideal.span_singleton_prime hv.ne_zero).mpr hv.prime
    let Q : PrimeSpectrum A := ⟨J.under A, inferInstanceAs (J.comap (algebraMap A B)).IsPrime⟩
    have hQP : Q ≤ P := by
      change J.under A ≤ P.asIdeal
      rw [← IsLocalization.AtPrime.under_maximalIdeal B P.asIdeal]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal ‹J.IsPrime›.ne_top)
    let y : X := hU.fromSpec Q
    have hyU : y ∈ U := hU.opensRange_fromSpec ▸ Set.mem_range_self Q
    let b : U := ⟨y,hyU⟩
    have hb : hU.primeIdealOf b = Q :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf b)
    have hsp : y ⤳ x := by
      have h := ((PrimeSpectrum.le_iff_specializes Q P).mp hQP).map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf a] at h
    have hht : coheight y = 1 := by
      apply (coheight_eq_of_isOpenImmersion (U := Spec A) (X := X) (x := Q) hU.fromSpec).trans
      exact (idealHeight_eq_coheight A Q).symm.trans ((IsLocalization.height_under P.asIdeal.primeCompl J).trans
        (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_iff_ne_zero.mpr hv.ne_zero) hv.not_isUnit))
    obtain ⟨g,hg⟩ := hf ⟨y,hht⟩ hsp
    have hone : 1 ∈ den (X.presheaf.stalk y) f := fun _ ↦ ⟨g,by simpa using hg⟩
    have hle : I ≤ Q.asIdeal := by
      apply Ideal.map_le_iff_le_comap.mp
      rw [hloc,heq]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hvd)
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf b
    have := hU.isLocalization_stalk b
    have hm := Ideal.map_mono (f := (X.presheaf.germ U y hyU).hom) hle
    rw [← hb, show I = den A f from rfl, den_germ hU b f] at hm
    have hmax := IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf b).asIdeal
      (X.presheaf.stalk y)
    exact (show (1 : X.presheaf.stalk y) ∉ maximalIdeal _ from not_not.mpr isUnit_one)
      (hmax ▸ hm hone)
  have hone : 1 ∈ den B f := by rw [heq,Ideal.span_singleton_eq_top.mpr hu]; trivial
  obtain ⟨g,hg⟩ := hone ()
  exact ⟨g,by simpa using hg⟩
/-- A rational function is a unit at a factorial stalk if it has order zero
at all height-one generalizations. -/
theorem unit_of_ord_zero (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (x : X) (f : X.functionFieldˣ) (hf : ∀ z : PrimePoint X, z.val ⤳ x → X.ord f.val z.val = 0) :
    f ∈ (rationalUnit x).range := by
  have := fac x
  have reg (g : X.functionField) (hg : ∀ z : PrimePoint X, z.val ⤳ x → 0 ≤ X.ord g z.val) :
      g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    apply regular_of_codim_one x g
    intro z hz
    have := fac z.val
    have := dvr z
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg g).mpr (hg z hz)
  obtain ⟨a,ha⟩ := reg f.val fun z h ↦ (hf z h).ge
  obtain ⟨b,hb⟩ := reg f.val⁻¹ fun z h ↦ by rw [Scheme.ord_inv,hf z h]; simp
  have hab : a*b = 1 := IsFractionRing.injective (X.presheaf.stalk x) X.functionField (by
    rw [map_mul,map_one,ha,hb,mul_inv_cancel₀ f.ne_zero])
  exact ⟨⟨a,b,hab,(mul_comm ..).trans hab⟩,Units.ext ha⟩
abbrev Equations (X : Scheme.{u}) [IsIntegral X] := CurveDivisors.Equations X
/-- Orders at height-one points detect a Cartier divisor modulo local units. -/
theorem principal_of_ord_zero (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (e : Equations X) (he : ∀ z : PrimePoint X, X.ord (e.val z.val).val z.val = 0) :
    e ∈ LocalEquations.principal (fun x : X ↦ (rationalUnit x).range) := by
  refine ⟨1, fun x ↦ ?_⟩
  rw [div_one]
  apply unit_of_ord_zero fac
  intro z hz
  obtain ⟨a,ha⟩ := hz.pure_le_nhds (e.property x)
  have h := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X) (x := z.val) a.isUnit
  have hv := congrArg Units.val ha
  change algebraMap (X.presheaf.stalk z.val) X.functionField a.val =
    (e.val z.val / e.val x).val at hv
  rw [hv,Units.val_div_eq_div_val,Scheme.ord_div _ (e.val _).ne_zero (e.val _).ne_zero,he z] at h
  omega
/-- On a Noetherian total space a Cartier divisor has finite support in
codimension one. -/
theorem finite_support [NoetherianSpace X] (e : Equations X) :
    (Function.support fun z : PrimePoint X ↦ X.ord (e.val z.val).val z.val).Finite := by
  let η := genericPoint X
  have hu : ∀ᶠ x in 𝓝 η, e.val x ∈ (rationalUnit x).range := by
    filter_upwards [e.property η, eventually_unit (CurveDivisors.unit_at_generic (e.val η))] with x h₁ h₂
    simpa only [div_mul_cancel] using (rationalUnit x).range.mul_mem h₁ h₂
  obtain ⟨U,hU,ho,hη⟩ := mem_nhds_iff.mp hu
  have : QuasiSober (Uᶜ : Set X) := ho.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  have hfin := NoetherianSpace.finite_coheight_one_of_closure_ne_univ (p := Uᶜ) (by
    rw [ho.isClosed_compl.closure_eq]
    exact fun e ↦ absurd (e.symm ▸ Set.mem_univ η) (Set.notMem_compl_iff.mpr hη))
  apply (hfin.preimage (f := fun z : PrimePoint X ↦ z.val) Subtype.val_injective.injOn).subset
  intro z hz
  refine ⟨fun h ↦ ?_,z.prop⟩
  obtain ⟨a,ha⟩ := hU h
  apply hz
  change X.ord (e.val z.val).val z.val = 0
  rw [← ha]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit a.isUnit
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.CartierOrders
