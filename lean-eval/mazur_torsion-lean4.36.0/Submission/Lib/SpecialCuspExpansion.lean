import Submission.Lib.CuspDiskDescent.CuspParameter
import Submission.Lib.CuspTangent
/-! The q-expansion principle on the closed cusp stalk and its Kähler differentials.
Adapted from: here:o024
-/
namespace Submission.Lib.SpecialCuspExpansion
open IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization Submission.Lib.CuspTangent
open scoped PowerSeries
noncomputable section
private abbrev seriesInclusion (p : ℕ) := (chartAlgebra p).val.toRingHom
private abbrev germ (p : ℕ) := algebraMap (chartAlgebra p) (cuspStalk p)
private theorem isUnit_series_of_cusp_compl (p : ℕ) (u : (cuspPoint p).asIdeal.primeCompl) :
    IsUnit (seriesInclusion p u.val) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  exact notMem_maximalIdeal.mp u.property
/-- A denominator invertible at the closed cusp has unit constant coefficient.
Thus integral q-expansion extends to the entire stalk. -/
def stalkExpansion (p : ℕ) : cuspStalk p →+* BaseRing⟦X⟧ :=
  IsLocalization.lift (isUnit_series_of_cusp_compl p)
theorem stalkExpansion_germ (p : ℕ) (a : chartAlgebra p) :
    stalkExpansion p (germ p a) = (a : BaseRing⟦X⟧) :=
  IsLocalization.lift_eq (isUnit_series_of_cusp_compl p) a
/-- If a generator of the maximal ideal survives in a domain, the entire local
ring injects. Divide elements of the kernel successively and use Krull intersection. -/
theorem injective_of_surviving_parameter {S D : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [CommRing D] [IsDomain D] (f : S →+* D) (t : S)
    (hm : maximalIdeal S = Ideal.span {t}) (ht : f t ≠ 0) : Function.Injective f := by
  have hk : RingHom.ker f ≤ maximalIdeal S :=
    IsLocalRing.le_maximalIdeal <| RingHom.ker_ne_top f
  have hpow (n : ℕ) : RingHom.ker f ≤ maximalIdeal S ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hm ▸ hk hx)
      have hy : f y = 0 := (mul_eq_zero.mp ((map_mul f t y).symm.trans hx)).resolve_left ht
      rw [pow_succ, mul_comm]
      exact Ideal.mul_mem_mul (hm ▸ Ideal.subset_span (Set.mem_singleton t)) (ih hy)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : x ∈ ⨅ n : ℕ, maximalIdeal S ^ n := (le_iInf hpow : RingHom.ker f ≤ ⨅ n : ℕ, maximalIdeal S ^ n) hx
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at h
private theorem map_contracted_maximalIdeal {A S : Type*} [CommRing A] [CommRing S]
    [IsLocalRing S] [Algebra A S] [Algebra.EssFiniteType A S] [Algebra.FormallyUnramified A S] :
    ((maximalIdeal S).comap (algebraMap A S)).map (algebraMap A S) = maximalIdeal S := by
  let m := (maximalIdeal S).comap (algebraMap A S)
  let B := Localization.AtPrime m
  have hu (u : m.primeCompl) : IsUnit (algebraMap A S u.val) :=
    notMem_maximalIdeal.mp u.property
  let f : B →+* S := IsLocalization.lift hu
  let := f.toAlgebra
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq hu a).symm
  have hf : (maximalIdeal B).map f = m.map (algebraMap A S) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    exact congrArg (fun g => m.map g) (IsScalarTower.algebraMap_eq A B S).symm
  have : IsLocalHom (algebraMap B S) := ((local_hom_tfae f).out 1 3).mpr (hf.le.trans Ideal.map_comap_le)
  have := Algebra.EssFiniteType.of_comp A B S
  have := Algebra.FormallyUnramified.of_restrictScalars A B S
  exact hf.symm.trans Algebra.FormallyUnramified.map_maximalIdeal
private abbrev baseGerm (p : ℕ) := (germ p).comp (algebraMap BaseRing (chartAlgebra p))
/-- Ideal of the closed fiber in the local ring of the cusp. -/
def specialFiberIdeal (p : ℕ) : Ideal (cuspStalk p) := (maximalIdeal BaseRing).map (baseGerm p)
private theorem constantCoeff_line (P : Polynomial BaseRing) :
    constantCoeff ((reciprocalLineEquiv P : reciprocalLine) : BaseRing⟦X⟧) = P.coeff 0 := by
  let t : reciprocalLine := ⟨invJ, Algebra.subset_adjoin rfl⟩
  have h : ((reciprocalLineEquiv P : reciprocalLine) : BaseRing⟦X⟧) = Polynomial.aeval invJ P :=
    (Polynomial.aeval_algHom_apply reciprocalLine.val t P).symm
  rw [h]
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
    Submission.Lib.CuspDiskDescent.invJ_initial.1, Polynomial.eval₂_at_zero]
  rfl
theorem maximalIdeal_cusp (p : ℕ) [Fact p.Prime] (hun : (lineGerm p).FormallyUnramified) :
    maximalIdeal (cuspStalk p) = specialFiberIdeal p ⊔ Ideal.span {germ p (parameter p)} := by
  let S := cuspStalk p
  let g := lineGerm p
  let := g.toAlgebra
  have : IsScalarTower reciprocalLine (chartAlgebra p) S := IsScalarTower.of_algebraMap_eq' rfl
  have := chart_module_finite p
  have := Algebra.EssFiniteType.of_isLocalization S (cuspPoint p).asIdeal.primeCompl
  have := Algebra.EssFiniteType.comp reciprocalLine (chartAlgebra p) S
  have : Algebra.FormallyUnramified reciprocalLine S := hun
  have hm : ((maximalIdeal S).comap g).map g = maximalIdeal S := map_contracted_maximalIdeal
  have hparam : germ p (parameter p) ∈ maximalIdeal S := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (cuspPoint p).asIdeal]
    change constantCoeff invJ ∈ maximalIdeal BaseRing
    rw [Submission.Lib.CuspDiskDescent.invJ_initial.1]
    exact Ideal.zero_mem _
  have hbase (r : BaseRing) : baseGerm p r ∈ maximalIdeal S ↔ r ∈ maximalIdeal BaseRing := by
    change germ p (algebraMap BaseRing (chartAlgebra p) r) ∈ maximalIdeal S ↔ _
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (cuspPoint p).asIdeal]
    change constantCoeff (C r) ∈ maximalIdeal BaseRing ↔ r ∈ maximalIdeal BaseRing
    simp
  apply le_antisymm
  · rw [← hm, Ideal.map_le_iff_le_comap]
    rintro a ha
    obtain ⟨P, rfl⟩ := reciprocalLineEquiv.surjective a
    have hc : P.coeff 0 ∈ maximalIdeal BaseRing := by
      change germ p (lineToChart p (reciprocalLineEquiv P)) ∈ maximalIdeal S at ha
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (cuspPoint p).asIdeal] at ha
      change constantCoeff ((reciprocalLineEquiv P : reciprocalLine) : BaseRing⟦X⟧) ∈ maximalIdeal BaseRing at ha
      rwa [constantCoeff_line] at ha
    change g (reciprocalLineEquiv P) ∈ (specialFiberIdeal p ⊔ Ideal.span {germ p (parameter p)})
    rw [← P.divX_mul_X_add, map_add, map_add, map_mul, map_mul]
    apply Ideal.add_mem
    · have ht : g (reciprocalLineEquiv Polynomial.X) = germ p (parameter p) :=
        congrArg g (Polynomial.algEquivOfTranscendental_apply_X invJ invJ_transcendental)
      rw [ht]
      exact Ideal.mul_mem_left _ _ ((le_sup_right : Ideal.span {germ p (parameter p)} ≤ _)
        (Ideal.subset_span (Set.mem_singleton _)))
    · have hc' : g (reciprocalLineEquiv (Polynomial.C (P.coeff 0))) = baseGerm p (P.coeff 0) :=
        congrArg g (reciprocalLineEquiv.commutes (P.coeff 0))
      rw [hc']
      exact (le_sup_left : specialFiberIdeal p ≤ _) (Ideal.mem_map_of_mem (baseGerm p) hc)
  · apply sup_le
    · exact Ideal.map_le_iff_le_comap.mpr fun r hr => (hbase r).mpr hr
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hparam)
abbrev specialCuspRing (p : ℕ) := cuspStalk p ⧸ specialFiberIdeal p
private abbrev red (p : ℕ) := (PowerSeries.map (residue BaseRing)).comp (stalkExpansion p)
/-- Coefficientwise reduction of integral q-expansion on the local ring of the closed fiber. -/
def specialExpansion (p : ℕ) : specialCuspRing p →+* (ResidueField BaseRing)⟦X⟧ :=
  Ideal.Quotient.lift _ (red p) (by
    change specialFiberIdeal p ≤ RingHom.ker (red p)
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change PowerSeries.map (residue BaseRing) (stalkExpansion p (germ p (algebraMap BaseRing (chartAlgebra p) r))) = 0
    rw [stalkExpansion_germ]
    change PowerSeries.map (residue BaseRing) (C r) = 0
    rw [PowerSeries.map_C, (residue_eq_zero_iff r).mpr hr, map_zero])
private theorem noetherian_cusp (p : ℕ) [Fact p.Prime] : IsNoetherianRing (cuspStalk p) := by
  have := baseRing_noetherian
  have := chart_finiteType p
  have := Algebra.FiniteType.isNoetherianRing BaseRing (chartAlgebra p)
  exact IsLocalization.isNoetherianRing (cuspPoint p).asIdeal.primeCompl (cuspStalk p) inferInstance
theorem specialExpansion_germ (p : ℕ) (a : chartAlgebra p) :
    specialExpansion p (Ideal.Quotient.mk (specialFiberIdeal p) (germ p a)) =
      PowerSeries.map (residue BaseRing) (a : BaseRing⟦X⟧) :=
  congrArg (PowerSeries.map (residue BaseRing)) (stalkExpansion_germ p a)
/-- The q-expansion principle for functions at the special cusp of the prime-level
chart. Its local ring after reduction has principal maximal ideal generated by 1/j,
whose linear coefficient is one. -/
theorem specialExpansion_injective (p : ℕ) [Fact p.Prime] (hun : (lineGerm p).FormallyUnramified) : Function.Injective (specialExpansion p) := by
  let S := cuspStalk p
  let B := specialCuspRing p
  let ρ := Ideal.Quotient.mk (specialFiberIdeal p)
  let t := germ p (parameter p)
  have := noetherian_cusp p
  have : Nontrivial B := (specialExpansion p).domain_nontrivial
  have : IsLocalRing B := IsLocalRing.of_surjective' ρ (Ideal.Quotient.mk_surjective)
  have hm : maximalIdeal B = Ideal.span {ρ t} := by
    rw [← map_maximalIdeal_of_surjective ρ Ideal.Quotient.mk_surjective, maximalIdeal_cusp p hun,
      Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  apply injective_of_surviving_parameter (specialExpansion p) (ρ t) hm
  rw [show specialExpansion p (ρ t) = PowerSeries.map (residue BaseRing) invJ from specialExpansion_germ p (parameter p)]
  intro hz
  have h1 := congrArg (coeff 1) hz
  rw [coeff_map, Submission.Lib.CuspDiskDescent.invJ_initial.2, map_one, map_zero] at h1
  exact one_ne_zero h1
/-- A parameter over which the stalk is formally unramified generates the
relative differential module. -/
private theorem differential_span_of_parameter {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (t : B) (hun : (Polynomial.aeval (R := R) t).toRingHom.FormallyUnramified) :
    Submodule.span B {KaehlerDifferential.D R B t} = ⊤ := by
  let e := (Polynomial.aeval (R := R) t).toRingHom
  let := e.toAlgebra
  have : IsScalarTower R (Polynomial R) B := IsScalarTower.of_algebraMap_eq fun r =>
    (Polynomial.aeval_C t r).symm
  have : Algebra.FormallyUnramified (Polynomial R) B := hun
  let D := KaehlerDifferential.D R B
  let N := Submodule.span B {D t}
  let M := Ω[B⁄R] ⧸ N
  let d := N.mkQ.compDer D
  have ht : d t = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span rfl)
  have he (P : Polynomial R) : d (algebraMap (Polynomial R) B P) = 0 := by
    change d (Polynomial.aeval t P) = 0
    rw [Derivation.comp_aeval_eq, ht, smul_zero]
  let d' : Derivation (Polynomial R) B M := {
    toFun := d
    map_one_eq_zero' := d.map_one_eq_zero
    map_add' := d.map_add
    leibniz' := d.leibniz
    map_smul' r b := by simp [Algebra.smul_def r b, d.leibniz, he] }
  have : Subsingleton (Derivation (Polynomial R) B M) :=
    (KaehlerDifferential.linearMapEquivDerivation (Polynomial R) B).surjective.subsingleton
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero N).mp (Derivation.congr_fun (Subsingleton.elim d' 0) b)
scoped instance (p : ℕ) : Algebra BaseRing (specialCuspRing p) :=
  ((Ideal.Quotient.mk (specialFiberIdeal p)).comp (baseGerm p)).toAlgebra
scoped instance (p : ℕ) : Algebra (specialCuspRing p) (ResidueField BaseRing)⟦X⟧ :=
  (specialExpansion p).toAlgebra
scoped instance (p : ℕ) : IsScalarTower BaseRing (specialCuspRing p) (ResidueField BaseRing)⟦X⟧ := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rw [PowerSeries.algebraMap_apply, ResidueField.algebraMap_eq]
  change C (residue BaseRing r) = specialExpansion p
    (Ideal.Quotient.mk (specialFiberIdeal p) (germ p (algebraMap BaseRing (chartAlgebra p) r)))
  rw [specialExpansion_germ]
  exact (PowerSeries.map_C (residue BaseRing) r).symm
private abbrev closedParameter (p : ℕ) := Ideal.Quotient.mk (specialFiberIdeal p) (germ p (parameter p))
private theorem closed_parameter_unramified (p : ℕ) (hun : (lineGerm p).FormallyUnramified) :
    (Polynomial.aeval (R := BaseRing) (closedParameter p)).toRingHom.FormallyUnramified := by
  let e := (lineGerm p).comp reciprocalLineEquiv.toRingHom
  let ρ := Ideal.Quotient.mk (specialFiberIdeal p)
  have h : (Polynomial.aeval (R := BaseRing) (closedParameter p)).toRingHom = ρ.comp e := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      exact (congrArg (ρ.comp (lineGerm p)) (reciprocalLineEquiv.commutes r)).symm
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      exact (congrArg (ρ.comp (lineGerm p))
        (Polynomial.algEquivOfTranscendental_apply_X invJ invJ_transcendental)).symm
  rw [h]
  exact ((RingHom.FormallyUnramified.of_surjective reciprocalLineEquiv.surjective).comp
    hun).comp
    (RingHom.FormallyUnramified.of_surjective Ideal.Quotient.mk_surjective)
private abbrev seriesDerivation (p : ℕ) :
    Derivation BaseRing (specialCuspRing p) (ResidueField BaseRing)⟦X⟧ :=
  ((PowerSeries.derivative (R := ResidueField BaseRing)).restrictScalars BaseRing).compAlgebraMap (specialCuspRing p)
/-- The expansion H(q)dq of a differential on the special chart at infinity. -/
def specialDifferentialExpansion (p : ℕ) :
    Ω[specialCuspRing p⁄BaseRing] →ₗ[specialCuspRing p] (ResidueField BaseRing)⟦X⟧ :=
  (seriesDerivation p).liftKaehlerDifferential
/-- Reduction at the chart cusp detects every nonzero germ of a differential
on the closed fiber by at least one q-coefficient. -/
theorem specialDifferentialExpansion_injective (p : ℕ) [Fact p.Prime] (hun : (lineGerm p).FormallyUnramified) :
    Function.Injective (specialDifferentialExpansion p) := by
  let t := closedParameter p
  let D := KaehlerDifferential.D BaseRing (specialCuspRing p)
  let f := specialDifferentialExpansion p
  have hd : f (D t) ≠ 0 := by
    change (seriesDerivation p).liftKaehlerDifferential (D t) ≠ 0
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change PowerSeries.derivative (specialExpansion p (closedParameter p)) ≠ 0
    rw [show specialExpansion p (closedParameter p) = PowerSeries.map (residue BaseRing) invJ from
      specialExpansion_germ p (parameter p)]
    intro h
    have h₀ := congrArg (coeff 0) h
    simp [coeff_derivative, coeff_map, Submission.Lib.CuspDiskDescent.invJ_initial.2] at h₀
  have hspan := differential_span_of_parameter t (closed_parameter_unramified p hun)
  intro x y h
  have hxy : x-y ∈ Submodule.span (specialCuspRing p) {D t} := hspan ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
  have hz : f (x-y) = 0 := by rw [map_sub, h, sub_self]
  rw [← ha, map_smul, Algebra.smul_def] at hz
  have ha0 : a = 0 := specialExpansion_injective p hun (((mul_eq_zero.mp hz).resolve_right hd).trans (map_zero _).symm)
  apply sub_eq_zero.mp
  rw [← ha, ha0, zero_smul]
end
end Submission.Lib.SpecialCuspExpansion
