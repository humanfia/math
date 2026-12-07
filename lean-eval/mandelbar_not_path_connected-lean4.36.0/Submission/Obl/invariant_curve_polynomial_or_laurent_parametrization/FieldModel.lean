import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.CurveAlgebra
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.GenusZero

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

/-- The equation of the curve over the first-coordinate rational function field. -/
noncomputable def localizedEquation (R : Polynomial (Polynomial ℂ)) : Polynomial (RatFunc ℂ) :=
  R.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))

theorem localizedEquation_irreducible (R : Polynomial (Polynomial ℂ))
    (hirr : Irreducible R) (hR : 0 < R.natDegree) : Irreducible (localizedEquation R) :=
  (hirr.isPrimitive hR.ne').irreducible_iff_irreducible_map_fraction_map.mp hirr

theorem localizedEquation_natDegree (R : Polynomial (Polynomial ℂ)) :
    (localizedEquation R).natDegree = R.natDegree :=
  natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ) R

/-- A finite-extension model of the curve's function field. -/
abbrev CurveField (R : Polynomial (Polynomial ℂ)) := AdjoinRoot (localizedEquation R)

scoped instance localizedEquationIrreducible (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] :
    Fact (Irreducible (localizedEquation R)) :=
  ⟨localizedEquation_irreducible R Fact.out Fact.out⟩

scoped instance curveFunctionField (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] : FunctionField ℂ (CurveField R) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis
    (localizedEquation_irreducible R Fact.out Fact.out).ne_zero).basis

scoped instance curveFullConstantField (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] :
    FunctionField.IsFullConstantField ℂ (CurveField R) :=
  fullConstantField_of_isAlgClosed ℂ (CurveField R)

/-- The degree of the first coordinate is the degree of the defining equation in Y. -/
theorem curveField_finrank (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] :
    Module.finrank (RatFunc ℂ) (CurveField R) = R.natDegree := by
  rw [(AdjoinRoot.powerBasis
    (localizedEquation_irreducible R Fact.out Fact.out).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, localizedEquation_natDegree]

/-- The affine coordinate ring maps into the finite-extension model. -/
noncomputable def curveRingToField (R : Polynomial (Polynomial ℂ)) :
    AdjoinRoot R →+* CurveField R :=
  AdjoinRoot.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) R (localizedEquation R) dvd_rfl

theorem curveRingToField_of (R : Polynomial (Polynomial ℂ)) (p : Polynomial ℂ) :
    curveRingToField R (AdjoinRoot.of R p) =
      algebraMap (RatFunc ℂ) (CurveField R) (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
  exact AdjoinRoot.map_of (algebraMap (Polynomial ℂ) (RatFunc ℂ)) R
    (localizedEquation R) dvd_rfl p

/-- A homomorphism out of the irreducible affine curve ring is injective as soon as
it is injective on the first-coordinate polynomial subring. -/
theorem curve_hom_injective_of_C (R : Polynomial (Polynomial ℂ))
    (hirr : Irreducible R) {S : Type*} [CommRing S] (f : AdjoinRoot R →+* S)
    (hinj : Function.Injective (f.comp (AdjoinRoot.of R))) : Function.Injective f := by
  let : IsDomain (AdjoinRoot R) := AdjoinRoot.isDomain_of_prime hirr.prime
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hx0
  obtain ⟨p, hp, hxp⟩ := (curve_isAlgebraic R hirr.ne_zero x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx0)
  have hmap := _root_.map_dvd f hxp
  rw [hx, zero_dvd_iff] at hmap
  apply hp
  apply hinj
  simpa only [RingHom.comp_apply, map_zero, AdjoinRoot.algebraMap_eq] using hmap

/-- The coordinate ring embeds in its finite-extension function-field model. -/
theorem curveRingToField_injective (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] :
    Function.Injective (curveRingToField R) := by
  apply curve_hom_injective_of_C R Fact.out
  intro p q hpq
  simp only [RingHom.comp_apply, curveRingToField_of] at hpq
  exact RatFunc.algebraMap_injective ℂ ((algebraMap (RatFunc ℂ) (CurveField R)).injective hpq)

/-- The finite-extension model has the universal property needed to extend a map of
coordinate rings whose first coordinate remains transcendental. -/
noncomputable def extendCurveRingHom (R : Polynomial (Polynomial ℂ))
    {K : Type*} [Field K] (f : AdjoinRoot R →+* K)
    (hinj : Function.Injective (f.comp (AdjoinRoot.of R))) : CurveField R →+* K :=
  AdjoinRoot.lift (IsFractionRing.lift hinj) (f (AdjoinRoot.root R)) <| by
    rw [localizedEquation, eval₂_map]
    have hc : (IsFractionRing.lift hinj : RatFunc ℂ →+* K).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ)) = f.comp (AdjoinRoot.of R) := by
      apply RingHom.ext
      intro p
      exact IsFractionRing.lift_algebraMap (K := RatFunc ℂ) hinj p
    rw [hc, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

theorem extendCurveRingHom_of (R : Polynomial (Polynomial ℂ))
    {K : Type*} [Field K] (f : AdjoinRoot R →+* K)
    (hinj : Function.Injective (f.comp (AdjoinRoot.of R))) (r : RatFunc ℂ) :
    extendCurveRingHom R f hinj (AdjoinRoot.of (localizedEquation R) r) =
      (IsFractionRing.lift hinj : RatFunc ℂ →+* K) r :=
  AdjoinRoot.lift_of _

theorem extendCurveRingHom_root (R : Polynomial (Polynomial ℂ))
    {K : Type*} [Field K] (f : AdjoinRoot R →+* K)
    (hinj : Function.Injective (f.comp (AdjoinRoot.of R))) :
    extendCurveRingHom R f hinj (AdjoinRoot.root (localizedEquation R)) =
      f (AdjoinRoot.root R) :=
  AdjoinRoot.lift_root _

theorem curveRingToField_root (R : Polynomial (Polynomial ℂ)) :
    curveRingToField R (AdjoinRoot.root R) = AdjoinRoot.root (localizedEquation R) :=
  AdjoinRoot.map_root (algebraMap (Polynomial ℂ) (RatFunc ℂ)) R
    (localizedEquation R) dvd_rfl

/-- Extending a map agrees with it on the affine coordinate ring. -/
theorem extendCurveRingHom_comp (R : Polynomial (Polynomial ℂ))
    {K : Type*} [Field K] (f : AdjoinRoot R →+* K)
    (hinj : Function.Injective (f.comp (AdjoinRoot.of R))) :
    (extendCurveRingHom R f hinj).comp (curveRingToField R) = f := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, curveRingToField_of, AdjoinRoot.algebraMap_eq,
      extendCurveRingHom_of, IsFractionRing.lift_algebraMap]
  · simp only [RingHom.comp_apply, curveRingToField_root, extendCurveRingHom_root]

/-- The coordinate-ring dynamics extends to the finite function field. -/
noncomputable def curveFieldEndomorphism (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) :
    CurveField R →+* CurveField R :=
  extendCurveRingHom R ((curveRingToField R).comp (curveEndomorphism F G R hdiv))
    ((curveRingToField_injective R).comp
      (curveEndomorphism_C_injective F G R hdiv Fact.out hF))

theorem curveFieldEndomorphism_comp (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) :
    (curveFieldEndomorphism F G R hdiv hF).comp (curveRingToField R) =
      (curveRingToField R).comp (curveEndomorphism F G R hdiv) :=
  extendCurveRingHom_comp R _ _

/-- The action on a polynomial in the first coordinate is composition by F. -/
theorem curveFieldEndomorphism_algebraMap (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) (p : Polynomial ℂ) :
    curveFieldEndomorphism F G R hdiv hF (algebraMap (Polynomial ℂ) (CurveField R) p) =
      algebraMap (Polynomial ℂ) (CurveField R) (p.comp F) := by
  have h := DFunLike.congr_fun (curveFieldEndomorphism_comp F G R hdiv hF)
    (AdjoinRoot.of R p)
  simp only [RingHom.comp_apply] at h
  have hact : curveEndomorphism F G R hdiv (AdjoinRoot.of R p) =
      AdjoinRoot.of R (p.comp F) := by
    exact curveEndomorphism_mk F G R (C p) hdiv |>.trans
      (congrArg (AdjoinRoot.mk R) (splitSubstitution_C F G p))
  rw [hact, curveRingToField_of, curveRingToField_of] at h
  simpa only [← IsScalarTower.algebraMap_apply] using h

/-- The lift fixes the complex constants. -/
noncomputable def curveFieldAlgEndomorphism (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) :
    CurveField R →ₐ[ℂ] CurveField R where
  __ := curveFieldEndomorphism F G R hdiv hF
  commutes' c := by
    have h := curveFieldEndomorphism_algebraMap F G R hdiv hF (C c)
    rw [C_comp] at h
    simp only [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h
    exact h

/-- The first coordinate as an element of the function field. -/
noncomputable def curveX (R : Polynomial (Polynomial ℂ)) : CurveField R :=
  algebraMap (Polynomial ℂ) (CurveField R) X

/-- The second coordinate as an element of the function field. -/
noncomputable def curveY (R : Polynomial (Polynomial ℂ)) : CurveField R :=
  AdjoinRoot.root (localizedEquation R)

theorem curveX_transcendental (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)] :
    Transcendental ℂ (curveX R) := by
  have h : curveX R = algebraMap (RatFunc ℂ) (CurveField R) RatFunc.X := by
    simp [curveX, IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (CurveField R),
      RatFunc.algebraMap_X]
  rw [h]
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) (CurveField R)).injective).mpr
    RatFunc.transcendental_X

theorem curveX_aeval (R : Polynomial (Polynomial ℂ)) (p : Polynomial ℂ) :
    p.aeval (curveX R) = algebraMap (Polynomial ℂ) (CurveField R) p := by
  change (aeval ((algebraMap (Polynomial ℂ) (CurveField R)) X)) p = _
  rw [aeval_algebraMap_apply, aeval_X_left_apply]

theorem curveFieldAlgEndomorphism_X (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) :
    curveFieldAlgEndomorphism F G R hdiv hF (curveX R) = F.aeval (curveX R) := by
  change curveFieldEndomorphism F G R hdiv hF
    (algebraMap (Polynomial ℂ) (CurveField R) X) = _
  rw [curveFieldEndomorphism_algebraMap, X_comp, curveX_aeval]

theorem curveFieldAlgEndomorphism_Y (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) :
    curveFieldAlgEndomorphism F G R hdiv hF (curveY R) = G.aeval (curveY R) := by
  have h := DFunLike.congr_fun (curveFieldEndomorphism_comp F G R hdiv hF)
    (AdjoinRoot.root R)
  simp only [RingHom.comp_apply, curveRingToField_root] at h
  have hact : curveEndomorphism F G R hdiv (AdjoinRoot.root R) =
      AdjoinRoot.mk R (G.map C) := by
    exact (curveEndomorphism_mk F G R X hdiv).trans
      (congrArg (AdjoinRoot.mk R) (splitSubstitution_X F G))
  rw [hact] at h
  refine h.trans ?_
  unfold curveRingToField AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, eval₂_map]
  rfl

/-- Once genus zero has been established, the invariant curve's field is rational. -/
theorem curveField_rational_of_genus_zero (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hg : FunctionField.Chart.genus ℂ (CurveField R) = 0) :
    Nonempty (RatFunc ℂ ≃ₐ[ℂ] CurveField R) :=
  ratFunc_equiv_of_genus_zero_of_isAlgClosed ℂ (CurveField R) hg

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
