import Submission.Port.RealIrreducible
import Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization.Places

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open scoped WithZero
open IsDedekindDomain

/-- A nontrivial discrete valuation extends across a finite separable field extension. -/
theorem exists_discrete_valuation_extension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : Valuation K ℤᵐ⁰) [v.IsNontrivial] :
    ∃ w : Valuation L ℤᵐ⁰, w.IsNontrivial ∧
      (w.comap (algebraMap K L)).IsEquiv v := by
  let : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  let A := v.valuationSubring
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree A L := Module.IsTorsionFree.trans K (S := A) (M := L)
  let B := integralClosure A L
  let : Module.Finite A B := IsIntegralClosure.finite A K L B
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A K L B
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  let p := IsDiscreteValuationRing.maximalIdeal A
  obtain ⟨Q, hQmax, hQover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p.asIdeal
  let := hQmax
  let := hQover
  let q : HeightOneSpectrum B :=
    ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩
  have hepos : 0 < Q.ramificationIdx A :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' Q p.ne_bot
  have hbase : (p.valuation K).IsEquiv v := by
    rw [Valuation.isEquiv_iff_valuationSubring]
    apply ValuationSubring.toSubring_injective
    rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring]
    ext x
    simp only [Subring.mem_map, Subring.mem_top, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨q.valuation L, inferInstance, ?_⟩
  apply Valuation.IsEquiv.trans _ hbase
  intro x y
  change q.valuation L (algebraMap K L x) ≤ q.valuation L (algebraMap K L y) ↔ _
  rw [← HeightOneSpectrum.valuation_liesOver L p q x,
    ← HeightOneSpectrum.valuation_liesOver L p q y]
  exact pow_le_pow_iff_left₀ zero_le zero_le hepos.ne'

/-- Every place has a preimage under a finite separable field endomorphism. -/
theorem placePullback_surjective {k K : Type*} [Field k] [Field K] [Algebra k K]
    (φ : K →ₐ[k] K) [FiniteDimensional φ.fieldRange K]
    [Algebra.IsSeparable φ.fieldRange K] : Function.Surjective (placePullback φ) := by
  intro v
  let e := φ.equivFieldRange
  let u : Valuation φ.fieldRange ℤᵐ⁰ := v.valuation.comap e.symm.toRingHom
  let : u.IsNontrivial := by
    obtain ⟨x, hx0, hx1⟩ :=
      (inferInstance : v.valuation.IsNontrivial).exists_val_nontrivial
    refine ⟨e x, ?_, ?_⟩
    · change v.valuation (e.symm (e x)) ≠ 0
      rwa [e.symm_apply_apply]
    · change v.valuation (e.symm (e x)) ≠ 1
      rwa [e.symm_apply_apply]
  let : u.IsTrivialOn k := {
    eq_one := fun c hc => by
      change v.valuation (e.symm (algebraMap k φ.fieldRange c)) = 1
      rw [e.symm.commutes]
      exact Valuation.IsTrivialOn.eq_one c hc }
  obtain ⟨w, hw, hres⟩ := exists_discrete_valuation_extension (L := K) u
  let := hw
  let : w.IsTrivialOn k := {
    eq_one := fun c hc => by
      have hu : u (algebraMap k φ.fieldRange c) = 1 := Valuation.IsTrivialOn.eq_one c hc
      have h := hres.eq_one_iff_eq_one.mpr hu
      change w (algebraMap φ.fieldRange K (algebraMap k φ.fieldRange c)) = 1 at h
      rw [← IsScalarTower.algebraMap_apply] at h
      exact h }
  let p := placeOfValuation (k := k) w
  refine ⟨p, ?_⟩
  apply FunctionField.Place.ext
  have hcomp : (w.comap φ.toRingHom).IsEquiv v.valuation := by
    intro x y
    have h := hres (e x) (e y)
    change w (φ x) ≤ w (φ y) ↔ v.valuation (e.symm (e x)) ≤ v.valuation (e.symm (e y)) at h
    rw [e.symm_apply_apply, e.symm_apply_apply] at h
    exact h
  have hp : (p.valuation.comap φ.toRingHom).IsEquiv v.valuation := by
    intro x y
    exact ((placeOfValuation_isEquiv (k := k) w) (φ x) (φ y)).symm.trans (hcomp x y)
  change (p.valuation.comap φ.toRingHom).valuationSubring = v.toValuationSubring
  exact (Valuation.isEquiv_iff_valuationSubring _ _).mp hp |>.trans
    v.valuationSubring_valuation

/-- A surjection permutes each finite totally invariant set, and every point of
that set has a unique preimage in the whole space. -/
theorem unique_preimage_of_finite_totally_invariant {α : Type*} (f : α → α)
    (hf : Function.Surjective f) (S : Set α) (hS : S.Finite)
    (hinv : ∀ x, f x ∈ S ↔ x ∈ S) (v : α) (hv : v ∈ S) : ∃! w, f w = v := by
  let : Finite S := hS.to_subtype
  let g : S → S := fun x => ⟨f x, (hinv x).mpr x.property⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    have hxs : x ∈ S := (hinv x).mp (hx ▸ y.property)
    exact ⟨⟨x, hxs⟩, Subtype.ext hx⟩
  have hginj : Function.Injective g := Finite.injective_iff_surjective.mpr hg
  obtain ⟨w, hw⟩ := hf v
  have hwS : w ∈ S := (hinv w).mp (hw ▸ hv)
  refine ⟨w, hw, fun z hz => ?_⟩
  have hzS : z ∈ S := (hinv z).mp (hz ▸ hv)
  exact congrArg Subtype.val (hginj (Subtype.ext (hz.trans hw.symm) :
    g ⟨z, hzS⟩ = g ⟨w, hwS⟩))

/-- Each infinity place of the invariant curve has exactly one place above it. -/
theorem curveInfinity_unique_preimage (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ))
    [Fact (Irreducible R)] [Fact (0 < R.natDegree)]
    (hdiv : R ∣ splitSubstitution F G R) (hF : 0 < F.natDegree) (hG : 0 < G.natDegree)
    (v : FunctionField.Place ℂ (CurveField R)) (hv : v ∈ curveInfinity R) :
    ∃! w, placePullback (curveFieldAlgEndomorphism F G R hdiv hF) w = v := by
  apply unique_preimage_of_finite_totally_invariant _
    (placePullback_surjective (curveFieldAlgEndomorphism F G R hdiv hF))
    (curveInfinity R) (curveInfinity_finite R)
    (curveInfinity_totally_invariant F G R hdiv hF hG) v hv

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
