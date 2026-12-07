import Submission.Lib.ModularCuspChart
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open Submission.Lib.ModularCuspChart Polynomial
open scoped PowerSeries
noncomputable section
/-- Factor a ring map through an embedding that contains its image. -/
private theorem factorThrough {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* D) (i : B →+* D) (hi : Function.Injective i)
    (h : ∀ a, f a ∈ i.range) : ∃ g : A →+* B, i.comp g = f := by
  let e : B ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), i.rangeRestrict_surjective⟩
  let g := f.codRestrict i.range h
  refine ⟨e.symm.toRingHom.comp g, ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (g a))
/-- Any map out of the localization of the integers at five is determined by the integers. -/
private theorem baseHom_ext {D : Type*} [CommRing D] [IsDomain D] [CharZero D]
    (f g : BaseRing →+* D) : f = g := by
  ext x
  let a : ℚ := x.val
  have h : x * (a.den : BaseRing) = a.num := Subtype.ext (a.mul_den_eq_num)
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr a.den_nz : (a.den : D) ≠ 0)
  calc
    f x * a.den = f (x * a.den) := by simp
    _ = f (a.num : BaseRing) := congrArg f h
    _ = g (a.num : BaseRing) := by simp
    _ = g (x * a.den) := congrArg g h.symm
    _ = _ := by simp
private def lineInChart (n : ℕ) : reciprocalLine →ₐ[BaseRing] chartAlgebra n :=
  Subalgebra.inclusion (fun a ha => line_mem n ⟨a, ha⟩)
/-- A branch in the fraction field of the power series at a rational parameter gives a
rational point on the whole integral chart. -/
theorem point_of_formal_branch {n : ℕ}
    (f : chartAlgebra n →+* FractionRing ℚ⟦X⟧) (t : ℚ⟦X⟧)
    (ht : f (parameter n) = algebraMap _ _ t) :
    ∃ s : chartAlgebra n →ₐ[BaseRing] ℚ, s (parameter n) = PowerSeries.constantCoeff t := by
  have : CharZero ℚ⟦X⟧ := PowerSeries.constantCoeff.charZero
  have := IsFractionRing.charZero ℚ⟦X⟧
  let i := algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let mk := lineInChart n
  have hline (a : reciprocalLine) : f (mk a) ∈ i.range := by
    obtain ⟨p, hp⟩ : ∃ p : BaseRing[X], aeval invJ p = a.val := by
      simpa only [← AlgHom.mem_range, ← Algebra.adjoin_singleton_eq_range_aeval] using (show a.val ∈ Algebra.adjoin BaseRing {invJ} from a.property)
    have hval : (aeval (parameter n) p : chartAlgebra n) = mk a := by
      apply Subtype.ext
      exact (aeval_algHom_apply (chartAlgebra n).val (parameter n) p).symm.trans hp
    let c : BaseRing →+* ℚ⟦X⟧ := PowerSeries.C.comp (algebraMap BaseRing ℚ)
    have hc : f.comp (algebraMap BaseRing (chartAlgebra n)) = i.comp c := baseHom_ext _ _
    refine ⟨p.eval₂ c t, ?_⟩
    rw [← hval, aeval_def, hom_eval₂, hom_eval₂, hc, ht]
  obtain ⟨g, hg⟩ := factorThrough (f.comp mk.toRingHom) i hi hline
  have himage (x : chartAlgebra n) : f x ∈ i.range := by
    apply (IsIntegrallyClosed.isIntegral_iff (R := ℚ⟦X⟧)).mp
    obtain ⟨p, hp, hx⟩ := x.property.1
    have hroot : p.eval₂ mk.toRingHom x = 0 := by
      apply Subtype.val_injective
      change (chartAlgebra n).val.toRingHom _ = (chartAlgebra n).val.toRingHom 0
      rw [hom_eval₂, map_zero]
      exact hx
    refine ⟨p.map g, hp.map _, ?_⟩
    rw [eval₂_map, show algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) = i from rfl,
      hg, ← hom_eval₂, hroot, map_zero]
  obtain ⟨G, hG⟩ := factorThrough f i hi himage
  let s := PowerSeries.constantCoeff.comp G
  refine ⟨⟨s, fun r => RingHom.congr_fun (baseHom_ext (s.comp (algebraMap _ _)) _) r⟩, ?_⟩
  exact congrArg PowerSeries.constantCoeff (hi ((RingHom.congr_fun hG (parameter n)).trans ht))
private abbrev CuspFractions := FractionRing BaseRing⟦X⟧
/-- An abstract function field that contains both cusp generators contains the chart ring. -/
private theorem liftChart {K : Type*} [Field K] {n : ℕ} (e : K →+* CuspFractions)
    (x y : K)
    (hx : e x = (algebraMap BaseRing⟦X⟧ CuspFractions invJ)⁻¹)
    (hy : e y = (algebraMap BaseRing⟦X⟧ CuspFractions
      (PowerSeries.subst (PowerSeries.X ^ n) invJ))⁻¹) :
    ∃ h : chartAlgebra n →+* K, h (parameter n) = x⁻¹ := by
  let i := algebraMap BaseRing⟦X⟧ CuspFractions
  have : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
  have := IsFractionRing.charZero BaseRing⟦X⟧
  have := e.charZero
  have h₁ : i invJ = e x⁻¹ := by rw [map_inv₀, hx, inv_inv]
  have h₂ : i (PowerSeries.subst (PowerSeries.X ^ n) invJ) = e y⁻¹ := by
    rw [map_inv₀, hy, inv_inv]
  have hincl : functionField n ≤ e.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | hz)
    · change i a ∈ e.fieldRange
      induction ha using Algebra.adjoin_induction with
      | mem b hb =>
        obtain rfl := Set.mem_singleton_iff.mp hb
        exact ⟨_, h₁.symm⟩
      | algebraMap r =>
        let g := (Rat.castHom K).comp (algebraMap BaseRing ℚ)
        exact ⟨g r, RingHom.congr_fun (baseHom_ext (e.comp g)
          (i.comp (algebraMap BaseRing BaseRing⟦X⟧))) r⟩
      | add a b _ _ ha hb => simpa only [map_add] using e.fieldRange.add_mem ha hb
      | mul a b _ _ ha hb => simpa only [map_mul] using e.fieldRange.mul_mem ha hb
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨_, h₂.symm⟩
  let f := i.comp (chartAlgebra n).val.toRingHom
  obtain ⟨h, hh⟩ := factorThrough f e e.injective (fun a => hincl a.property.2)
  exact ⟨h, e.injective ((RingHom.congr_fun hh (parameter n)).trans h₁)⟩
/-- Translate a polynomial to the completed local parameter at `a`. -/
private def expansion (a : ℚ) : ℚ[X] →+* ℚ⟦X⟧ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorEquiv a).toRingEquiv.toRingHom
private theorem constantCoeff_expansion (a : ℚ) :
    PowerSeries.constantCoeff.comp (expansion a) = evalRingHom a := by
  apply RingHom.ext
  intro p
  change PowerSeries.constantCoeff ((taylor a p : ℚ[X]) : ℚ⟦X⟧) = p.eval a
  rw [Polynomial.constantCoeff_coe, taylor_coeff_zero]
private theorem liftSimpleRoot (P : (ℚ[X])[X]) (hP : P.Monic) (a b : ℚ)
    (hb : P.eval₂ (evalRingHom a) b = 0)
    (hd : P.derivative.eval₂ (evalRingHom a) b ≠ 0) :
    ∃ y : ℚ⟦X⟧, (P.map (expansion a)).IsRoot y := by
  let I := Ideal.span {PowerSeries.X (R := ℚ)}
  let B : ℚ⟦X⟧ := PowerSeries.C b
  have hcomm (p : (ℚ[X])[X]) :
      PowerSeries.constantCoeff ((p.map (expansion a)).eval B) = p.eval₂ (evalRingHom a) b := by
    rw [← eval₂_eq_eval_map, hom_eval₂, constantCoeff_expansion, PowerSeries.constantCoeff_C]
  have hI : (P.map (expansion a)).eval B ∈ I :=
    Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr ((hcomm P).trans hb))
  have hunit : IsUnit ((P.map (expansion a)).derivative.eval B) := by
    rw [derivative_map, PowerSeries.isUnit_iff_constantCoeff, hcomm, isUnit_iff_ne_zero]
    exact hd
  obtain ⟨y, hy, _⟩ := HenselianRing.is_henselian (I := I) _ (hP.map _) B hI
    (hunit.map (Ideal.Quotient.mk I))
  exact ⟨y, hy⟩
/-- A simple rational root of an irreducible modular equation lifts to the normalized
chart. The first generic coordinate is j; its reciprocal is regular at the chosen point. -/
theorem point_of_simple_root {n : ℕ} (P : (ℚ[X])[X]) (hP : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℚ[X] (RatFunc ℚ))))
    (k : RatFunc ℚ →+* FractionRing BaseRing⟦X⟧)
    (hk : k RatFunc.X = (algebraMap BaseRing⟦X⟧ _ invJ)⁻¹)
    (hrel : (P.map (algebraMap ℚ[X] (RatFunc ℚ))).eval₂ k
      (algebraMap BaseRing⟦X⟧ _ (PowerSeries.subst (PowerSeries.X ^ n) invJ))⁻¹ = 0)
    (a b : ℚ) (ha : a ≠ 0) (hb : P.eval₂ (evalRingHom a) b = 0)
    (hd : P.derivative.eval₂ (evalRingHom a) b ≠ 0) :
    ∃ s : chartAlgebra n →ₐ[BaseRing] ℚ, s (parameter n) = a⁻¹ := by
  let Q := P.map (algebraMap ℚ[X] (RatFunc ℚ))
  have : Fact (Irreducible Q) := ⟨hirr⟩
  let e := AdjoinRoot.lift k _ hrel
  let x := AdjoinRoot.of Q RatFunc.X
  obtain ⟨h, hh⟩ := liftChart e x (AdjoinRoot.root Q)
    ((AdjoinRoot.lift_of hrel).trans hk) (AdjoinRoot.lift_root hrel)
  let i := algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  let g := expansion a
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hg : Function.Injective g := (Polynomial.coe_injective ℚ).comp (taylorEquiv a).injective
  let d := i.comp g
  let k' := RatFunc.liftRingHom d
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (hi.comp hg))
  have hk' (r : ℚ[X]) : k' (algebraMap ℚ[X] (RatFunc ℚ) r) = d r :=
    RatFunc.liftRingHom_algebraMap _ _ _
  obtain ⟨y, hy⟩ := liftSimpleRoot P hP a b hb hd
  have hr : Q.eval₂ k' (i y) = 0 := by
    rw [eval₂_map, show k'.comp (algebraMap ℚ[X] (RatFunc ℚ)) = d from RingHom.ext hk',
      ← hom_eval₂, eval₂_eq_eval_map, hy.eq_zero, map_zero]
  let φ := AdjoinRoot.lift k' (i y) hr
  have hφ : φ x = i (g X) := by
    rw [show φ x = k' RatFunc.X from AdjoinRoot.lift_of hr, ← RatFunc.algebraMap_X, hk']
    rfl
  have h₀ : PowerSeries.constantCoeff (g X) = a :=
    (RingHom.congr_fun (constantCoeff_expansion a) X).trans (eval_X)
  obtain ⟨u, hu⟩ : IsUnit (g X) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [h₀, isUnit_iff_ne_zero]; exact ha)
  obtain ⟨s, hs⟩ := point_of_formal_branch (φ.comp h) (↑u⁻¹) (by
    rw [RingHom.comp_apply, hh, map_inv₀, hφ, ← hu]
    exact (Units.val_inv_eq_inv_val (Units.map i.toMonoidHom u)).symm)
  refine ⟨s, hs.trans ?_⟩
  calc
    _ = (PowerSeries.constantCoeff (u : ℚ⟦X⟧))⁻¹ :=
      Units.val_inv_eq_inv_val (Units.map (PowerSeries.constantCoeff (R := ℚ)).toMonoidHom u)
    _ = a⁻¹ := by rw [hu, h₀]
end
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
