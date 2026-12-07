-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.CuspidalFunctionField
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane Polynomial ModularForm
open Lib.ModularCuspChart Lib.ModularPolynomialChart Lib.PrimeModularPolynomial
noncomputable section
private abbrev evalAt {K : Type*} [CommRing K] (x y : K) : ℤ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom K) x) y
/-- Matching integral polynomial relations on two field generators give an
embedding sending both to prescribed elements of the target field. -/
theorem lift_two_generators {K L : Type*} [Field K] [Field L] (x y : K) (u v : L)
    (hg : Subfield.closure {x,y} = ⊤)
    (hs : ∀ P : ℤ[X][X], bivarEval P x y = 0 ↔ bivarEval P u v = 0) :
    ∃ w : K →+* L, w x = u ∧ w y = v := by
  let a := evalAt x y
  let b := evalAt u v
  let R := a.range
  let c : R →+* K := R.subtype
  have hker : RingHom.ker a.rangeRestrict ≤ RingHom.ker b := by
    rw [a.ker_rangeRestrict]; exact fun P h => (hs P).mp h
  let t : R →+* L := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨b,hker⟩
  have ht (P : ℤ[X][X]) : t (a.rangeRestrict P) = b P := RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hi : Function.Injective t := by
    apply (RingHom.injective_iff_ker_eq_bot t).mpr
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨P,rfl⟩ := a.rangeRestrict_surjective z
    change t (a.rangeRestrict P) = 0 at hz
    rw [ht] at hz
    exact (show a.rangeRestrict P = 0 from Subtype.ext ((hs P).mpr hz))
  let F := FractionRing R
  let f₀ : F →+* K := IsFractionRing.lift (show Function.Injective c from Subtype.val_injective)
  let f₁ : F →+* L := IsFractionRing.lift hi
  let k (P : ℤ[X][X]) := algebraMap R F (a.rangeRestrict P)
  have h₀ (P : ℤ[X][X]) : f₀ (k P) = a P := IsFractionRing.lift_algebraMap _ _
  have h₁ (P : ℤ[X][X]) : f₁ (k P) = b P := (IsFractionRing.lift_algebraMap _ _).trans (ht P)
  have hx : f₀ (k (C X)) = x := (h₀ _).trans (by simp [a,evalAt])
  have hy : f₀ (k X) = y := (h₀ _).trans (by simp [a,evalAt])
  have hu : f₁ (k (C X)) = u := (h₁ _).trans (by simp [b,evalAt])
  have hv : f₁ (k X) = v := (h₁ _).trans (by simp [b,evalAt])
  have hsurj : Function.Surjective f₀ := by
    apply RingHom.fieldRange_eq_top_iff.mp
    apply top_unique
    rw [← hg]
    exact Subfield.closure_le.mpr (Set.insert_subset ⟨_,hx⟩ (Set.singleton_subset_iff.mpr ⟨_,hy⟩))
  let e := RingEquiv.ofBijective f₀ ⟨f₀.injective,hsurj⟩
  refine ⟨f₁.comp e.symm.toRingHom, ?_, ?_⟩
  · change f₁ (e.symm x) = u
    rw [show e.symm x = k (C X) from e.symm_apply_eq.mpr hx.symm,hu]
  · change f₁ (e.symm y) = v
    rw [show e.symm y = k X from e.symm_apply_eq.mpr hy.symm,hv]
/-- Coordinates generating a field can be interchanged precisely when their
integral polynomial relations are stable under the interchange. -/
theorem exists_swap {K : Type*} [Field K] (x y : K)
    (hg : Subfield.closure {x,y} = ⊤)
    (hs : ∀ P : ℤ[X][X], bivarEval P x y = 0 ↔ bivarEval P y x = 0) :
    ∃ w : K ≃+* K, w x = y ∧ w y = x ∧ Function.Involutive w := by
  obtain ⟨f,hx,hy⟩ := lift_two_generators x y y x hg hs
  let S := (f.comp f).eqLocusField (RingHom.id K)
  have hS : Subfield.closure {x,y} ≤ S := Subfield.closure_le.mpr
    (Set.insert_subset (show f (f x) = x by rw [hx,hy])
      (Set.singleton_subset_iff.mpr (show f (f y) = y by rw [hy,hx])))
  have hi : Function.Involutive f := fun z => hS (hg ▸ Subfield.mem_top z)
  exact ⟨RingEquiv.ofBijective f hi.bijective,hx,hy,hi⟩
private abbrev seriesMap := algebraMap (PowerSeries BaseRing) (FractionRing (PowerSeries BaseRing))
private abbrev baseEmbedding := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
variable (p : ℕ) [Fact p.Prime]
def jBase : functionField p :=
  ⟨(seriesMap invJ)⁻¹, (functionField p).inv_mem
    ((line_mem p ⟨invJ,Algebra.subset_adjoin (Set.mem_singleton invJ)⟩).2)⟩
def jTarget : functionField p :=
  ⟨(seriesMap (PowerSeries.subst (PowerSeries.X^p) invJ))⁻¹,
    (functionField p).inv_mem (Subfield.subset_closure (Or.inr rfl))⟩
omit [Fact p.Prime] in
private theorem expansion_base : HasLaurentExpansion baseEmbedding (jBase p).val j := by
  have h := chart_j_expansion 1
  have he (z : ℍ) : AInf 1 • z = z := by
    apply UpperHalfPlane.ext; simp [coe_AInf_smul]
  simpa only [jBase,pow_one,PowerSeries.X_subst,he] using h
omit [Fact p.Prime] in
private theorem paired_vanishing (P : ℤ[X][X]) (a b : functionField p) (f g : ℍ → ℂ)
    (ha : HasLaurentExpansion baseEmbedding a.val f) (hb : HasLaurentExpansion baseEmbedding b.val g) :
    bivarEval P a b = 0 ↔ ∀ τ, bivarEval P (f τ) (g τ) = 0 := by
  rw [← (map_eq_zero_iff (functionField p).subtype Subtype.val_injective), map_bivarEval]
  change bivarEval P a.val b.val = 0 ↔ _
  rw [(ha.of_bivarEval hb P).eq_zero_iff (Rat.cast_injective.comp Subtype.val_injective)]
  constructor
  · intro he τ
    simpa only [map_bivarEval,map_zero,Pi.evalRingHom_apply] using
      (congrArg (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) he)
  · intro he; funext τ
    change (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (bivarEval P f g) = _
    rw [map_bivarEval]; exact he τ
theorem functionField_vanishing (P : ℤ[X][X]) :
    bivarEval P (jBase p) (jTarget p) = 0 ↔
      ∀ τ, bivarEval P (j τ) (j (AInf p • τ)) = 0 :=
  paired_vanishing p P _ _ _ _ (expansion_base p) (chart_j_expansion p)
private theorem coordinate_relations (P : ℤ[X][X]) :
    bivarEval P (jBase p) (jTarget p) = 0 ↔ bivarEval P (jTarget p) (jBase p) = 0 := by
  let g : ℍ → ℂ := fun τ => j (AInf p • τ)
  let W : ℍ → ℍ := fun τ => ModularGroup.S • (AInf p • τ)
  have h1 (τ : ℍ) : j (W τ) = g τ := j_smul _ _
  have h2 (τ : ℍ) : g (W τ) = j τ := by
    have he : AInf p • (ModularGroup.S • (AInf p • τ)) = ModularGroup.S • τ := by
      apply UpperHalfPlane.ext
      simp only [coe_AInf_smul,modular_S_smul]
      field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℂ) ≠ 0)]
    exact (congrArg j he).trans (j_smul _ _)
  have hN : HasLaurentExpansion baseEmbedding (jTarget p).val g := chart_j_expansion p
  rw [paired_vanishing p P _ _ _ _ (expansion_base p) hN,paired_vanishing p P _ _ _ _ hN (expansion_base p)]
  constructor <;> intro h τ
  · simpa only [h1,h2] using h (W τ)
  · simpa only [h1,h2] using h (W τ)
omit [Fact p.Prime] in
/-- The two j-functions generate the chart's function field over the prime field. -/
theorem coordinates_generate : Subfield.closure {jBase p,jTarget p} = ⊤ := by
  let : CharZero (PowerSeries BaseRing) := ⟨fun a b h => Nat.cast_injective (R := BaseRing) (by
    simpa only [map_natCast] using congrArg PowerSeries.constantCoeff h)⟩
  let := IsFractionRing.charZero (PowerSeries BaseRing)
  let k := functionField p
  let S := Subfield.closure ({jBase p,jTarget p} : Set k)
  let U := S.map k.subtype
  have hu : seriesMap invJ ∈ U := by
    have h : (jBase p).val ∈ U := ⟨_,Subfield.subset_closure (Set.mem_insert _ _),rfl⟩
    simpa only [jBase,inv_inv] using U.inv_mem h
  have hv : seriesMap (PowerSeries.subst (PowerSeries.X^p) invJ) ∈ U := by
    have h : (jTarget p).val ∈ U := ⟨_,Subfield.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)),rfl⟩
    simpa only [jTarget,inv_inv] using U.inv_mem h
  have hk : k ≤ U := by
    apply Subfield.closure_le.mpr
    rintro a (⟨b,hb,rfl⟩ | he)
    · change seriesMap b ∈ U
      change b ∈ Algebra.adjoin BaseRing {invJ} at hb
      induction hb using Algebra.adjoin_induction with
      | mem x hx => exact Set.mem_singleton_iff.mp hx ▸ hu
      | algebraMap r =>
        let e := seriesMap.comp (algebraMap BaseRing (PowerSeries BaseRing))
        have hn : r * ((r:ℚ).den : BaseRing) = ((r:ℚ).num : BaseRing) :=
          Subtype.ext (Rat.mul_den_eq_num _)
        have he := congrArg e hn
        simp only [map_mul,map_natCast,map_intCast] at he
        change e r ∈ U
        rw [(eq_div_iff (Nat.cast_ne_zero.mpr (Rat.den_nz (r:ℚ)))).mpr he]
        exact U.div_mem (U.intCast_mem _) (natCast_mem U _)
      | add x y _ _ hx hy => simpa only [map_add] using U.add_mem hx hy
      | mul x y _ _ hx hy => simpa only [map_mul] using U.mul_mem hx hy
    · exact Set.mem_singleton_iff.mp he ▸ hv
  apply top_unique
  intro z _
  obtain ⟨v,hv,he⟩ := hk z.property
  exact (Subtype.ext he : v = z) ▸ hv
/-- The rational Fricke involution interchanges the source and quotient j-invariants. -/
theorem exists_fricke :
    ∃ w : functionField p ≃+* functionField p,
      w (jBase p) = jTarget p ∧ w (jTarget p) = jBase p ∧ Function.Involutive w :=
  exists_swap _ _ (coordinates_generate p) (coordinate_relations p)
private lemma evalAt_eq_aeval (K : Type*) [CommRing K] (x y : K) :
    evalAt x y = (aevalAeval (R := ℤ) x y).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change evalAt x y (C X) = aevalAeval x y (C X)
    simp [evalAt]
  · change evalAt x y X = aevalAeval x y X
    simp [evalAt]
private lemma eval_swap (K : Type*) [CommRing K] (P : ℤ[X][X]) (x y : K) :
    bivarEval (Bivariate.swap P) x y = bivarEval P y x := by
  change evalAt x y (Bivariate.swap P) = evalAt y x P
  rw [evalAt_eq_aeval,evalAt_eq_aeval]
  exact Bivariate.aevalAeval_swap _ _ _
private def frickeRelation : ℤ[X][X] :=
  (p:ℤ[X][X])^12*numer p*Bivariate.swap (numer p) - denomPoly p*Bivariate.swap (denomPoly p)
private lemma eval_frickeRelation {K : Type*} [CommRing K] (x y : K) :
    bivarEval (frickeRelation p) x y = (p:K)^12*bivarEval (numer p) x y*bivarEval (numer p) y x -
      bivarEval (denomPoly p) x y*bivarEval (denomPoly p) y x := by
  change evalAt x y _ = _
  simp only [frickeRelation,map_sub,map_mul,map_pow,map_natCast]
  change _*bivarEval (numer p) x y*bivarEval (Bivariate.swap (numer p)) x y -
    bivarEval (denomPoly p) x y*bivarEval (Bivariate.swap (denomPoly p)) x y = _
  rw [eval_swap,eval_swap]
theorem analytic_unit_equation (τ : ℍ) :
    bivarEval (denomPoly p) (j τ) (f p none τ) * unitValue p τ =
      bivarEval (numer p) (j τ) (f p none τ) := by
  rw [eval_denom,eval_num,unitValue,mul_div_assoc',div_eq_iff (discriminant_ne_zero τ)]
  simpa only [f_none,mul_assoc] using discriminant_plane_equation p τ
private theorem fricke_relation_vanishes : bivarEval (frickeRelation p) (jBase p) (jTarget p) = 0 := by
  apply (functionField_vanishing p _).mpr
  intro τ
  rw [eval_frickeRelation]
  let w := ModularGroup.S • (AInf p • τ)
  have hw : AInf p • w = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext; simp only [w,coe_AInf_smul,modular_S_smul]
    field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℂ) ≠ 0)]
  have ht := analytic_unit_equation p τ
  have hs := analytic_unit_equation p w
  simp only [f_none] at ht hs
  rw [hw,show j w = j (AInf p • τ) from j_smul _ _,j_smul ModularGroup.S τ,show unitValue p w = _ from unitValue_fricke p τ] at hs
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hu := unitValue_ne_zero p τ
  field_simp [hu,hp] at hs
  rw [← ht]
  linear_combination (norm := ring) -bivarEval (denomPoly p) (j τ) (j (AInf p • τ))*hs
theorem fricke_fieldUnit (w : functionField p ≃+* functionField p)
    (hx : w (jBase p) = jTarget p) (hy : w (jTarget p) = jBase p) :
    (p:functionField p)^12 * fieldUnit p * w (fieldUnit p) = 1 := by
  have he : fieldUnit p = bivarEval (numer p) (jBase p) (jTarget p) /
      bivarEval (denomPoly p) (jBase p) (jTarget p) := by
    apply Subtype.ext
    change _ = (functionField p).subtype (_ / _)
    rw [map_div₀,map_bivarEval,map_bivarEval]
    exact fieldUnit_formula p
  have hd : bivarEval (denomPoly p) (jBase p) (jTarget p) ≠ 0 := by
    intro h
    have hf := congrArg (functionField p).subtype h
    rw [map_bivarEval,map_zero] at hf
    exact formal_denom_ne p hf
  have hs : bivarEval (denomPoly p) (jTarget p) (jBase p) ≠ 0 :=
    fun h => hd ((coordinate_relations p _).mpr h)
  have hr := fricke_relation_vanishes p
  rw [eval_frickeRelation,sub_eq_zero] at hr
  rw [he,map_div₀]
  simp only [← RingEquiv.coe_toRingHom,map_bivarEval]
  change _ * _ * (bivarEval (numer p) (w _) (w _) / bivarEval (denomPoly p) (w _) (w _)) = _
  rw [hx,hy]
  field_simp
  linear_combination hr
end
end Submission.Lib.PrimeLevelModularUnit
