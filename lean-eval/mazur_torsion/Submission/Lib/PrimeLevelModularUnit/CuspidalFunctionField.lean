-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.CuspidalEquation
import Submission.Lib.PrimeModularDiscriminant.Asymptotics
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane ModularForm Filter Polynomial
open Lib.ModularCuspChart Lib.ModularPolynomialChart Lib.PrimeModularPolynomial
open scoped PowerSeries Topology
noncomputable section
private abbrev S := PowerSeries BaseRing
private abbrev F := FractionRing S
private abbrev ι := algebraMap S F
private abbrev emb := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
private abbrev delta := PowerSeries.map (Int.castRingHom BaseRing) deltaInt
private theorem delta_expansion : HasNomeExpansion emb delta discriminant := by
  intro τ
  have h := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL τ
  change HasSum (fun n => (qExpansion 1 discriminant).coeff n * q τ ^ n) (discriminant τ) at h
  simpa only [qExpansion_discriminant_int,PowerSeries.coeff_map,eq_intCast,map_intCast,delta] using h
def numer (p : ℕ) [Fact p.Prime] : ℤ[X][X] :=
  (firstPartial (phi p))^6 * C (X^4*(X-1728)^3)
def denomPoly (p : ℕ) [Fact p.Prime] : ℤ[X][X] :=
  (phi p).derivative^6 * (p:ℤ[X][X])^6 * X^4 * (X-1728)^3
theorem eval_num {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] (u v : K) :
    bivarEval (numer p) u v = bivarEval (firstPartial (phi p)) u v ^ 6 * (u^4*(u-1728)^3) := by
  simp [numer,bivarEval,eval₂_mul,eval₂_pow,eval₂_sub]
theorem eval_denom {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] (u v : K) :
    bivarEval (denomPoly p) u v =
      bivarEval (phi p).derivative u v ^ 6 * (p:K)^6 * v^4 * (v-1728)^3 := by
  simp [denomPoly,bivarEval,eval₂_mul,eval₂_pow,eval₂_sub]
private theorem avoids (p : ℕ) [Fact p.Prime] (c : ℂ) :
    ∀ᶠ τ in atImInfty, f p none τ ≠ c := by
  have hzero := (Lib.PrimeModularDiscriminant.w_tendsto_zero p).pow (p^2)
  rw [zero_pow (pow_ne_zero _ (NeZero.ne p))] at hzero
  have h := (Lib.PrimeModularDiscriminant.none_lead p).sub (hzero.const_mul c)
  rw [mul_zero,sub_zero] at h
  filter_upwards [h.eventually_ne one_ne_zero] with τ hτ
  exact fun he => hτ (by simp [he])
theorem good_denom (p : ℕ) [Fact p.Prime] :
    ∃ τ : ℍ, bivarEval (denomPoly p) (j τ) (f p none τ) ≠ 0 := by
  classical
  have hdistinct : ∀ᶠ τ in atImInfty, ∀ b : ZMod p, f p none τ - f p (some b) τ ≠ 0 := by
    refine Filter.eventually_all.mpr fun b => ?_
    filter_upwards [(Lib.PrimeModularDiscriminant.none_sub_some_lead b).eventually_ne one_ne_zero]
      with τ hτ using fun h => hτ (by simp [h])
  obtain ⟨τ,hτ,h₀,h₁⟩ := (hdistinct.and ((avoids p 0).and (avoids p 1728))).exists
  refine ⟨τ,?_⟩
  have hb : bivarEval (phi p).derivative (j τ) (f p none τ) = ∏ i : ZMod p, (f p none τ-f p (some i) τ) := by
    rw [bivarEval,← eval_map,← derivative_map]
    have hs := specialize_phi p τ
    change (phi p).map (eval₂RingHom (Int.castRingHom ℂ) (j τ)) = orbitPoly p τ at hs
    rw [hs,orbitPoly,Fintype.prod_option,derivative_mul]
    simp [eval_prod]
  rw [eval_denom,hb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hτ i))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))) (pow_ne_zero _ h₀)) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
variable (p : ℕ) [Fact p.Prime]
private abbrev j₀ : F := (ι invJ)⁻¹
private abbrev j₁ : F := (ι (PowerSeries.subst (PowerSeries.X^p) invJ))⁻¹
private theorem base_expansion : HasLaurentExpansion emb j₀ j := by
  have h := chart_j_expansion 1
  have h1 (τ : ℍ) : AInf 1 • τ = τ := by
    apply UpperHalfPlane.ext
    simp only [coe_AInf_smul,Nat.cast_one,one_mul]
  simpa only [j₀,pow_one,PowerSeries.X_subst,h1] using h
private theorem formal_relation :
    bivarEval (denomPoly p) j₀ (j₁ p) * ι (PowerSeries.expand p (NeZero.ne p) delta) =
    bivarEval (numer p) j₀ (j₁ p) * ι delta := by
  have hN := base_expansion.of_bivarEval (chart_j_expansion p) (numer p)
  have hD := base_expansion.of_bivarEval (chart_j_expansion p) (denomPoly p)
  have h := (hD.mul ((delta_expansion.expand p).toLaurent)).add (hN.mul delta_expansion.toLaurent).neg
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply (h.eq_zero_iff (Rat.cast_injective.comp Subtype.val_injective)).mpr
  funext τ
  let e := Pi.evalRingHom (fun _ : ℍ => ℂ) τ
  change e (_ + -_) = 0
  rw [map_add,map_neg,map_mul,map_mul,map_bivarEval,map_bivarEval,eval_denom,eval_num]
  change _ * discriminant (AInf p • τ) + -(_ * discriminant τ) = 0
  simpa only [← sub_eq_add_neg,sub_eq_zero,mul_assoc,e,Pi.evalRingHom_apply] using discriminant_plane_equation p τ
theorem formal_denom_ne : bivarEval (denomPoly p) j₀ (j₁ p) ≠ 0 := by
  intro h
  have hf := ((base_expansion.of_bivarEval (chart_j_expansion p) (denomPoly p)).eq_zero_iff
    (Rat.cast_injective.comp Subtype.val_injective)).mp h
  obtain ⟨τ,hn⟩ := good_denom p
  have hτ := congrArg (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) hf
  rw [map_bivarEval,map_zero] at hτ
  exact hn hτ
/-- The analytic modular unit Δ(pτ)/Δ(τ) as an element of the exact function
field underlying the reciprocal-j chart. -/
theorem discriminant_ratio_mem :
    ι (PowerSeries.expand p (NeZero.ne p) delta) / ι delta ∈ functionField p := by
  have hu : j₀ ∈ functionField p := (functionField p).inv_mem
    ((line_mem p ⟨invJ,Algebra.subset_adjoin (Set.mem_singleton invJ)⟩).2)
  have hv : j₁ p ∈ functionField p := (functionField p).inv_mem (Subfield.subset_closure (Or.inr rfl))
  have hval (P : ℤ[X][X]) : bivarEval P j₀ (j₁ p) ∈ functionField p := by
    let u : functionField p := ⟨j₀,hu⟩
    let v : functionField p := ⟨j₁ p,hv⟩
    exact map_bivarEval (functionField p).subtype P u v ▸ (bivarEval P u v).property
  have hd : ι delta ≠ 0 := by
    intro h
    have hf := (delta_expansion.toLaurent.eq_zero_iff (Rat.cast_injective.comp Subtype.val_injective)).mp h
    exact discriminant_ne_zero UpperHalfPlane.I (congrFun hf _)
  rw [show ι (PowerSeries.expand p (NeZero.ne p) delta) / ι delta =
    bivarEval (numer p) j₀ (j₁ p) / bivarEval (denomPoly p) j₀ (j₁ p) from
      (div_eq_div_iff hd (formal_denom_ne p)).mpr (by simpa only [mul_comm] using formal_relation p)]
  exact (functionField p).div_mem (hval _) (hval _)
/-- The cuspidal unit viewed inside the rational modular function field. -/
def fieldUnit : functionField p :=
  ⟨ι (PowerSeries.expand p (NeZero.ne p) delta) / ι delta,discriminant_ratio_mem p⟩
theorem fieldUnit_formula : (fieldUnit p).val =
    bivarEval (numer p) j₀ (j₁ p) / bivarEval (denomPoly p) j₀ (j₁ p) := by
  have hdelta : ι delta ≠ 0 := by
    intro h
    have he := (delta_expansion.toLaurent.eq_zero_iff (Rat.cast_injective.comp Subtype.val_injective)).mp h
    exact discriminant_ne_zero UpperHalfPlane.I (congrFun he _)
  change _ / _ = _ / _
  exact (div_eq_div_iff hdelta (formal_denom_ne p)).mpr (by simpa only [mul_comm] using formal_relation p)
end
end Submission.Lib.PrimeLevelModularUnit
